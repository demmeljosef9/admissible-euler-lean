#!/usr/bin/env bash
# Bootstrap the exact official Lean release without the Lean download redirector.
# This script is for the authorized macOS ARM64 GitHub Actions runner only.
set -euo pipefail

bootstrap_fail() {
  printf 'Lean bootstrap: %s\n' "$*" >&2
  exit 1
}

[[ "${GITHUB_ACTIONS:-}" == true ]] ||
  bootstrap_fail 'Run this script only through GitHub Actions.'
[[ "$(uname -s)" == Darwin && "$(uname -m)" == arm64 ]] ||
  bootstrap_fail 'This bootstrap requires a macOS ARM64 runner.'

bootstrap_project_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
bootstrap_pin='leanprover/lean4:v4.35.0-rc2'
bootstrap_release='lean-4.35.0-rc2-darwin_aarch64'
bootstrap_lean_sha='c6ea310f9bf17aa68996b6cbc0cd5e3f96d9d33761bb1a28312cfa52bf5b5741'
bootstrap_elan_sha='168e74a381e01c4d6d322f04dc72ab08fec416cbfb3aaa7805f209231f61acf6'
bootstrap_lean_url="https://github.com/leanprover/lean4/releases/download/v4.35.0-rc2/${bootstrap_release}.zip"
bootstrap_elan_url='https://github.com/leanprover/elan/releases/download/v4.5.0/elan-aarch64-apple-darwin.tar.gz'

# Digests are the official GitHub release assets' SHA-256 digests, pinned here
# rather than accepted from a changing response during installation:
# https://api.github.com/repos/leanprover/lean4/releases/tags/v4.35.0-rc2
# https://api.github.com/repos/leanprover/elan/releases/tags/v4.5.0
[[ "$(cat "$bootstrap_project_root/lean-toolchain")" == "$bootstrap_pin" ]] ||
  bootstrap_fail 'lean-toolchain does not match the reviewed bootstrap pin.'
[[ -z "${ELAN_TOOLCHAIN:-}" || "${ELAN_TOOLCHAIN:-}" == "$bootstrap_pin" ]] ||
  bootstrap_fail 'An ELAN_TOOLCHAIN override conflicts with lean-toolchain.'
[[ -n "${RUNNER_TOOL_CACHE:-}" && -n "${GITHUB_PATH:-}" ]] ||
  bootstrap_fail 'RUNNER_TOOL_CACHE and GITHUB_PATH must be provided by Actions.'

bootstrap_elan_home="${ELAN_HOME:-$HOME/.elan}"
if [[ "$bootstrap_elan_home" != /* ]]; then
  bootstrap_elan_home="$PWD/$bootstrap_elan_home"
fi
bootstrap_elan="$bootstrap_elan_home/bin/elan"
bootstrap_toolchain_dir="$bootstrap_elan_home/toolchains/leanprover--lean4---v4.35.0-rc2"
bootstrap_cache_root="$RUNNER_TOOL_CACHE/admissible-euler-lean"
bootstrap_cached_release="$bootstrap_cache_root/$bootstrap_release"
bootstrap_tmp=''

bootstrap_cleanup() {
  if [[ -n "$bootstrap_tmp" && -d "$bootstrap_tmp" ]]; then
    rm -rf "$bootstrap_tmp"
  fi
}
trap bootstrap_cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

bootstrap_prepare_tmp() {
  if [[ -z "$bootstrap_tmp" ]]; then
    mkdir -p "$bootstrap_cache_root"
    bootstrap_tmp="$(mktemp -d "$bootstrap_cache_root/.bootstrap.XXXXXX")"
  fi
}

bootstrap_download() {
  local bootstrap_url="$1" bootstrap_destination="$2"
  # Every attempt and the retry period are bounded. Redirects must stay HTTPS.
  printf 'Downloading official release: %s\n' "$bootstrap_url"
  curl --fail --location --silent --show-error --proto '=https' --proto-redir '=https' \
    --connect-timeout 20 --max-time 1200 \
    --retry 2 --retry-delay 3 --retry-max-time 1800 \
    --output "$bootstrap_destination" "$bootstrap_url" ||
    bootstrap_fail "Could not download the official release: $bootstrap_url"
}

bootstrap_check_sha() {
  local bootstrap_archive="$1" bootstrap_expected_sha="$2" bootstrap_actual_sha
  bootstrap_actual_sha="$(shasum -a 256 "$bootstrap_archive")" ||
    bootstrap_fail "Could not hash $bootstrap_archive"
  bootstrap_actual_sha="${bootstrap_actual_sha%% *}"
  [[ "$bootstrap_actual_sha" == "$bootstrap_expected_sha" ]] ||
    bootstrap_fail "SHA-256 mismatch for $bootstrap_archive; refusing to extract it."
  printf 'Verified SHA-256: %s\n' "$bootstrap_expected_sha"
}

bootstrap_check_lean() {
  local bootstrap_install="$1" bootstrap_version
  [[ -x "$bootstrap_install/bin/lean" && -x "$bootstrap_install/bin/lake" ]] ||
    bootstrap_fail "Incomplete toolchain at $bootstrap_install; leaving it untouched."
  # Invoke the local binary itself: an elan proxy could attempt a download.
  bootstrap_version="$("$bootstrap_install/bin/lean" --version)" ||
    bootstrap_fail "The local Lean binary failed at $bootstrap_install."
  [[ "$bootstrap_version" == *'version 4.35.0-rc2,'* &&
     "$bootstrap_version" == *'commit 11acb17ec6b0'* ]] ||
    bootstrap_fail "Unexpected toolchain identity: $bootstrap_version"
  [[ "$bootstrap_version" == *'arm64-apple-darwin'* ||
     "$bootstrap_version" == *'aarch64-apple-darwin'* ]] ||
    bootstrap_fail "Expected the ARM64 macOS toolchain: $bootstrap_version"
  printf '%s\n' "$bootstrap_version"
}

# An earlier job normally installed elan already. A fresh runner uses the
# pinned small official installer, without choosing a default or editing any
# shell profile. The native gzip archive requires no extra decompressor.
if [[ ! -x "$bootstrap_elan" ]]; then
  [[ ! -e "$bootstrap_elan" && ! -L "$bootstrap_elan" ]] ||
    bootstrap_fail "An unusable elan already exists at $bootstrap_elan; leaving it untouched."
  bootstrap_prepare_tmp
  bootstrap_download "$bootstrap_elan_url" "$bootstrap_tmp/elan.tar.gz"
  bootstrap_check_sha "$bootstrap_tmp/elan.tar.gz" "$bootstrap_elan_sha"
  mkdir "$bootstrap_tmp/elan"
  tar -xzf "$bootstrap_tmp/elan.tar.gz" -C "$bootstrap_tmp/elan"
  [[ -x "$bootstrap_tmp/elan/elan-init" ]] ||
    bootstrap_fail 'The verified elan archive did not contain its expected installer.'
  "$bootstrap_tmp/elan/elan-init" -y --default-toolchain none --no-modify-path
fi
"$bootstrap_elan" --version
printf '%s\n' "$bootstrap_elan_home/bin" >> "$GITHUB_PATH"

# Reuse an existing installation of this exact pin, validating it without
# invoking a proxy. Never replace, uninstall, or repair someone else's copy.
if [[ -e "$bootstrap_toolchain_dir" || -L "$bootstrap_toolchain_dir" ]]; then
  bootstrap_check_lean "$bootstrap_toolchain_dir"
  printf 'Reusing the installed exact toolchain: %s\n' "$bootstrap_pin"
  exit 0
fi

if [[ -e "$bootstrap_cached_release" || -L "$bootstrap_cached_release" ]]; then
  [[ -f "$bootstrap_cached_release/.official-archive-sha256" ]] ||
    bootstrap_fail "Existing project cache lacks provenance: $bootstrap_cached_release"
  [[ "$(cat "$bootstrap_cached_release/.official-archive-sha256")" == "$bootstrap_lean_sha" ]] ||
    bootstrap_fail "Existing project cache has a different archive digest: $bootstrap_cached_release"
  bootstrap_check_lean "$bootstrap_cached_release"
else
  bootstrap_prepare_tmp
  bootstrap_download "$bootstrap_lean_url" "$bootstrap_tmp/lean.zip"
  bootstrap_check_sha "$bootstrap_tmp/lean.zip" "$bootstrap_lean_sha"
  # macOS supplies unzip; using the official ZIP avoids a zstd dependency.
  unzip -q "$bootstrap_tmp/lean.zip" -d "$bootstrap_tmp/unpacked"
  bootstrap_extracted="$bootstrap_tmp/unpacked/$bootstrap_release"
  bootstrap_check_lean "$bootstrap_extracted"
  printf '%s\n' "$bootstrap_lean_sha" > "$bootstrap_extracted/.official-archive-sha256"
  # The staging directory is on the same filesystem as the project cache.
  # A single rename publishes only the fully extracted, validated toolchain.
  [[ ! -e "$bootstrap_cached_release" && ! -L "$bootstrap_cached_release" ]] ||
    bootstrap_fail "The cache destination appeared during installation: $bootstrap_cached_release"
  mv "$bootstrap_extracted" "$bootstrap_cached_release"
fi

# Elan accepts the full identifier and maps it to the same canonical directory
# as the unchanged lean-toolchain file. Use its public command to register the
# verified installation instead of unpacking into elan's internal directories.
"$bootstrap_elan" toolchain link "$bootstrap_pin" "$bootstrap_cached_release"
bootstrap_check_lean "$bootstrap_toolchain_dir"
[[ "$(cat "$bootstrap_project_root/lean-toolchain")" == "$bootstrap_pin" ]] ||
  bootstrap_fail 'lean-toolchain changed during bootstrap.'
printf 'Registered verified official toolchain: %s\n' "$bootstrap_pin"
