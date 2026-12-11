#!/usr/bin/env bash
# The browser layer in a real browser: probe/browser.html built, then driven
# in headless WebKit (Playwright's, from nixpkgs) by probe/browser.mjs. Run
# from the repo root; prints its report and fails if a check did.
set -euo pipefail
root=$(pwd)
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
pkgs() { nix build --inputs-from "$root" --no-link --print-out-paths "$@" | tail -1; }
core=$(pkgs nixpkgs#playwright-driver)
node=$(pkgs nixpkgs#nodejs)/bin/node
mesa=$(pkgs nixpkgs#mesa)
browsers=$(nix build --inputs-from "$root" --no-link --print-out-paths --impure --expr \
  '(builtins.getFlake "nixpkgs").legacyPackages.x86_64-linux.playwright-driver.browsers.override { withChromium = false; withChromiumHeadlessShell = false; withFirefox = false; }' | tail -1)
nix develop "$root" -c bend probe/browser.html -o "$w/dist" 2>&1 | grep -v '^warning' > /dev/null
nix develop "$root" -c bend probe/fetch.html -o "$w/fetch" 2>&1 | grep -v '^warning' > /dev/null
nix develop "$root" -c bend probe/svg.html -o "$w/svg" 2>&1 | grep -v '^warning' > /dev/null
PLAYWRIGHT_BROWSERS_PATH=$browsers PLAYWRIGHT_SKIP_VALIDATE_HOST_REQUIREMENTS=true \
  __EGL_VENDOR_LIBRARY_FILENAMES=$mesa/share/glvnd/egl_vendor.d/50_mesa.json \
  LIBGL_DRIVERS_PATH=$mesa/lib/dri GBM_BACKENDS_PATH=$mesa/lib/gbm LIBGL_ALWAYS_SOFTWARE=1 \
  "$node" "$root/probe/browser.mjs" "$core" "$w/dist" "$w/fetch" "$w/svg" 2>&1 | grep -v 'Skipping host requirements\|Fontconfig'
