#!/usr/bin/env bash
# Build from the pinned Mathlib release with no prebuilt project artifacts.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
mathlib="$root/.deps/mathlib"
if [[ ! -d "$mathlib/.git" ]]; then
  mkdir -p "$mathlib"
  git -C "$mathlib" init -q
  git -C "$mathlib" remote add origin https://github.com/leanprover-community/mathlib4.git
fi
if ! git -C "$mathlib" rev-parse --verify HEAD >/dev/null 2>&1; then
  git -C "$mathlib" fetch --depth=1 origin "$pin"
  git -C "$mathlib" checkout --detach FETCH_HEAD
fi
if [[ "$(git -C "$mathlib" rev-parse HEAD)" != "$pin" ]]; then
  echo "Expected Mathlib revision $pin; check $mathlib" >&2
  exit 1
fi
(cd "$mathlib" && lake exe cache get)
exec python3 "$root/scripts/verify.py" "$mathlib" "$@"
