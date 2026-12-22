#!/bin/sh
# Run from the directory of this file. No output goes into Mathlib.
set -eu
cd "$(dirname "$0")"
deps=${MATHLIB_PACKAGES:-.lake/packages}
test -d "$deps/mathlib/.lake/build/lib/lean/Mathlib" || {
  echo "Build the pinned Mathlib first. See VERIFY.md." >&2; exit 1;
}
out=${LEAN_BUILD_DIR:-}
if test -z "$out"; then
    out=$(mktemp -d "${TMPDIR:-/tmp}/four-ranks.XXXXXXXX")
    trap 'rm -rf "$out"' EXIT
fi
export LEAN_PATH="$out"
for dir in "$deps"/*/.lake/build/lib/lean; do
    if test -d "$dir"; then LEAN_PATH="$LEAN_PATH:$dir"; fi
done
compiler=${LEAN_BIN:-lean}
if [ "$#" -gt 0 ]; then
    "$compiler" --run Replay.lean "$1"
else
    while read -r file; do
        printf 'Checking %s\n' "$file"
        "$compiler" -DwarningAsError=true -o "$out/${file%.lean}.olean" "$file"
    done < modules.txt
fi
