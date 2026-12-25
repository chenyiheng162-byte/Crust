#!/bin/sh
# RUSTC_WRAPPER: compile an inert stub in place of every dependency build script.
rustc="$1"; shift
prev=""; name=""
for a in "$@"; do [ "$prev" = "--crate-name" ] && name="$a"; prev="$a"; done
if [ "$name" = "build_script_build" ] || [ "$name" = "build_script_main" ]; then
  n=$#; i=0; hit=0
  while [ $i -lt $n ]; do
    a="$1"; shift
    case "$prev$a" in *.rs) a="$STUB_BUILD_RS"; hit=1 ;; esac
    set -- "$@" "$a"; prev=""; i=$((i+1))
  done
  [ $hit = 1 ] || { echo "no build script path found for $CARGO_PKG_NAME" >&2; exit 1; }
  echo "$CARGO_PKG_NAME $CARGO_PKG_VERSION" >> "$STUB_LOG"
fi
exec "$rustc" "$@"
