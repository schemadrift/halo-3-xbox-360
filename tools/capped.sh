#!/bin/bash
# tools/capped.sh [MEM] -- cmd...: run cmd in its own memory-capped scope under halo.slice (default 12G).
# One-time setup: systemctl --user set-property halo.slice MemoryMax=100G MemorySwapMax=2G
M=12G; [[ "${1:-}" =~ ^[0-9]+[GM]$ ]] && { M=$1; shift; }; [ "${1:-}" = "--" ] && shift

exec systemd-run --user --scope --quiet --slice=halo.slice -p MemoryMax=$M -p MemorySwapMax=0 -- "$@"
