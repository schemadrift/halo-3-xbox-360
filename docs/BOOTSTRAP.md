# Bootstrap

`git clone` provides the source (`tu/`, `include/`), layout tables (`metadata/`), and tool sources (`tools/`). To build and verify an image, supply the untracked proprietary inputs in `local/`, then run:

```sh
tools/bootstrap            # check prerequisites, restore judge inputs, build tools
tools/judge.sh             # cold full-image /LTCG build and byte-match check (~3 min)
tools/tests/clean-clone.sh # prove a fresh clone of HEAD builds retail cleanly
```

## 1. Proprietary inputs (`local/`)

Nothing in this repository can recreate these; supply your own copies:

| Path | Description |
|---|---|
| `local/reference/default.pe` | Retail Halo 3 `default.xex` (title `4D5307E6`), extracted to its base PE image via `debugnames-rs xex <default.xex> local/reference/default.pe`. Post-header (`0x400..EOF`) SHA-256: `4654a6dbc847c47f0c11266a2b87cd86a0f70a1f302d227069d61d15297f8744`. |
| `local/xdk/XDK/` | Xbox 360 XDK 6130 (`cl.exe`, `c1.dll`, `c1xx.dll`, `c2.dll`, `link.exe`, `imagexex.exe`, `include/xbox/`, `lib/xbox/{xapilib,xboxkrnl}.lib`). |
| `local/xdk-{6021,5632,4314,3424,2638,2110,1640}/XDK/` | Older XDK compilers referenced by `bfb.json` for units with `// @compiler`. |

`local/xdk-fastlink/{link.exe,mspdb80.dll}` is derived automatically by `tools/bootstrap` from XDK 6130 via `local/wpl/fastlink` (byte-identical output, ~29x faster under Wine/wibo).

## 2. Host environment

- **Windows runner:** `wibo` on `PATH` (or `~/.local/bin/wibo`), or `wine` with `local/wine` (`USE_WINE=1`).
- **Build tools on `PATH`:** `git`, `jq`, `cargo`, `odin`, `llvm-ar`, `perl`.
- **Memory slice:** `tools/capped.sh` runs jobs in a `systemd` user slice `halo.slice`:

```sh
systemctl --user set-property halo.slice MemoryMax=100G MemorySwapMax=2G
```

## 3. What `tools/bootstrap` sets up

1. **Judge inputs (`tools/judge-inputs restore`):** copies `metadata/judge-inputs/{retail-names.tsv,names.json,imports.json,extents.json,ghidra.h}` into `local/`.
2. **Tools (`tools/install-tool`):** builds `wpl`, `ltcg`, `fastlink`, `debugnames-rs`, `imagejudge`, and `coffsizes` from a clean `git archive` of `HEAD` and records hashes in `local/tool-provenance.tsv`.
3. **Patched linker (`local/wpl/fastlink`):** generates `local/xdk-fastlink/` from XDK 6130.
4. **Provenance check:** runs `tools/judge-inputs provenance` to confirm all inputs and tool binaries are clean.

## Verifying edits

To judge local modifications without committing them first:

```sh
tools/judge.sh --add tu/<lib>/<unit>.cpp
```
