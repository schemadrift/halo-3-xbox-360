# Halo 3 (Xbox 360)

100% byte-matching C++ decompilation of the retail Xbox 360 **Halo 3** executable (`default.xex`, title `4D5307E6`, PowerPC). Compiled with the original Xbox 360 XDK toolchain on Linux, it reproduces retail's exact bytes.

## Match Summary

| | |
|---|---|
| Functions | **18,038** member functions across 1,096 translation units (`tu/<lib>/<obj>.cpp`) |
| Binary match | **0 differing bytes** after the PE header (`0x400..EOF`) against retail `default.pe` |
| SHA-256 (`0x400..EOF`) | `4654a6dbc847c47f0c11266a2b87cd86a0f70a1f302d227069d61d15297f8744` |
| Header differences | 15 PE/Rich header fields listed in `metadata/matching/judge-allowances.tsv` |

## Verify Against Retail

This repository contains no Microsoft XDK files, retail binaries, or game assets. Supply your own retail `default.pe` (extracted from your Halo 3 ISO's `default.xex`) and XDK compilers under `local/` as described in [docs/BOOTSTRAP.md](docs/BOOTSTRAP.md), then run:

```sh
tools/bootstrap              # restore judge inputs and build verification tools
tools/judge.sh               # cold full-image /LTCG build and byte-match check (~3 min)
tools/judge.sh --add <file>  # verify local edits to a unit or header
```

`tools/tests/clean-clone.sh` verifies the entire pipeline from a fresh clone of `HEAD`.

## Layout

| Path | Contents |
|---|---|
| `tu/<lib>/<obj>.cpp` | Decompiled C++ translation units (one per retail object) |
| `include/` | Shared engine, physics, and SDK headers |
| `metadata/` | Retail layout tables, judge inputs, and header allowances |
| `tools/` | `wpl`/`ltcg`/`fastlink` (Rust), `debugnames-rs` (Rust), `imagejudge`/`coffsizes` (Odin), build and judge scripts |
| `bfb.json` | XDK compiler paths, base flags, and include directories |
| `docs/` | [docs/BOOTSTRAP.md](docs/BOOTSTRAP.md) and [docs/THIRD_PARTY.md](docs/THIRD_PARTY.md) |
