# Third-party code

The retail Xbox 360 Halo 3 executable links several third-party libraries alongside game code. This table records the identified components and their origins.

| Component | Retail location (RVA) | License | Source notes |
|---|---|---|---|
| **zlib 1.1.4** | Game (`0x3975b8..0x39d5f8`) and D3DX (`0x5d45f8..0x5f0c1c`) | zlib | Derived from zlib 1.1.4 with original notices preserved in file headers |
| **IJG libjpeg** | D3DX (`0x5ca688..0x5ef8e4`) | IJG | Derived from IJG libjpeg with original attribution in file headers |
| **libpng 1.0.x** | D3DX (`0x5ca2a0..0x5dd448`) | libpng | Derived from libpng 1.0.x with original notices in file headers |
| **DirectXTex** (block codecs) | D3DX / XG_D3DXTex (`0x5d2368..0x5d3ebc`, `0x607680..0x6099a0`) | MIT | Reconstructed following DirectXTex's `BC.cpp`/`BC.h` with MIT notice in file headers |
| **Havok** | `0x609d88..0x6bc700`, `0x6ffe08..0x7075b0` | Proprietary | Clean-room reconstructions (`phys_*`) from retail machine code |
| **Rockall** | `library:rockall` | Proprietary | Reconstructions from retail machine code |
| **Bink** | `BINK` section | Proprietary | Reconstructions from retail machine code |
| **Xbox 360 XDK** | Compilers, headers, import libraries | Proprietary | Excluded from repository (user-supplied under `local/`) |
