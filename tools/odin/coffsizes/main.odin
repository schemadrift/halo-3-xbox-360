package main

// Native PPC COFF symbols supply data bounds without LTCG's unnamed link contributions.
import "core:fmt"
import "core:os"
import "core:slice"
import "core:strings"

fail :: proc(msg, path: string) -> ! { fmt.eprintln("coffsizes:", msg, path); os.exit(2) }
u16le :: proc(b: []u8, o: int) -> u32 { return u32(b[o]) | u32(b[o+1]) << 8 }
u32le :: proc(b: []u8, o: int) -> u32 { return u32(b[o]) | u32(b[o+1]) << 8 | u32(b[o+2]) << 16 | u32(b[o+3]) << 24 }
Section :: struct { size, flags: u32 }
Symbol :: struct { name: string, sec: int, value: u32 }
read :: proc(path: string) -> []u8 {
 b, err := os.read_entire_file(path, context.allocator)
 if err != nil { fail("cannot read", path) }
 return b
}
coff :: proc(path: string, sizes: ^map[string]u32, conflicts: ^map[string]bool) {
 b := read(path)
 if len(b) < 20 || u16le(b, 0) != 0x1f2 { fail("not native PPC COFF", path) }
 nsec, symptr, nsym := int(u16le(b, 2)), int(u32le(b, 8)), int(u32le(b, 12))
 st := 20 + int(u16le(b, 16))
 strptr := symptr + 18*nsym
 if st + 40*nsec > len(b) || symptr < st + 40*nsec || strptr + 4 > len(b) { fail("truncated tables", path) }
 strsize := int(u32le(b, strptr))
 if strsize < 4 || strptr + strsize > len(b) { fail("invalid string table", path) }
 sections := make([]Section, nsec)
 for &sec, i in sections {
  o := st + 40*i
  sec.size = u32le(b, o+16)
  sec.flags = u32le(b, o+36)
 }
 syms := [dynamic]Symbol{}
 for i := 0; i < nsym; {
  o := symptr + 18*i
  aux := int(b[o+17])
  if i + aux >= nsym { fail("truncated auxiliary symbol", path) }
  sec := int(i16(u16le(b, o+12)))
  value, typ, storage := u32le(b, o+8), u16le(b, o+14), b[o+16]
  name: string
  if u32le(b, o) == 0 {
   off := int(u32le(b, o+4))
   if off < 4 || off >= strsize { fail("invalid symbol name", path) }
   start := strptr + off
   end := start
   for end < strptr + strsize && b[end] != 0 { end += 1 }
   if end == strptr + strsize { fail("unterminated symbol name", path) }
   name = string(b[start:end])
  } else {
   n := 0
   for n < 8 && b[o+n] != 0 { n += 1 }
   name = string(b[o:o+n])
  }
  if sec > 0 && sec <= nsec {
   // Section definition auxiliaries are metadata, not datums. Their length also covers uninitialized sections.
   section_def := storage == 3 && typ == 0 && value == 0 && aux > 0 && strings.has_prefix(name, ".")
   if section_def {
    sections[sec-1].size = max(sections[sec-1].size, u32le(b, o+18))
   } else if (storage == 2 || storage == 3) && typ & 0x20 == 0 && sections[sec-1].flags & 0x20000020 == 0 && sections[sec-1].flags & 0xc0 != 0 {
    append(&syms, Symbol{name, sec, value})
   }
  }
  i += 1 + aux
 }
 for s in syms {
  end := sections[s.sec-1].size
  if s.value > end { fail("symbol past section end", path) }
  for t in syms { if t.sec == s.sec && t.value > s.value { end = min(end, t.value) } }
  n := end - s.value
  if n == 0 { continue }
  if prev, ok := sizes^[s.name]; ok && prev != n {
   conflicts^[s.name] = true
   fmt.eprintf("coffsizes: conflicting sizes for %s (%d, %d); using judge fallback\n", s.name, prev, n)
  } else { sizes^[s.name] = n }
 }
}
USAGE :: "usage: coffsizes OBJECTS.txt OUTPUT.tsv"

main :: proc() {
 for a in os.args[1:] {
  if a == "-h" || a == "--help" {
   fmt.println(USAGE)
   return
  }
  if strings.has_prefix(a, "-") {
   fail(USAGE, a)
  }
 }
 if len(os.args) != 3 { fail(USAGE, "") }
 sizes := make(map[string]u32)
 conflicts := make(map[string]bool)
 for raw in strings.split_lines(string(read(os.args[1]))) {
  path := strings.trim_space(raw)
  if path != "" { coff(path, &sizes, &conflicts) }
 }
 names := [dynamic]string{}
 for name in sizes { if !conflicts[name] { append(&names, name) } }
 slice.sort(names[:])
 out := strings.builder_make()
 for name in names { fmt.sbprintf(&out, "%s\t%d\n", name, sizes[name]) }
 if os.write_entire_file(os.args[2], strings.to_string(out)) != nil { fail("cannot write", os.args[2]) }
 fmt.printf("coffsizes: %d symbols sized; %d conflicting names omitted\n", len(names), len(conflicts))
}
