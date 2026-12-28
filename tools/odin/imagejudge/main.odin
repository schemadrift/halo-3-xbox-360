package main

// imagejudge: whether a full-image build is retail's, decided from the produced files alone (README.md).

import "core:crypto/hash"
import "core:fmt"
import "core:os"
import "core:slice"
import "core:strconv"
import "core:strings"
import records "../unitrecords"

sha256_hex :: proc(data: []u8) -> string {
	digest := hash.hash_bytes(.SHA256, data)
	b := strings.builder_make()
	for x in digest {
		fmt.sbprintf(&b, "%02x", x)
	}
	return strings.to_string(b)
}

USAGE :: `usage: imagejudge [options] <retail.pe> <image.pe> <wpl.pe> <wpl.map> <units.txt>

Compares the base file of a full-image build (image.pe, after the XEX round trip) with retail's base file byte for
byte (and reports post-header 0x400..EOF byte diffs and SHA-256). Every differing byte must be explained by a row in
--allowances (default metadata/matching/judge-allowances.tsv), else the build FAILs:
  rich-header  the DOS stub and Rich header (0x3c..e_lfanew)
  pe-field     a specific NT header or section-table field (or bit mask FIELD&0xBITS)
  pdata-order  .pdata holds the same multiset of 8-byte entries (retired: .pdata is in retail order)
  pdata-entry  a named foreign .pdata entry (retired)
  own-data     lis/D-form operands reaching an owned datum's built copy (retired: unit data is spliced in place)
Also: each member a unit lists (its "from the records" line) is a function symbol of the unit's object at its retail
address in wpl.map; the units' objects define no other function there (save compiler SEH funclets); each owned datum
comes from its compiled unit at its retail address with retail's bytes; each member function is identical over its
extent (.pdata, else extents.json).

options:
  --root DIR         where unit paths and the default tables resolve (default .)
  --allowances TSV   allowance table (default metadata/matching/judge-allowances.tsv)
  --names TSV        retail functions (default local/debugnames/retail-names.tsv)
  --data-owners TSV  retail data by name (default metadata/matching/data-owners.tsv)
  --data-sizes TSV   compiler data sizes (optional; otherwise map/data-owners bounds)
  --data-units FILE  write units owning map data, or whose code reaches their file statics, to FILE and exit
  --extents JSON     function extents where .pdata has none (default local/bfb/extents.json)
  --json FILE        also write the verdict as JSON
  --list N           list at most N items of a kind in the summary (default 20)

Prints a summary ending in "imagejudge: PASS" or "imagejudge: FAIL (<n> reasons)". Exit 0 PASS, 1 FAIL, 2 input
error. It reads no build report: wpl's own verdicts are not trusted.`

// ---------------------------------------------------------------------------------------------------------- input

die :: proc(format: string, args: ..any) -> ! {
	fmt.eprintln(fmt.aprintf(format, ..args))
	os.exit(2)
}

read_file :: proc(path: string) -> []u8 {
	data, err := os.read_entire_file(path, context.allocator)
	if err != nil {
		die("imagejudge: cannot read %s", path)
	}
	return data
}

le16 :: proc(b: []u8, o: int) -> u32 {
	if o < 0 || o + 2 > len(b) {
		return 0
	}
	return u32(b[o]) | u32(b[o + 1]) << 8
}

le32 :: proc(b: []u8, o: int) -> u32 {
	if o < 0 || o + 4 > len(b) {
		return 0
	}
	return u32(b[o]) | u32(b[o + 1]) << 8 | u32(b[o + 2]) << 16 | u32(b[o + 3]) << 24
}

be32 :: proc(b: []u8, o: int) -> u32 {
	if o < 0 || o + 4 > len(b) {
		return 0
	}
	return u32(b[o]) << 24 | u32(b[o + 1]) << 16 | u32(b[o + 2]) << 8 | u32(b[o + 3])
}

is_hex :: proc(s: string) -> bool {
	if len(s) == 0 {
		return false
	}
	for c in transmute([]u8)s {
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')) {
			return false
		}
	}
	return true
}

parse_hex :: proc(s: string) -> (u64, bool) {
	t := strings.trim_prefix(strings.trim_prefix(strings.trim_space(s), "0x"), "0X")
	if !is_hex(t) {
		return 0, false
	}
	return strconv.parse_u64_of_base(t, 16)
}

join_path :: proc(root, path: string) -> string {
	if strings.has_prefix(path, "/") || root == "" || root == "." {
		return path
	}
	return strings.concatenate({strings.trim_right(root, "/"), "/", path})
}

// ------------------------------------------------------------------------------------------------------------- PE

Section :: struct {
	name:  string,
	vsize: u32,
	va:    u32,
	rsize: u32,
	ptr:   u32,
	flags: u32,
}

Pe :: struct {
	data:         []u8,
	e:            int, // e_lfanew
	nsec:         int,
	optsize:      int,
	base:         u64,
	size_headers: int,
	sections:     [dynamic]Section,
	block_end:    int, // the end of the NT headers and section table
}

parse_pe :: proc(data: []u8, path: string) -> Pe {
	p := Pe{data = data}
	if len(data) < 0x40 || data[0] != 'M' || data[1] != 'Z' {
		die("imagejudge: %s: not a PE (no MZ)", path)
	}
	p.e = int(le32(data, 0x3c))
	if p.e < 0x40 || p.e + 24 > len(data) || le32(data, p.e) != 0x00004550 {
		die("imagejudge: %s: no PE signature at e_lfanew 0x%x", path, p.e)
	}
	p.nsec = int(le16(data, p.e + 6))
	p.optsize = int(le16(data, p.e + 20))
	opt := p.e + 24
	p.base = u64(le32(data, opt + 28))
	p.size_headers = int(le32(data, opt + 60))
	st := opt + p.optsize
	for i in 0 ..< p.nsec {
		o := st + 40 * i
		if o + 40 > len(data) {
			die("imagejudge: %s: section table runs past the file", path)
		}
		n := 0
		for n < 8 && data[o + n] != 0 {
			n += 1
		}
		append(&p.sections, Section{name = string(data[o:o + n]), vsize = le32(data, o + 8), va = le32(data, o + 12), rsize = le32(data, o + 16), ptr = le32(data, o + 20), flags = le32(data, o + 36)})
	}
	p.block_end = st + 40 * p.nsec
	return p
}

// the section holding rva (-1: none)
section_at :: proc(p: ^Pe, rva: u64) -> int {
	for s, i in p.sections {
		span := u64(max(s.vsize, s.rsize))
		if u64(s.va) <= rva && rva < u64(s.va) + span {
			return i
		}
	}
	return -1
}

section_name :: proc(p: ^Pe, rva: u64) -> string {
	if rva < u64(p.size_headers) {
		return "headers"
	}
	i := section_at(p, rva)
	return i >= 0 ? p.sections[i].name : "-"
}

// a byte of a linked (not mapped) PE at rva: its file's bytes, zero past a section's raw data
linked_byte :: proc(p: ^Pe, rva: u64) -> (u8, bool) {
	i := section_at(p, rva)
	if i < 0 {
		return 0, false
	}
	s := p.sections[i]
	k := rva - u64(s.va)
	if k >= u64(s.vsize) && k >= u64(s.rsize) {
		return 0, false
	}
	if k < u64(s.rsize) {
		o := u64(s.ptr) + k
		if o < u64(len(p.data)) {
			return p.data[o], true
		}
		return 0, false
	}
	return 0, true
}

Field :: struct {
	off:  int,
	size: int,
	name: string,
}

// the NT headers (signature, file header, the PE32 optional header without its data directories)
NT_FIELDS := [?]Field {
	{0, 4, "Signature"},
	{4, 2, "FileHeader.Machine"},
	{6, 2, "FileHeader.NumberOfSections"},
	{8, 4, "FileHeader.TimeDateStamp"},
	{12, 4, "FileHeader.PointerToSymbolTable"},
	{16, 4, "FileHeader.NumberOfSymbols"},
	{20, 2, "FileHeader.SizeOfOptionalHeader"},
	{22, 2, "FileHeader.Characteristics"},
	{24, 2, "Optional.Magic"},
	{26, 1, "Optional.MajorLinkerVersion"},
	{27, 1, "Optional.MinorLinkerVersion"},
	{28, 4, "Optional.SizeOfCode"},
	{32, 4, "Optional.SizeOfInitializedData"},
	{36, 4, "Optional.SizeOfUninitializedData"},
	{40, 4, "Optional.AddressOfEntryPoint"},
	{44, 4, "Optional.BaseOfCode"},
	{48, 4, "Optional.BaseOfData"},
	{52, 4, "Optional.ImageBase"},
	{56, 4, "Optional.SectionAlignment"},
	{60, 4, "Optional.FileAlignment"},
	{64, 2, "Optional.MajorOperatingSystemVersion"},
	{66, 2, "Optional.MinorOperatingSystemVersion"},
	{68, 2, "Optional.MajorImageVersion"},
	{70, 2, "Optional.MinorImageVersion"},
	{72, 2, "Optional.MajorSubsystemVersion"},
	{74, 2, "Optional.MinorSubsystemVersion"},
	{76, 4, "Optional.Win32VersionValue"},
	{80, 4, "Optional.SizeOfImage"},
	{84, 4, "Optional.SizeOfHeaders"},
	{88, 4, "Optional.CheckSum"},
	{92, 2, "Optional.Subsystem"},
	{94, 2, "Optional.DllCharacteristics"},
	{96, 4, "Optional.SizeOfStackReserve"},
	{100, 4, "Optional.SizeOfStackCommit"},
	{104, 4, "Optional.SizeOfHeapReserve"},
	{108, 4, "Optional.SizeOfHeapCommit"},
	{112, 4, "Optional.LoaderFlags"},
	{116, 4, "Optional.NumberOfRvaAndSizes"},
}

SEC_FIELDS := [?]Field {
	{0, 8, "Name"},
	{8, 4, "VirtualSize"},
	{12, 4, "VirtualAddress"},
	{16, 4, "SizeOfRawData"},
	{20, 4, "PointerToRawData"},
	{24, 4, "PointerToRelocations"},
	{28, 4, "PointerToLinenumbers"},
	{32, 2, "NumberOfRelocations"},
	{34, 2, "NumberOfLinenumbers"},
	{36, 4, "Characteristics"},
}

DIR_NAMES := [16]string{"Export", "Import", "Resource", "Exception", "Security", "BaseReloc", "Debug", "Architecture", "GlobalPtr", "TLS", "LoadConfig", "BoundImport", "IAT", "DelayImport", "CLR", "Reserved"}

// the field of the NT block (from e_lfanew) byte k falls in: its name, start and size within the block
nt_field :: proc(p: ^Pe, k: int) -> (string, int, int) {
	opt_end := 24 + p.optsize
	if k < 24 + 96 {
		for f in NT_FIELDS {
			if f.off <= k && k < f.off + f.size {
				return f.name, f.off, f.size
			}
		}
		return "?", k, 1
	}
	if k < opt_end {
		d := (k - 120) / 8
		half := ((k - 120) % 8) < 4 ? "VirtualAddress" : "Size"
		name := d < 16 ? DIR_NAMES[d] : "?"
		return fmt.aprintf("DataDirectory[%d %s].%s", d, name, half), 120 + 8 * d + (half == "Size" ? 4 : 0), 4
	}
	s := (k - opt_end) / 40
	o := (k - opt_end) % 40
	for f in SEC_FIELDS {
		if f.off <= o && o < f.off + f.size {
			return fmt.aprintf("Section[%d].%s", s, f.name), opt_end + 40 * s + f.off, f.size
		}
	}
	return "?", k, 1
}

// a numeric field's value (false past the block)
field_number :: proc(p: ^Pe, start, size: int) -> (u64, bool) {
	if start + size > p.block_end - p.e {
		return 0, false
	}
	v: u64 = 0
	for i := size - 1; i >= 0; i -= 1 {
		v = v << 8 | u64(p.data[p.e + start + i])
	}
	return v, true
}

// section s's name for field names: retail's, else the built image's
section_label :: proc(retail, image: ^Pe, s: int) -> string {
	if s < len(retail.sections) {
		return retail.sections[s].name
	}
	if s < len(image.sections) {
		return image.sections[s].name
	}
	return "?"
}

// whether va lies in a section of p that is initialized data and not writable (IMAGE_SCN_MEM_WRITE clear)
read_only_at :: proc(p: ^Pe, va: u64) -> bool {
	for s in p.sections {
		lo := p.base + u64(s.va)
		if lo <= va && va < lo + u64(max(s.vsize, s.rsize)) {
			return s.flags & 0x80000000 == 0 && s.flags & 0x40 != 0
		}
	}
	return false
}

// a field's value as printed: "-" past the block, the name for a section name, else hexadecimal
field_value :: proc(p: ^Pe, start, size: int, is_name: bool) -> string {
	if start + size > p.block_end - p.e {
		return "-"
	}
	o := p.e + start
	if is_name {
		n := 0
		for n < 8 && p.data[o + n] != 0 {
			n += 1
		}
		return fmt.aprintf("%q", string(p.data[o:o + n]))
	}
	v: u64 = 0
	for i := size - 1; i >= 0; i -= 1 {
		v = v << 8 | u64(p.data[o + i])
	}
	return fmt.aprintf("0x%x", v)
}

// the Rich header's entry count (-1: none found) between the DOS stub and e_lfanew
rich_entries :: proc(p: ^Pe) -> int {
	d := p.data
	for o := 0x40; o + 8 <= p.e; o += 4 {
		if le32(d, o) == 0x68636952 { 	// "Rich"
			key := le32(d, o + 4)
			for s := 0x40; s < o; s += 4 {
				if le32(d, s) ~ key == 0x536e6144 { 	// "DanS"
					return (o - s - 16) / 8
				}
			}
			return -1
		}
	}
	return -1
}

// ------------------------------------------------------------------------------------------------------------ map

Sym :: struct {
	va:     u64,
	sec:    int,
	name:   string,
	func:   bool,
	object: string, // the Lib:Object column after its last ':'
}

Group :: struct {
	va:   u64,
	size: u64,
	name: string,
}

Link_Map :: struct {
	syms:   [dynamic]Sym, // by address
	groups: [dynamic]Group, // by address
}

parse_map :: proc(text: string, wpl: ^Pe) -> Link_Map {
	m: Link_Map
	for raw in strings.split_lines(text) {
		line := strings.trim_right(raw, "\r ")
		f := strings.fields(line)
		if len(f) < 4 || len(f[0]) != 13 || f[0][4] != ':' || !is_hex(f[0][:4]) || !is_hex(f[0][5:]) {
			continue
		}
		sec64, _ := strconv.parse_u64_of_base(f[0][:4], 16)
		off, _ := strconv.parse_u64_of_base(f[0][5:], 16)
		sec := int(sec64)
		if len(f[2]) == 8 && is_hex(f[2]) {
			va, _ := strconv.parse_u64_of_base(f[2], 16)
			k := 3
			func := false
			for k < len(f) && (f[k] == "f" || f[k] == "i") {
				if f[k] == "f" {
					func = true
				}
				k += 1
			}
			column := strings.join(f[k:], " ")
			object := column
			if i := strings.last_index_byte(column, ':'); i >= 0 {
				object = strings.trim_space(column[i + 1:])
			}
			append(&m.syms, Sym{va = va, sec = sec, name = f[1], func = func, object = object})
		} else if len(f[1]) == 9 && f[1][8] == 'H' && is_hex(f[1][:8]) {
			// a section group: start, length, name, class
			size, _ := strconv.parse_u64_of_base(f[1][:8], 16)
			if sec >= 1 && sec <= len(wpl.sections) {
				append(&m.groups, Group{va = wpl.base + u64(wpl.sections[sec - 1].va) + off, size = size, name = f[2]})
			}
		}
	}
	slice.stable_sort_by(m.syms[:], proc(a, b: Sym) -> bool {return a.va < b.va})
	slice.stable_sort_by(m.groups[:], proc(a, b: Group) -> bool {return a.va < b.va})
	return m
}

// a string literal's size in bytes from its decorated name: ??_C@_0<length>@... (char) or ??_C@_1<length>@...
// (wchar_t, the length in bytes too); the length is one digit for 1-10, else hex digits A-P ended by '@' (0 if not a
// literal's name)
literal_size :: proc(name: string) -> u64 {
	if strings.has_prefix(name, "__real@") {
		hex := name[7:]
		if len(hex) == 8 && is_hex(hex) {
			return 4
		}
		if len(hex) == 16 && is_hex(hex) {
			return 8
		}
		return 0
	}
	if !strings.has_prefix(name, "??_C@_") || len(name) < 8 || (name[6] != '0' && name[6] != '1') {
		return 0
	}
	c := name[7]
	if c >= '0' && c <= '9' {
		return u64(c - '0') + 1
	}
	n: u64 = 0
	for i := 7; i < len(name); i += 1 {
		ch := name[i]
		if ch == '@' {
			return n
		}
		if ch < 'A' || ch > 'P' {
			return 0
		}
		n = n * 16 + u64(ch - 'A')
	}
	return 0
}

// the first symbol at or above va
sym_lower :: proc(m: ^Link_Map, va: u64) -> int {
	lo, hi := 0, len(m.syms)
	for lo < hi {
		mid := (lo + hi) / 2
		if m.syms[mid].va < va {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo
}

// "SYMBOL+0xoff [object]" of the nearest symbol at or below va (absolute zero-address symbols skipped)
nearest :: proc(m: ^Link_Map, va: u64) -> string {
	k := sym_lower(m, va + 1) - 1
	for k >= 0 && m.syms[k].va == 0 {
		k -= 1
	}
	if k < 0 {
		return "-"
	}
	s := m.syms[k]
	if s.va == va {
		return fmt.aprintf("%s [%s]", s.name, s.object)
	}
	return fmt.aprintf("%s+0x%x [%s]", s.name, va - s.va, s.object)
}

is_stub_object :: proc(o: string) -> bool {
	return strings.has_prefix(o, "blob_")
}

// --------------------------------------------------------------------------------------------- retail's functions

Func :: struct {
	rva:   u64,
	size:  u64,
	from:  string, // where the extent comes from: pdata, extents, names
	name:  string,
	obj:   string, // retail-names.tsv's object
	named: bool,
}

// ------------------------------------------------------------------------------------------------ PowerPC (BE words)

Effect :: struct {
	may_write:  u32, // GPRs the instruction may write (a call: the volatile ones)
	must_write: u32, // GPRs it certainly writes
	may_read:   u32, // GPRs it may read
}

VOLATILE :: u32(0x1FF9) // r0, r3-r12

gpr :: proc(r: u32) -> u32 {
	return u32(1) << r
}

// the general registers an instruction reads and writes; unknown forms count as reading and writing their fields
effect :: proc(w: u32) -> Effect {
	op := w >> 26
	rt := (w >> 21) & 31
	ra := (w >> 16) & 31
	rb := (w >> 11) & 31
	base := ra != 0 ? gpr(ra) : 0
	e: Effect
	switch op {
	case 7, 8, 12, 13: 	// mulli subfic addic addic.
		e.must_write = gpr(rt)
		e.may_read = gpr(ra)
	case 14, 15: 	// addi addis (rA 0: li lis)
		e.must_write = gpr(rt)
		e.may_read = base
	case 2, 3, 10, 11: 	// tdi twi cmpli cmpi
		e.may_read = gpr(ra)
	case 16, 18: 	// bc b: with LK a call
		if w & 1 != 0 {
			e.may_write = VOLATILE
		}
	case 19: 	// bclrl bcctrl call; bclr, bcctr, condition register logic and isync touch no GPR
		xo := (w >> 1) & 0x3FF
		if (xo == 16 || xo == 528) && w & 1 != 0 {
			e.may_write = VOLATILE
		}
	case 17: 	// sc
		e.may_write = VOLATILE
		e.may_read = VOLATILE
	case 20: 	// rlwimi
		e.must_write = gpr(ra)
		e.may_read = gpr(rt) | gpr(ra)
	case 21: 	// rlwinm
		e.must_write = gpr(ra)
		e.may_read = gpr(rt)
	case 23: 	// rlwnm
		e.must_write = gpr(ra)
		e.may_read = gpr(rt) | gpr(rb)
	case 24 ..= 29: 	// ori oris xori xoris andi. andis.
		e.must_write = gpr(ra)
		e.may_read = gpr(rt)
	case 30: 	// rld*
		e.must_write = gpr(ra)
		e.may_read = gpr(rt) | gpr(ra) | gpr(rb)
	case 32, 34, 40, 42: 	// lwz lbz lhz lha
		e.must_write = gpr(rt)
		e.may_read = base
	case 33, 35, 41, 43: 	// lwzu lbzu lhzu lhau
		e.must_write = gpr(rt) | gpr(ra)
		e.may_read = gpr(ra)
	case 46: 	// lmw
		for r := rt; r < 32; r += 1 {
			e.must_write |= gpr(r)
		}
		e.may_read = base
	case 36, 38, 44: 	// stw stb sth
		e.may_read = gpr(rt) | base
	case 37, 39, 45: 	// stwu stbu sthu
		e.must_write = gpr(ra)
		e.may_read = gpr(rt) | gpr(ra)
	case 47: 	// stmw
		for r := rt; r < 32; r += 1 {
			e.may_read |= gpr(r)
		}
		e.may_read |= base
	case 48, 50, 52, 54: 	// lfs lfd stfs stfd
		e.may_read = base
	case 49, 51, 53, 55: 	// their update forms
		e.must_write = gpr(ra)
		e.may_read = gpr(ra)
	case 58: 	// ld ldu lwa
		e.must_write = gpr(rt)
		if w & 3 == 1 {
			e.must_write |= gpr(ra)
		}
		e.may_read = base
	case 62: 	// std stdu
		e.may_read = gpr(rt) | base
		if w & 3 == 1 {
			e.must_write = gpr(ra)
		}
	case 59, 63: 	// floating arithmetic
	case 4, 5, 6: 	// VMX, VMX128 (indexed loads and stores read rA, rB)
		e.may_read = gpr(ra) | gpr(rb)
	case 31:
		e = effect31(w, rt, ra, rb)
	case:
		e.may_write = gpr(rt) | gpr(ra)
		e.may_read = gpr(rt) | gpr(ra) | gpr(rb)
	}
	e.may_write |= e.must_write
	return e
}

effect31 :: proc(w, rt, ra, rb: u32) -> Effect {
	e: Effect
	xo := (w >> 1) & 0x3FF
	ab := (ra != 0 ? gpr(ra) : 0) | gpr(rb)
	switch xo {
	case 23, 87, 279, 343, 341, 21, 534, 790, 20, 84: 	// lwzx lbzx lhzx lhax lwax ldx lwbrx lhbrx lwarx ldarx
		e.must_write = gpr(rt)
		e.may_read = ab
	case 55, 119, 311, 375, 373, 53: 	// lwzux lbzux lhzux lhaux lwaux ldux
		e.must_write = gpr(rt) | gpr(ra)
		e.may_read = gpr(ra) | gpr(rb)
	case 151, 215, 407, 149, 662, 918, 150, 214: 	// stwx stbx sthx stdx stwbrx sthbrx stwcx. stdcx.
		e.may_read = gpr(rt) | ab
	case 183, 247, 439, 181: 	// stwux stbux sthux stdux
		e.must_write = gpr(ra)
		e.may_read = gpr(rt) | gpr(ra) | gpr(rb)
	case 535, 599, 663, 727, 983, 6, 38, 7, 39, 71, 103, 359, 135, 167, 199, 231, 487, 519, 551, 647, 679, 775, 807, 903, 935:
		// floating and vector indexed loads and stores
		e.may_read = ab
	case 567, 631, 695, 759: 	// lfsux lfdux stfsux stfdux
		e.must_write = gpr(ra)
		e.may_read = gpr(ra) | gpr(rb)
	case 28, 60, 444, 412, 316, 476, 124, 284, 24, 536, 792, 27, 539, 794:
		// and andc or orc xor nand nor eqv slw srw sraw sld srd srad
		e.must_write = gpr(ra)
		e.may_read = gpr(rt) | gpr(rb)
	case 824, 826, 827, 26, 58, 954, 922, 986: 	// srawi sradi cntlzw cntlzd extsb extsh extsw
		e.must_write = gpr(ra)
		e.may_read = gpr(rt)
	case 339, 371, 19, 83: 	// mfspr mftb mfcr mfmsr
		e.must_write = gpr(rt)
	case 467, 144, 146, 178: 	// mtspr mtcrf mtmsr mtmsrd
		e.may_read = gpr(rt)
	case 0, 32, 4, 68: 	// cmp cmpl tw td
		e.may_read = gpr(ra) | gpr(rb)
	case 598, 854, 278, 246, 86, 54, 1014, 982, 470: 	// sync eieio dcbt dcbtst dcbf dcbst dcbz icbi dcbi
		e.may_read = ab
	case:
		switch xo & 0x1FF { 	// XO-form arithmetic (OE in bit 10)
		case 266, 10, 138, 40, 8, 136, 235, 75, 11, 491, 459, 233, 73, 9, 489, 457:
			e.must_write = gpr(rt)
			e.may_read = gpr(ra) | gpr(rb)
		case 202, 234, 200, 232, 104: 	// addze addme subfze subfme neg
			e.must_write = gpr(rt)
			e.may_read = gpr(ra)
		case:
			e.may_write = gpr(rt) | gpr(ra)
			e.may_read = gpr(rt) | gpr(ra) | gpr(rb)
		}
	}
	return e
}

// an instruction whose 16-bit immediate is the low half of an address off a base register (D-form addi, ori, loads
// and stores; DS-form ld/std): the base register and the displacement (ori: zero-extended, OR'ed)
use_of :: proc(w: u32) -> (base: u32, disp: i64, is_or: bool, ok: bool) {
	op := w >> 26
	switch op {
	case 14, 32 ..= 55:
		ra := (w >> 16) & 31
		if ra != 0 {
			return ra, i64(i16(u16(w & 0xFFFF))), false, true
		}
	case 58, 62:
		ra := (w >> 16) & 31
		if ra != 0 {
			return ra, i64(i16(u16(w & 0xFFFC))), false, true
		}
	case 24:
		return (w >> 21) & 31, i64(w & 0xFFFF), true, true
	}
	return
}

is_lis :: proc(w: u32) -> (u32, bool) {
	if w >> 26 == 15 && (w >> 16) & 31 == 0 {
		return (w >> 21) & 31, true
	}
	return 0, false
}

// the same D-form instruction but for its 16-bit immediate (DS-form: its two low bits are the opcode's)
same_but_immediate :: proc(a, b: u32) -> bool {
	if a >> 16 != b >> 16 {
		return false
	}
	switch a >> 26 {
	case 14, 15, 24, 32 ..= 55:
		return true
	case 58, 62:
		return a & 3 == b & 3
	}
	return false
}

// the address a lis and its use form
address_of :: proc(lis, use: u32) -> u64 {
	hi := u64(lis & 0xFFFF) << 16
	_, disp, is_or, _ := use_of(use)
	if is_or {
		return (hi | u64(disp)) & 0xFFFF_FFFF
	}
	return u64(i64(hi) + disp) & 0xFFFF_FFFF
}

// ------------------------------------------------------------------------------------------------------ allowances

// metadata/matching/judge-allowances.tsv: kind, item, reason, removal condition. Only what a row names exactly is
// excused; a kind with no row excuses nothing.
//   rich-header  (any item)                    the DOS stub, Rich header and e_lfanew may differ
//   pe-field     FIELD or FIELD&MASK           that NT header / section table field (only MASK's bits) may differ;
//                                              FIELD as the summary names it: FileHeader.NumberOfSections,
//                                              DataDirectory[9 TLS].Size, Section[10 .XBLD].VirtualSize, and
//                                              Section[11 .reloc] for a section header one image lacks
//   pdata-order  (any item)                    .pdata may hold its entries in another order
//   pdata-entry  foreign SYMBOL [OBJECT]       a built .pdata entry whose function is that map symbol may be extra
//   own-data     (any item)                    lis/D-form operands may reach units' owned data at its built copy
ALLOWANCE_KINDS := [?]string{"rich-header", "pe-field", "pdata-order", "pdata-entry", "own-data"}

Allowance :: struct {
	kind, item, reason, removal: string,
	field:                       string, // pe-field: the field's name, without a mask
	mask:                        u64, // pe-field: the bits that may differ
	used:                        bool,
	bytes:                       int, // the differing bytes it covered
	excused:                     [dynamic]string, // what it excused (with retail's and the built values)
}

load_allowances :: proc(path: string) -> [dynamic]Allowance {
	data, err := os.read_entire_file(path, context.allocator)
	if err != nil {
		die("imagejudge: no allowance table %s (every exception the judge makes is a row there)", path)
	}
	out := [dynamic]Allowance{}
	for raw, n in strings.split_lines(string(data)) {
		line := strings.trim_right(raw, "\r")
		if line == "" || strings.has_prefix(line, "#") || (n == 0 && strings.has_prefix(line, "kind\t")) {
			continue
		}
		f := strings.split(line, "\t")
		if len(f) != 4 || f[0] == "" || f[1] == "" || f[2] == "" || f[3] == "" {
			die("imagejudge: %s:%d: a row is kind, item, reason, removal condition (4 tab-separated columns, none empty)", path, n + 1)
		}
		a := Allowance{kind = f[0], item = f[1], reason = f[2], removal = f[3], mask = ~u64(0)}
		if !slice.contains(ALLOWANCE_KINDS[:], a.kind) {
			die("imagejudge: %s:%d: unknown kind %s (rich-header, pe-field, pdata-order, pdata-entry, own-data)", path, n + 1, a.kind)
		}
		switch a.kind {
		case "pe-field":
			a.field = a.item
			if i := strings.index_byte(a.item, '&'); i >= 0 {
				m, ok := parse_hex(a.item[i + 1:])
				if !ok || m == 0 {
					die("imagejudge: %s:%d: a pe-field mask is FIELD&0xBITS", path, n + 1)
				}
				a.field = a.item[:i]
				a.mask = m
			}
		case "pdata-entry":
			if !strings.has_prefix(a.item, "foreign ") || !strings.has_suffix(a.item, "]") || !strings.contains(a.item, " [") {
				die("imagejudge: %s:%d: a pdata-entry item is `foreign SYMBOL [OBJECT]`", path, n + 1)
			}
		}
		for b in out {
			if b.kind == a.kind && (b.item == a.item || (a.kind != "pe-field" && a.kind != "pdata-entry")) {
				die("imagejudge: %s:%d: %s %s listed twice", path, n + 1, a.kind, a.item)
			}
		}
		append(&out, a)
	}
	return out
}

// the allowance of a kind (and item, when given; -1: none)
allowance_of :: proc(list: []Allowance, kind: string, item := "") -> int {
	for a, i in list {
		if a.kind == kind && (item == "" || a.item == item) {
			return i
		}
	}
	return -1
}

// ------------------------------------------------------------------------------------------------------- the judge

Unit :: struct {
	path:    string,
	object:  string,
	members: [dynamic]u64, // rvas
}

Datum :: struct {
	name:     string,
	unit:     int,
	built:    u64, // its address in the build
	size:     u64,
	size_source: string,
	retail:   u64, // its address in retail (from data-owners.tsv by name)
	located:  bool,
	how:      string, // how it was located, or why not
	compared: bool,
	differ:   int, // words of its contents that differ from retail's (own-data pointers mapped)
	refs:     int, // operand pairs explained through it
}

Owner_Row :: struct {
	retail: u64,
	votes:  int,
	offset: u64,
	object: string,
}

Pair_Note :: struct {
	va:     u64, // the use's address
	lis_va: u64,
	ar, ab: u64, // the address formed in retail and in the build
	datum:  int,
	ok:     bool,
	why:    string,
}

Member :: struct {
	rva:       u64,
	unit:      int,
	name:      string,
	extent:    u64,
	from:      string,
	compiled:  bool, // a function symbol of the unit's object at its address
	problems:  [dynamic]string, // provenance problems
	own_words: int, // differing words explained as own-data operands
	bad_bytes: int, // unexplained differing bytes in its extent
	first_bad: u64,
}

Reason :: struct {
	check: string,
	text:  string,
}

Run :: struct {
	off, end: u64, // [off, end) holds the differing bytes
	n:        int,
}

CLASS_PDATA :: u8(1)
CLASS_OWN :: u8(2)
CLASS_BAD :: u8(3)

pe_is_code :: proc(p: ^Pe, rva: u64) -> bool {
	i := section_at(p, rva)
	return i >= 0 && p.sections[i].flags & 0x2000_0020 != 0
}

// all retail function RVAs compiled by u.object: explicit members plus compiler-generated unit functions in wpl.map
unit_code_rvas :: proc(u: Unit, lm: ^Link_Map, funcs: ^map[u64]Func, base: u64) -> [dynamic]u64 {
	out := make([dynamic]u64, 0, len(u.members) + 4)
	seen := make(map[u64]bool)
	for m in u.members {
		seen[m] = true
		append(&out, m)
	}
	for s in lm.syms {
		if !s.func || s.sec == 0 || s.object != u.object || s.va < base {
			continue
		}
		if strings.has_prefix(s.name, "__wpl_keep_") && s.va >= base + 0x11df900 {
			continue
		}
		rva := s.va - base
		if rva in funcs && !seen[rva] {
			seen[rva] = true
			append(&out, rva)
		}
	}
	return out
}

Crt_Addr_Ref :: struct {
	va:     u64,
	is_mem: bool,
}

// locate retail's __xc_a..__xc_z C++ dynamic initializer pointer table at the start of .data:
// the longest zero-delimited run of non-zero known .text function start VAs in the first 0x2000 bytes of .data
find_retail_xcu_entries :: proc(retail: ^Pe, funcs: ^map[u64]Func) -> [dynamic]u64 {
	best := make([dynamic]u64)
	data_idx := -1
	for s, i in retail.sections {
		if s.name == ".data" {
			data_idx = i
			break
		}
	}
	if data_idx < 0 {
		return best
	}
	sec := retail.sections[data_idx]
	limit := int(sec.va + min(min(sec.vsize, sec.rsize), 0x2000))
	if limit > len(retail.data) {
		limit = len(retail.data)
	}
	off := int(sec.va)
	for off + 12 <= limit {
		if be32(retail.data, off) != 0 {
			off += 4
			continue
		}
		cur := make([dynamic]u64)
		p := off + 4
		valid := false
		for p + 4 <= limit {
			w := u64(be32(retail.data, p))
			if w == 0 {
				valid = len(cur) > 0
				break
			}
			if w < retail.base {
				break
			}
			rva := w - retail.base
			if !pe_is_code(retail, rva) || rva not_in funcs {
				break
			}
			append(&cur, rva)
			p += 4
		}
		if valid && len(cur) > len(best) {
			delete(best)
			best = cur
		} else {
			delete(cur)
		}
		off = valid ? p : off + 4
	}
	return best
}

// decode the retail atexit destructor RVA registered by a .CRT$XCU initializer E (false if E registers none)
decode_crt_atexit_partner :: proc(retail: ^Pe, e_rva, e_size: u64, funcs: ^map[u64]Func, atexit_rvas: ^map[u64]bool) -> (u64, bool) {
	R := retail.data
	base := retail.base
	if e_rva + e_size > u64(len(R)) {
		return 0, false
	}
	n := int(e_size / 4)
	for k := n - 1; k >= 0; k -= 1 {
		w := be32(R, int(e_rva) + 4 * k)
		if w >> 26 != 18 || w & 2 != 0 {
			continue
		}
		li := i64(i32(w & 0x03FF_FFFC) << 6 >> 6)
		target := u64(i64(e_rva) + 4 * i64(k) + li)
		if len(atexit_rvas^) > 0 {
			if target not_in atexit_rvas^ {
				continue
			}
		} else if target not_in funcs^ {
			continue
		}
		for j := k - 1; j >= 0; j -= 1 {
			uw := be32(R, int(e_rva) + 4 * j)
			if effect(uw).may_write & gpr(3) == 0 {
				continue
			}
			writes_r3_addr := (uw >> 26 == 14 && (uw >> 21) & 31 == 3 && (uw >> 16) & 31 != 0) ||
				(uw >> 26 == 24 && (uw >> 16) & 31 == 3)
			if !writes_r3_addr {
				break
			}
			reg, _, _, ok := use_of(uw)
			if !ok {
				break
			}
			for i := j - 1; i >= 0; i -= 1 {
				lw := be32(R, int(e_rva) + 4 * i)
				if effect(lw).may_write & gpr(reg) == 0 {
					continue
				}
				if rt, l := is_lis(lw); l && rt == reg {
					cand_va := address_of(lw, uw)
					if cand_va >= base {
						cand_rva := cand_va - base
						if pe_is_code(retail, cand_rva) && cand_rva in funcs^ {
							return cand_rva, true
						}
					}
				}
				break
			}
			break
		}
	}
	return 0, false
}

collect_retail_fn_addrs :: proc(R: []u8, rva, size: u64, out: ^[dynamic]Crt_Addr_Ref) {
	if rva + size > u64(len(R)) {
		return
	}
	n := int(size / 4)
	for k in 0 ..< n {
		uw := be32(R, int(rva) + 4 * k)
		reg, disp_r, is_or_r, ok := use_of(uw)
		if !ok {
			continue
		}
		is_mem := uw >> 26 >= 32
		for i := k - 1; i >= 0; i -= 1 {
			lw := be32(R, int(rva) + 4 * i)
			if effect(lw).may_write & gpr(reg) == 0 {
				continue
			}
			if rt, l := is_lis(lw); l && rt == reg {
				append(out, Crt_Addr_Ref{va = address_of(lw, uw), is_mem = is_mem})
			} else if !is_or_r && lw >> 26 == 14 && (lw >> 21) & 31 == reg && (lw >> 16) & 31 != 0 {
				reg0 := (lw >> 16) & 31
				for j := i - 1; j >= 0; j -= 1 {
					lw0 := be32(R, int(rva) + 4 * j)
					if effect(lw0).may_write & gpr(reg0) == 0 {
						continue
					}
					if rt0, l0 := is_lis(lw0); l0 && rt0 == reg0 {
						ar := u64(i64(address_of(lw0, lw)) + disp_r) & 0xFFFF_FFFF
						append(out, Crt_Addr_Ref{va = ar, is_mem = is_mem})
					}
					break
				}
			}
			break
		}
	}
}

obj_defines_func :: proc(lm: ^Link_Map, va: u64, object: string) -> bool {
	for k := sym_lower(lm, va); k < len(lm.syms) && lm.syms[k].va == va; k += 1 {
		if lm.syms[k].func && lm.syms[k].sec != 0 && lm.syms[k].object == object {
			return true
		}
	}
	return false
}

// attribute compiler-generated .CRT$XCU dynamic initializers (??__E) and their registered atexit destructors (??__F)
// to owning units purely from retail's .CRT$XCU table, retail's instructions, and located writable unit datums
attribute_crt_initializers :: proc(retail: ^Pe, funcs: ^map[u64]Func, lm: ^Link_Map, units: []Unit, datums: []Datum) -> map[u64]int {
	crt_unit := make(map[u64]int)
	xcu := find_retail_xcu_entries(retail, funcs)
	if len(xcu) == 0 {
		return crt_unit
	}
	atexit_rvas := make(map[u64]bool)
	for r, fn in funcs^ {
		if fn.name == "atexit" || fn.name == "_atexit" {
			atexit_rvas[r] = true
		}
	}
	Crt_Slot :: struct {
		e_rva:             u64,
		f_rva:             u64,
		has_f:             bool,
		atexit_only_empty: bool,
		datum_units:       map[int]bool,
	}
	R := retail.data
	base := retail.base
	slots := make([]Crt_Slot, len(xcu))
	for e_rva, idx in xcu {
		efn := funcs^[e_rva]
		f_rva, has_f := decode_crt_atexit_partner(retail, e_rva, efn.size, funcs, &atexit_rvas)
		atexit_empty := false
		if has_f {
			ffn := funcs^[f_rva]
			atexit_empty = efn.size == 12 && ffn.size == 4 && f_rva + 4 <= u64(len(R)) && be32(R, int(f_rva)) == 0x4e80_0020
		}
		refs := make([dynamic]Crt_Addr_Ref)
		collect_retail_fn_addrs(R, e_rva, efn.size, &refs)
		if has_f {
			collect_retail_fn_addrs(R, f_rva, funcs^[f_rva].size, &refs)
		}
		// mark writable located datums hit in [retail, retail + size), ignoring one-past-end sentinels of another hit datum
		hit_datums := make(map[int]bool)
		for ref in refs {
			if has_f && ref.va == base + f_rva {
				continue
			}
			if read_only_at(retail, ref.va) {
				continue
			}
			for d, di in datums {
				if d.located && !read_only_at(retail, d.retail) && d.retail <= ref.va && ref.va < d.retail + d.size {
					if ref.is_mem || ref.va > d.retail {
						hit_datums[di] = true
					}
				}
			}
		}
		for ref in refs {
			if has_f && ref.va == base + f_rva {
				continue
			}
			if read_only_at(retail, ref.va) || ref.is_mem {
				continue
			}
			end_of_hit := false
			for di in hit_datums {
				if datums[di].retail + datums[di].size == ref.va {
					end_of_hit = true
					break
				}
			}
			if end_of_hit {
				continue
			}
			for d, di in datums {
				if d.located && !read_only_at(retail, d.retail) && d.retail <= ref.va && ref.va < d.retail + d.size {
					hit_datums[di] = true
				}
			}
		}
		dunits := make(map[int]bool)
		for di in hit_datums {
			dunits[datums[di].unit] = true
		}
		slots[idx] = Crt_Slot{
			e_rva             = e_rva,
			f_rva             = f_rva,
			has_f             = has_f,
			atexit_only_empty = atexit_empty,
			datum_units       = dunits,
		}
	}
	for u, ui in units {
		explicit := make(map[u64]bool)
		for m in u.members {
			explicit[m] = true
		}
		s := 0
		for s < len(slots) {
			in_obj := obj_defines_func(lm, base + slots[s].e_rva, u.object) &&
				(!slots[s].has_f || obj_defines_func(lm, base + slots[s].f_rva, u.object))
			if !in_obj {
				s += 1
				continue
			}
			hi := s
			for hi + 1 < len(slots) {
				nxt := slots[hi + 1]
				if !(obj_defines_func(lm, base + nxt.e_rva, u.object) && (!nxt.has_f || obj_defines_func(lm, base + nxt.f_rva, u.object))) {
					break
				}
				hi += 1
			}
			anchored := false
			valid := true
			for k in s ..= hi {
				sl := slots[k]
				if len(sl.datum_units) == 1 && sl.datum_units[ui] {
					anchored = true
				} else if explicit[sl.e_rva] && (!sl.has_f || explicit[sl.f_rva]) {
					anchored = true
				} else if len(sl.datum_units) == 0 && sl.atexit_only_empty {
					// allowed only inside an anchored contiguous run of u.object
				} else {
					valid = false
					break
				}
			}
			if valid && anchored {
				for k in s ..= hi {
					sl := slots[k]
					if prev, clash := crt_unit[sl.e_rva]; clash && prev != ui {
						crt_unit[sl.e_rva] = -1
					} else {
						crt_unit[sl.e_rva] = ui
					}
					if sl.has_f {
						if prev, clash := crt_unit[sl.f_rva]; clash && prev != ui {
							crt_unit[sl.f_rva] = -1
						} else {
							crt_unit[sl.f_rva] = ui
						}
					}
				}
			}
			s = hi + 1
		}
	}
	return crt_unit
}

main :: proc() {
	root := "."
	names_path := "local/debugnames/retail-names.tsv"
	owners_path := "metadata/matching/data-owners.tsv"
	extents_path := "local/bfb/extents.json"
	allowances_path := "metadata/matching/judge-allowances.tsv"
	json_path := ""
	sizes_path := ""
	data_units_path := ""
	list_max := 20
	pos := [dynamic]string{}
	args := os.args[1:]
	for i := 0; i < len(args); i += 1 {
		a := args[i]
		switch a {
		case "-h", "--help":
			fmt.println(USAGE)
			os.exit(0)
		case "--root", "--names", "--data-sizes", "--data-units", "--data-owners", "--extents", "--allowances", "--json", "--list":
			if i + 1 >= len(args) {
				die("imagejudge: %s needs a value", a)
			}
			v := args[i + 1]
			i += 1
			switch a {
			case "--root":
				root = v
			case "--names":
				names_path = v
			case "--data-owners":
				owners_path = v
			case "--data-sizes":
				sizes_path = v
			case "--data-units":
				data_units_path = v
			case "--extents":
				extents_path = v
			case "--allowances":
				allowances_path = v
			case "--json":
				json_path = v
			case "--list":
				n, ok := strconv.parse_int(v)
				if !ok || n < 1 {
					die("imagejudge: --list needs a positive number")
				}
				list_max = n
			}
		case:
			if strings.has_prefix(a, "--") {
				die("imagejudge: unknown option %s\n\n%s", a, USAGE)
			}
			append(&pos, a)
		}
	}
	if len(pos) != 5 {
		die(USAGE)
	}
	retail_path, image_path, wpl_path, map_path, units_path := pos[0], pos[1], pos[2], pos[3], pos[4]
	retail := parse_pe(read_file(retail_path), retail_path)
	image := parse_pe(read_file(image_path), image_path)
	wpl := parse_pe(read_file(wpl_path), wpl_path)
	lm := parse_map(string(read_file(map_path)), &wpl)
	if len(lm.syms) == 0 {
		die("imagejudge: %s: no symbols (not a linker map?)", map_path)
	}
	base := retail.base
	R := retail.data
	B := image.data

	// ---- the allowances: every exception the judge makes is a row of this table, nothing else is excused
	allowances := load_allowances(join_path(root, allowances_path))

	// ---- the units and their members
	units := [dynamic]Unit{}
	unit_of_object := make(map[string]int)
	{
		text := string(read_file(units_path))
		for raw in strings.split_lines(text) {
			line := strings.trim_space(raw)
			if line == "" || strings.has_prefix(line, "#") {
				continue
			}
			if t := strings.index_byte(line, '\t'); t >= 0 {
				line = line[:t]
			}
			utext := string(read_file(join_path(root, line)))
			rvas, record_error := records.parse(utext)
			if record_error != "" { die("imagejudge: %s: %s", line, record_error) }
			u := Unit{path = line}
			for rva in rvas {
				append(&u.members, u64(rva))
			}
			file := line[strings.last_index_byte(line, '/') + 1:]
			if d := strings.last_index_byte(file, '.'); d > 0 {
				file = file[:d]
			}
			u.object = strings.concatenate({file, ".obj"})
			if prev, dup := unit_of_object[u.object]; dup {
				die("imagejudge: %s and %s compile to one object name %s", units[prev].path, line, u.object)
			}
			unit_of_object[u.object] = len(units)
			append(&units, u)
		}
	}

	data_sizes := make(map[string]u64)
	if sizes_path != "" {
		for line in strings.split_lines(string(read_file(join_path(root, sizes_path)))) {
			if strings.trim_space(line) == "" { continue }
			f := strings.split(strings.trim_right(line, "\r"), "\t")
			if len(f) != 2 || f[0] == "" { die("imagejudge: malformed data size: %s", line) }
			n, ok := strconv.parse_u64(f[1])
			if !ok || n == 0 { die("imagejudge: invalid data size: %s", line) }
			if old, found := data_sizes[f[0]]; found && old != n { die("imagejudge: conflicting sizes for %s", f[0]) }
			data_sizes[f[0]] = n
		}
	}

	// ---- retail's functions: .pdata (start, length), extents.json, retail-names.tsv
	funcs := make(map[u64]Func)
	retail_pdata := [dynamic]u64{}
	pdata_lo, pdata_hi := 0, 0
	{
		k := -1
		for s, i in retail.sections {
			if s.name == ".pdata" {
				k = i
			}
		}
		if k < 0 {
			die("imagejudge: %s: no .pdata section", retail_path)
		}
		s := retail.sections[k]
		pdata_lo, pdata_hi = int(s.va), int(s.va + s.vsize)
		for o := pdata_lo; o + 8 <= pdata_hi; o += 8 {
			start, word := u64(be32(R, o)), u64(be32(R, o + 4))
			append(&retail_pdata, start << 32 | word)
			rva := start - base
			if rva not_in funcs {
				funcs[rva] = Func{rva = rva, size = ((word >> 8) & 0x3FFFFF) * 4, from = "pdata"}
			}
		}
	}
	{
		text := string(read_file(join_path(root, extents_path)))
		i := 0
		for i < len(text) {
			q := strings.index_byte(text[i:], '"')
			if q < 0 {
				break
			}
			ks := i + q + 1
			ke := strings.index_byte(text[ks:], '"')
			if ke < 0 {
				break
			}
			key := text[ks:ks + ke]
			j := ks + ke + 1
			for j < len(text) && (text[j] == ':' || text[j] == ' ') {
				j += 1
			}
			ns := j
			for j < len(text) && text[j] >= '0' && text[j] <= '9' {
				j += 1
			}
			rva, ok1 := parse_hex(key)
			size, ok2 := strconv.parse_u64(text[ns:j])
			if ok1 && ok2 && rva not_in funcs {
				funcs[rva] = Func{rva = rva, size = size, from = "extents"}
			}
			i = max(j, ks + ke + 1)
		}
	}
	{
		text := string(read_file(join_path(root, names_path)))
		for line, n in strings.split_lines(text) {
			if n == 0 || line == "" {
				continue
			}
			f := strings.split(line, "\t")
			if len(f) < 10 {
				continue
			}
			rva, ok := parse_hex(f[0])
			size, sok := strconv.parse_u64(f[1])
			if !ok {
				continue
			}
			fn, have := funcs[rva]
			if !have {
				if !sok {
					continue
				}
				fn = Func{rva = rva, size = size, from = "names"}
			}
			fn.name = f[6]
			fn.obj = f[9]
			fn.named = true
			funcs[rva] = fn
		}
	}
	starts := make([dynamic]u64, 0, len(funcs))
	for r in funcs {
		append(&starts, r)
	}
	slice.sort(starts[:])

	// ---- data-owners.tsv by symbol; retail_starts: every datum start it names, sorted (a datum's retail extent ends at
	// the next one: its built size comes from the map's spacing, which grows when other units' data lands after it)
	owners := make(map[string][dynamic]Owner_Row)
	retail_starts := make([dynamic]u64)
	{
		text := string(read_file(join_path(root, owners_path)))
		for line, n in strings.split_lines(text) {
			if n == 0 || line == "" {
				continue
			}
			f := strings.split(line, "\t")
			if len(f) < 7 {
				continue
			}
			va, ok1 := parse_hex(f[0])
			votes, ok2 := strconv.parse_int(f[2])
			off, ok3 := strconv.parse_u64(f[5])
			if !(ok1 && ok2 && ok3) {
				continue
			}
			obj := f[6]
			if c := strings.last_index_byte(obj, ':'); c >= 0 {
				obj = strings.trim_space(obj[c + 1:])
			}
			if f[4] not_in owners {
				owners[f[4]] = make([dynamic]Owner_Row)
			}
			rows := &owners[f[4]]
			append(rows, Owner_Row{retail = va, votes = votes, offset = off, object = obj})
		}
		for _, rows in owners {
			has_zero := false
			for r in rows {
				if r.offset == 0 {
					has_zero = true
					break
				}
			}
			for r in rows {
				if has_zero {
					if r.offset == 0 {
						append(&retail_starts, r.retail)
					}
				} else {
					append(&retail_starts, r.retail - r.offset)
				}
			}
		}
		slice.sort(retail_starts[:])
	}

	if data_units_path != "" {
		// the units whose data needs the compiler's sizes: those owning map data, and those whose own code reaches a
		// file static of their object (a data-owners.tsv start row whose name the map has nowhere: the LTCG map lists
		// no statics)
		mapped := make(map[string]bool)
		for s in lm.syms { mapped[s.name] = true }
		Cand :: struct { object: string, retail, end: u64 }
		cands := make([dynamic]Cand)
		for name, rows in owners {
			if mapped[name] { continue }
			for r in rows {
				if r.offset != 0 { continue }
				end := r.retail + 0x10000
				for st in retail_starts { if st > r.retail { end = st; break } }
				append(&cands, Cand{r.object, r.retail, end})
			}
		}
		out := strings.builder_make()
		code_end := u64(min(len(R), len(B)))
		for u, i in units {
			listed := false
			for s in lm.syms {
				if strings.has_prefix(s.name, "__wpl_") && s.va >= base + 0x11df900 { continue }
				if s.object == u.object && !s.func && s.sec != 0 { listed = true; break }
			}
			has := false
			for c in cands { if c.object == u.object { has = true; break } }
			if !listed && has {
				code_rvas := unit_code_rvas(u, &lm, &funcs, base)
				scan: for m in code_rvas {
					fn, known := funcs[m]
					if !known || m + fn.size > code_end { continue }
					for k in 0 ..< int(fn.size / 4) {
						uw := be32(R, int(m) + 4 * k)
						reg, _, _, ok := use_of(uw)
						if !ok { continue }
						for j := k - 1; j >= 0; j -= 1 {
							lw := be32(R, int(m) + 4 * j)
							if effect(lw).may_write & gpr(reg) == 0 { continue }
							if rt, l := is_lis(lw); l && rt == reg {
								ar := address_of(lw, uw)
								for c in cands {
									if c.object == u.object && c.retail <= ar && ar < c.end { listed = true; break scan }
								}
							}
							break
						}
					}
				}
			}
			if listed { fmt.sbprintf(&out, "%s\n", units[i].path) }
		}
		if os.write_entire_file(data_units_path, strings.to_string(out)) != nil { die("imagejudge: cannot write %s", data_units_path) }
		return
	}

	reasons := [dynamic]Reason{}

	// ============================================================== a. PE headers
	hdr_end := max(retail.size_headers, image.size_headers)
	raw_header_differ := 0
	for o in 0 ..< min(hdr_end, len(R), len(B)) {
		if R[o] != B[o] {
			raw_header_differ += 1
		}
	}
	dos_differ := 0
	for o in 0 ..< 0x3c {
		if R[o] != B[o] {
			dos_differ += 1
		}
	}
	// e_lfanew, the DOS stub and the Rich header: compared at equal offsets up to the later e_lfanew
	rich_differ := 0
	for o in 0x3c ..< min(max(retail.e, image.e), len(R), len(B)) {
		if R[o] != B[o] {
			rich_differ += 1
		}
	}
	rich_r, rich_b := rich_entries(&retail), rich_entries(&image)
	rich_ok := rich_differ == 0
	if rich_differ > 0 {
		if i := allowance_of(allowances[:], "rich-header"); i >= 0 {
			rich_ok = true
			allowances[i].used = true
			allowances[i].bytes += rich_differ
			append(&allowances[i].excused, fmt.aprintf("e_lfanew 0x%x->0x%x, Rich header %d->%d entries: %d bytes", retail.e, image.e, rich_r, rich_b, rich_differ))
		}
	}
	// the NT headers and section table, each at its own e_lfanew, field by field
	Field_Diff :: struct {
		name, retail, built: string,
		rnum, bnum:          u64,
		numeric:             bool, // both values present and numeric
		bytes:               int,
		allowed:             int, // the allowance excusing it (-1: none)
	}
	field_diffs := [dynamic]Field_Diff{}
	nt_differ := 0
	{
		nr, nb := retail.block_end - retail.e, image.block_end - image.e
		index := make(map[string]int)
		for k in 0 ..< max(nr, nb) {
			in_r, in_b := k < nr, k < nb
			if in_r && in_b && R[retail.e + k] == B[image.e + k] {
				continue
			}
			nt_differ += 1
			p := in_r ? &retail : &image
			opt_end := 24 + p.optsize
			fd := Field_Diff{retail = "-", built = "-", allowed = -1, bytes = 1}
			if k >= opt_end && (!in_r || !in_b) {
				// a section header one image lacks: one item
				s := (k - opt_end) / 40
				fd.name = fmt.aprintf("Section[%d %s]", s, section_label(&retail, &image, s))
				fd.retail = in_r ? "present" : "-"
				fd.built = in_b ? "present" : "-"
			} else {
				fname, start, size := nt_field(p, k)
				fd.name = fname
				if strings.has_prefix(fname, "Section[") {
					s := (k - opt_end) / 40
					fd.name = fmt.aprintf("Section[%d %s]%s", s, section_label(&retail, &image, s), fname[strings.index_byte(fname, ']') + 1:])
				}
				is_name := strings.has_suffix(fname, ".Name")
				fd.retail = field_value(&retail, start, size, is_name)
				fd.built = field_value(&image, start, size, is_name)
				if !is_name {
					rn, okr := field_number(&retail, start, size)
					bn, okb := field_number(&image, start, size)
					fd.rnum, fd.bnum, fd.numeric = rn, bn, okr && okb
				}
			}
			if i, seen := index[fd.name]; seen {
				field_diffs[i].bytes += 1
				continue
			}
			index[fd.name] = len(field_diffs)
			append(&field_diffs, fd)
		}
	}
	// each differing field excused only by a pe-field row naming it (with a mask: only those bits differ)
	fields_ok := true
	for &fd in field_diffs {
		for &a, ai in allowances {
			if a.kind != "pe-field" || a.field != fd.name {
				continue
			}
			if a.mask != ~u64(0) && !(fd.numeric && (fd.rnum ~ fd.bnum) & ~a.mask == 0) {
				continue
			}
			fd.allowed = ai
			a.used = true
			a.bytes += fd.bytes
			append(&a.excused, fmt.aprintf("%s %s->%s", fd.name, fd.retail, fd.built))
			break
		}
		if fd.allowed < 0 {
			fields_ok = false
		}
	}
	pad_nonzero := 0
	for p in ([]^Pe{&retail, &image}) {
		for o in p.block_end ..< min(p.size_headers, len(p.data)) {
			if p.data[o] != 0 {
				pad_nonzero += 1
			}
		}
	}
	headers_ok := dos_differ == 0 && rich_ok && fields_ok && pad_nonzero == 0
	if !headers_ok {
		b := strings.builder_make()
		parts := 0
		if !fields_ok {
			n := 0
			for fd in field_diffs {
				if fd.allowed < 0 {
					n += 1
				}
			}
			fmt.sbprintf(&b, "NT headers / section table: %d fields differ that no allowance names:", n)
			for fd in field_diffs {
				if fd.allowed < 0 {
					fmt.sbprintf(&b, " %s %s->%s;", fd.name, fd.retail, fd.built)
				}
			}
			parts += 1
		}
		if !rich_ok {
			fmt.sbprintf(&b, "%se_lfanew/DOS stub/Rich header differ in %d bytes (no rich-header allowance)", parts > 0 ? " " : "", rich_differ)
			parts += 1
		}
		if dos_differ > 0 {
			fmt.sbprintf(&b, "%sDOS header differs in %d bytes", parts > 0 ? "; " : "", dos_differ)
			parts += 1
		}
		if pad_nonzero > 0 {
			fmt.sbprintf(&b, "%s%d non-zero bytes between a section table and SizeOfHeaders", parts > 0 ? "; " : "", pad_nonzero)
		}
		append(&reasons, Reason{"headers", strings.to_string(b)})
	}

	// ============================================================== b. .pdata as a multiset
	built_pdata := [dynamic]u64{}
	bp_lo, bp_hi := pdata_lo, pdata_hi
	for s in image.sections {
		if s.name == ".pdata" {
			bp_lo, bp_hi = int(s.va), int(s.va + s.vsize)
		}
	}
	for o := bp_lo; o + 8 <= bp_hi && o + 8 <= len(B); o += 8 {
		append(&built_pdata, u64(be32(B, o)) << 32 | u64(be32(B, o + 4)))
	}
	missing, extra := [dynamic]u64{}, [dynamic]u64{}
	{
		a := slice.clone(retail_pdata[:])
		b := slice.clone(built_pdata[:])
		slice.sort(a)
		slice.sort(b)
		i, j := 0, 0
		for i < len(a) || j < len(b) {
			if j >= len(b) || (i < len(a) && a[i] < b[j]) {
				append(&missing, a[i])
				i += 1
			} else if i >= len(a) || b[j] < a[i] {
				append(&extra, b[j])
				j += 1
			} else {
				i += 1
				j += 1
			}
		}
	}
	pdata_union_lo, pdata_union_hi := min(pdata_lo, bp_lo), max(pdata_hi, bp_hi)
	entry_text :: proc(e: u64, lm: ^Link_Map, funcs: ^map[u64]Func, base: u64) -> string {
		start := e >> 32
		len_ := ((e & 0xFFFF_FFFF) >> 8 & 0x3FFFFF) * 4
		who := nearest(lm, start)
		if fn, ok := funcs[start - base]; ok && fn.named && start >= base {
			who = fmt.aprintf("%s (retail: %s)", who, fn.name)
		}
		return fmt.aprintf("0x%x len %d: %s", start, len_, who)
	}
	// a foreign entry is excused only by a pdata-entry row naming the map symbol (and object) at its function
	extra_ok := make([]bool, len(extra))
	entry_allow := make(map[int]int) // built .pdata offset of an excused entry -> its allowance
	{
		taken := make(map[int]bool)
		for e, ei in extra {
			start := e >> 32
			for k := sym_lower(&lm, start); k < len(lm.syms) && lm.syms[k].va == start && !extra_ok[ei]; k += 1 {
				ai := allowance_of(allowances[:], "pdata-entry", fmt.aprintf("foreign %s [%s]", lm.syms[k].name, lm.syms[k].object))
				if ai < 0 {
					continue
				}
				extra_ok[ei] = true
				allowances[ai].used = true
				append(&allowances[ai].excused, entry_text(e, &lm, &funcs, base))
				for v, idx in built_pdata {
					off := bp_lo + 8 * idx
					if v == e && !taken[off] {
						taken[off] = true
						entry_allow[off] = ai
						break
					}
				}
			}
		}
	}
	unexcused_extra := 0
	for ok in extra_ok {
		if !ok {
			unexcused_extra += 1
		}
	}

	// ============================================================== c. own data: the units' data symbols, located
	datums := [dynamic]Datum{}
	for s, k in lm.syms {
		if strings.has_prefix(s.name, "__wpl_") && s.va >= base + 0x11df900 {
			continue
		}
		u, is_unit := unit_of_object[s.object]
		if !is_unit || s.func || s.sec == 0 {
			continue
		}
		// its size: up to the next symbol or the end of its section group
		end: u64 = 0
		for j := k + 1; j < len(lm.syms); j += 1 {
			if lm.syms[j].va > s.va && lm.syms[j].sec == s.sec {
				end = lm.syms[j].va
				break
			}
		}
		for g in lm.groups {
			if g.va <= s.va && s.va < g.va + g.size {
				if end == 0 || g.va + g.size < end {
					end = g.va + g.size
				}
				break
			}
		}
		d := Datum{name = s.name, unit = u, built = s.va, size_source = "map/data-owners"}
		if end > s.va {
			d.size = end - s.va
		}
		if n, found := data_sizes[s.name]; found {
			d.size = min(d.size, n)
			d.size_source = "compiler"
		} else if n := literal_size(s.name); n > 0 {
			// a string literal's length is part of its name (the LTCG build appends a suffix the plain compile's name
			// lacks, so the compiler's table does not have it)
			d.size = min(d.size, n)
			d.size_source = "literal name"
		}
		// its retail address: data-owners.tsv rows naming it within its size (the unit's object's rows first)
		rows, named := owners[s.name]
		if !named || d.size == 0 {
			d.how = !named ? "no row of data-owners.tsv names it" : "no size (no symbol or section group bounds it in the map)"
		} else {
			// rows at its start (offset 0) decide; rows inside it only when there is none;
			// the unit's object's rows first
			at_start := false
			for r in rows {
				if r.offset == 0 {
					at_start = true
				}
			}
			mine := false
			for r in rows {
				if (at_start ? r.offset == 0 : r.offset < d.size) && r.object == units[u].object {
					mine = true
				}
			}
			votes := make(map[u64]int)
			for r in rows {
				if (at_start ? r.offset == 0 : r.offset < d.size) && (!mine || r.object == units[u].object) {
					votes[r.retail - r.offset] += r.votes
				}
			}
			bases := make([dynamic]u64)
			for b in votes {
				append(&bases, b)
			}
			slice.sort(bases[:])
			if len(bases) > 1 {
				code_bases := make(map[u64]bool)
				code_end := u64(min(len(R), len(B)))
				for ms in units[u].members {
					fn, known := funcs[ms]
					if !known || ms + fn.size > code_end {
						continue
					}
					for k in 0 ..< int(fn.size / 4) {
						uw := be32(R, int(ms) + 4 * k)
						reg, _, _, ok := use_of(uw)
						if !ok {
							continue
						}
						for i := k - 1; i >= 0; i -= 1 {
							lw := be32(R, int(ms) + 4 * i)
							if effect(lw).may_write & gpr(reg) == 0 {
								continue
							}
							if rt, l := is_lis(lw); l && rt == reg {
								lb, ub := be32(B, int(ms) + 4 * i), be32(B, int(ms) + 4 * k)
								_, isl := is_lis(lb)
								_, _, _, isu := use_of(ub)
								if isl && isu && (lw == lb || same_but_immediate(lw, lb)) && (uw == ub || same_but_immediate(uw, ub)) {
									ar, ab := address_of(lw, uw), address_of(lb, ub)
									if d.built <= ab && ab < d.built + d.size {
										for b in bases {
											if b <= ar && ar < b + d.size && ar - b == ab - d.built {
												code_bases[b] = true
											}
										}
									}
								}
							}
							break
						}
					}
				}
				if len(code_bases) == 1 {
					clear(&bases)
					for b in code_bases {
						append(&bases, b)
					}
				}
			}
			if len(bases) == 1 {
				d.retail = bases[0]
				d.located = true
				d.how = fmt.aprintf("data-owners.tsv, %s row (%d votes)", at_start ? "start" : "inner", votes[bases[0]])
				// no further than the next retail datum: the built spacing includes padding before whatever the link
				// put after it (another unit's data), which retail does not have there
				for st in retail_starts {
					if st > d.retail {
						if st - d.retail < d.size {
							d.size = st - d.retail
						}
						break
					}
				}
			} else if len(bases) == 0 {
				d.how = "data-owners.tsv names it only past its size"
			} else {
				b := strings.builder_make()
				strings.write_string(&b, "data-owners.tsv gives several addresses:")
				for x in bases {
					fmt.sbprintf(&b, " 0x%x (%d votes)", x, votes[x])
				}
				d.how = strings.to_string(b)
			}
		}
		append(&datums, d)
	}
	// file statics: the LTCG map lists no static symbols, so a unit's internal data is located through the unit's own
	// named data pointing at it. A word of a located owned datum that differs from retail's and points at no named
	// owned datum's built copy, where retail's word points into a data-owners row (offset 0) of the unit's object
	// that the object has no map symbol for (other units' externs to it are absolutes) but its native compile
	// defines (data-sizes: the COFF keeps static names), locates that static at the built word minus the same
	// offset. Every such word must agree on one built address; its contents and the operands reaching it are then
	// checked as any owned datum's.
	{
		in_map := make(map[string]bool) // object NUL name: the object's own map symbols
		for s in lm.syms {
			in_map[strings.concatenate({s.object, "\x00", s.name})] = true
		}
		Static_Row :: struct {
			name:   string,
			object: string,
			retail: u64,
			size:   u64,
		}
		candidates := make([dynamic]Static_Row)
		for name, rows in owners {
			n, sized := data_sizes[name]
			if !sized && strings.has_prefix(name, "?") {
				if at := strings.index(name, "@@"); at > 1 {
					n, sized = data_sizes[name[1:at]]
				}
			}
			if !sized {
				if nl := literal_size(name); nl > 0 {
					n, sized = nl, true
				}
			}
			if !sized {
				continue
			}
			for r in rows {
				if r.offset == 0 && !in_map[strings.concatenate({r.object, "\x00", name})] {
					append(&candidates, Static_Row{name, r.object, r.retail, n})
				}
			}
		}
		Static_Guess :: struct {
			unit:     int,
			built:    u64,
			retail:   u64,
			size:     u64,
			via:      string,
			conflict: string,
		}
		guesses := make(map[string]Static_Guess)
		order := make([dynamic]string)
		named := len(datums)
		for i in 0 ..< named {
			d := datums[i]
			if !d.located {
				continue
			}
			for w: u64 = 0; w + 4 <= d.size; w += 4 {
				bw, rw: u64 = 0, 0
				readable := true
				for k: u64 = 0; k < 4; k += 1 {
					bb, okb := linked_byte(&wpl, d.built + w + k - wpl.base)
					ro := d.retail + w + k - base
					if !okb || ro >= u64(len(R)) {
						readable = false
						break
					}
					bw = bw << 8 | u64(bb)
					rw = rw << 8 | u64(R[ro])
				}
				if !readable {
					continue
				}
				at_named := false
				for t in 0 ..< named {
					if datums[t].located && datums[t].built <= bw && bw < datums[t].built + datums[t].size {
						at_named = true
					}
				}
				if at_named {
					continue
				}
				for c in candidates {
					if c.object != units[d.unit].object || rw < c.retail || rw >= c.retail + c.size {
						continue
					}
					at := bw - (rw - c.retail)
					via := fmt.aprintf("%s+0x%x", d.name, w)
					if g, seen := guesses[c.name]; !seen {
						guesses[c.name] = Static_Guess{unit = d.unit, built = at, retail = c.retail, size = c.size, via = via}
						append(&order, c.name)
					} else if g.built != at && g.conflict == "" {
						g.conflict = fmt.aprintf("%s gives 0x%x, %s gives 0x%x", g.via, g.built, via, at)
						guesses[c.name] = g
					}
				}
			}
		}
		// a file static only code reaches (no named datum points at it): located the same way through the unit's own
		// operand pairs (a lis and a D-form use off its register, paired as c. pairs them) whose retail address falls
		// in a candidate of the unit's object and in no named owned datum; every pair must agree on one built address
		// (10-18: animation_compute_orientations' .rdata table and vectors, static so c2 pools them under one base)
		code_end := u64(min(len(R), len(B)))
		for u, ui in units {
			code_rvas := unit_code_rvas(u, &lm, &funcs, base)
			for s in code_rvas {
				fn, known := funcs[s]
				if !known || s + fn.size > code_end {
					continue
				}
				for k in 0 ..< int(fn.size / 4) {
					uw := be32(R, int(s) + 4 * k)
					reg, disp_r, is_or_r, ok := use_of(uw)
					if !ok {
						continue
					}
					for i := k - 1; i >= 0; i -= 1 {
						lw := be32(R, int(s) + 4 * i)
						if effect(lw).may_write & gpr(reg) == 0 {
							continue
						}
						ar, ab: u64
						found_pair := false
						if rt, l := is_lis(lw); l && rt == reg {
							lb, ub := be32(B, int(s) + 4 * i), be32(B, int(s) + 4 * k)
							_, isl := is_lis(lb)
							_, _, _, isu := use_of(ub)
							if isl && isu && (lw == lb || same_but_immediate(lw, lb)) && (uw == ub || same_but_immediate(uw, ub)) {
								ar, ab = address_of(lw, uw), address_of(lb, ub)
								found_pair = true
							}
						} else if !is_or_r && lw >> 26 == 14 && (lw >> 21) & 31 == reg && (lw >> 16) & 31 != 0 {
							reg0 := (lw >> 16) & 31
							for j := i - 1; j >= 0; j -= 1 {
								lw0 := be32(R, int(s) + 4 * j)
								if effect(lw0).may_write & gpr(reg0) == 0 {
									continue
								}
								if rt0, l0 := is_lis(lw0); l0 && rt0 == reg0 {
									lb0, lb, ub := be32(B, int(s) + 4 * j), be32(B, int(s) + 4 * i), be32(B, int(s) + 4 * k)
									_, isl0 := is_lis(lb0)
									_, disp_b, is_or_b, isu := use_of(ub)
									if isl0 && lb >> 26 == 14 && isu && !is_or_b &&
										(lw0 == lb0 || same_but_immediate(lw0, lb0)) &&
										(lw == lb || same_but_immediate(lw, lb)) &&
										(uw == ub || same_but_immediate(uw, ub)) {
										ar = u64(i64(address_of(lw0, lw)) + disp_r) & 0xFFFF_FFFF
										ab = u64(i64(address_of(lb0, lb)) + disp_b) & 0xFFFF_FFFF
										found_pair = true
									}
								}
								break
							}
						}
						if found_pair {
							at_named := false
							for t in 0 ..< named {
								if datums[t].located && datums[t].retail <= ar && ar < datums[t].retail + datums[t].size {
									at_named = true
								}
							}
							if at_named {
								break
							}
							best := -1
							for c, ci in candidates {
								if (c.object == u.object || (c.object == "CIL module" && ar != ab)) && c.retail <= ar && ar < c.retail + c.size && (best < 0 || c.retail > candidates[best].retail) {
									best = ci
								}
							}
							if best < 0 {
								break
							}
							c := candidates[best]
							at := ab - (ar - c.retail)
							via := fmt.aprintf("code 0x%x", base + s + u64(4 * k))
							if g, seen := guesses[c.name]; !seen {
								guesses[c.name] = Static_Guess{unit = ui, built = at, retail = c.retail, size = c.size, via = via}
								append(&order, c.name)
							} else if g.built != at && g.conflict == "" {
								g.conflict = fmt.aprintf("%s gives 0x%x, %s gives 0x%x", g.via, g.built, via, at)
								guesses[c.name] = g
							}
						}
						break
					}
				}
			}
		}
		for name in order {
			g := guesses[name]
			d := Datum{name = name, unit = g.unit, built = g.built, size = g.size, size_source = "compiler (file static)", retail = g.retail}
			if g.conflict != "" {
				d.how = fmt.aprintf("file static located inconsistently: %s", g.conflict)
				append(&reasons, Reason{"own-data", fmt.aprintf("file static %s (%s): %s", name, units[g.unit].path, d.how)})
			} else {
				d.located = true
				d.how = fmt.aprintf("file static, through %s (data-owners.tsv start row)", g.via)
				for st in retail_starts {
					if st > d.retail {
						own_merged := false
						for _, o_rows in owners {
							for r in o_rows {
								if r.offset == 0 && r.retail == st && r.object == units[g.unit].object {
									own_merged = true
								}
							}
						}
						for other in order {
							if guesses[other].retail == st {
								own_merged = false
							}
						}
						if own_merged {
							continue
						}
						if st - d.retail < d.size {
							d.size = st - d.retail
						}
						break
					}
				}
			}
			append(&datums, d)
		}
	}
	// two owned datums on one retail range: no consistent mapping, unless they are one built copy of exactly that
	// range in retail's read-only data, at its retail address: an identical-data fold (retail's link folded identical
	// read-only data into one datum, two names at one address: 0x82000f00, havok_proxies' setNeg4 negateMask and
	// hkVector4Util::mulSigns4's signmask). Each name's contents are still compared with retail's below.
	data_folds := [dynamic]string{}
	for i in 0 ..< len(datums) {
		for j in i + 1 ..< len(datums) {
			a, b := datums[i], datums[j]
			if a.located && b.located && a.retail < b.retail + b.size && b.retail < a.retail + a.size {
				if a.retail == b.retail && a.size == b.size && a.built == b.built && a.built == a.retail && read_only_at(&retail, a.retail) {
					append(&data_folds, fmt.aprintf("%s (%s) and %s (%s): one datum at 0x%x, %d bytes", a.name, units[a.unit].path, b.name, units[b.unit].path, a.retail, a.size))
					continue
				}
				append(&reasons, Reason{"own-data", fmt.aprintf("owned datums %s (%s) and %s (%s) claim overlapping retail ranges at 0x%x and 0x%x", a.name, units[a.unit].path, b.name, units[b.unit].path, a.retail, b.retail)})
			}
		}
	}
	// the datum whose retail range holds va (-1: none)
	datum_at_retail :: proc(datums: []Datum, va: u64) -> int {
		for d, i in datums {
			if d.located && d.retail <= va && va < d.retail + d.size {
				return i
			}
		}
		return -1
	}
	datum_at_built :: proc(datums: []Datum, va: u64) -> int {
		for d, i in datums {
			if d.located && d.built <= va && va < d.built + d.size {
				return i
			}
		}
		return -1
	}
	// contents: the built copy (wpl.pe) against retail's bytes at the retail address; a word that differs counts as
	// equal when it points into an owned datum's copy and retail's word is the same offset of that datum
	for &d in datums {
		if !d.located {
			continue
		}
		d.compared = true
		for w: u64 = 0; w < d.size; w += 4 {
			n := min(4, d.size - w)
			same := true
			bw, rw: u64 = 0, 0
			for k: u64 = 0; k < n; k += 1 {
				bb, okb := linked_byte(&wpl, d.built + w + k - wpl.base)
				ro := d.retail + w + k - base
				if !okb || ro >= u64(len(R)) {
					same = false
					bw = 0xFFFF_FFFF_FFFF
					break
				}
				rb := R[ro]
				bw = bw << 8 | u64(bb)
				rw = rw << 8 | u64(rb)
				if bb != rb {
					same = false
				}
			}
			if same {
				continue
			}
			if n == 4 {
				if t := datum_at_built(datums[:], bw); t >= 0 && rw == datums[t].retail + (bw - datums[t].built) {
					continue
				}
			}
			d.differ += 1
		}
	}

	// ============================================================== the differing bytes, classified
	n_cmp := min(len(R), len(B))
	class := make([]u8, max(len(R), len(B)))
	diff_count := 0
	code_words := make(map[u64][dynamic]u64) // function start -> differing word rvas
	orphan_words := [dynamic]u64{} // differing code words in no known function
	is_code :: proc(p: ^Pe, rva: u64) -> bool {
		i := section_at(p, rva)
		return i >= 0 && p.sections[i].flags & 0x2000_0020 != 0
	}
	containing :: proc(starts: []u64, funcs: ^map[u64]Func, rva: u64) -> (u64, bool) {
		lo, hi := 0, len(starts)
		for lo < hi {
			mid := (lo + hi) / 2
			if starts[mid] <= rva {
				lo = mid + 1
			} else {
				hi = mid
			}
		}
		if lo == 0 {
			return 0, false
		}
		s := starts[lo - 1]
		if rva < s + funcs[s].size {
			return s, true
		}
		return 0, false
	}
	last_word: u64 = 0xFFFF_FFFF_FFFF_FFFF
	for o in 0 ..< max(len(R), len(B)) {
		if o < n_cmp && R[o] == B[o] {
			continue
		}
		diff_count += 1
		if o < hdr_end {
			continue // a. (headers)
		}
		if o >= pdata_union_lo && o < pdata_union_hi {
			class[o] = CLASS_PDATA
			continue
		}
		class[o] = CLASS_BAD
		if o < n_cmp && is_code(&retail, u64(o)) {
			w := u64(o) & ~u64(3)
			if w == last_word {
				continue
			}
			last_word = w
			if s, ok := containing(starts[:], &funcs, w); ok {
				if s not_in code_words {
					code_words[s] = make([dynamic]u64)
				}
				list := &code_words[s]
				append(list, w)
			} else {
				append(&orphan_words, w)
			}
		}
	}

	// ============================================================== c. own-data operands, per function
	pair_notes := [dynamic]Pair_Note{}
	explained_words := 0
	own_allowed := allowance_of(allowances[:], "own-data") >= 0 // (no row: no operand is explained)
	if own_allowed {
		fstarts := make([dynamic]u64)
		for s in code_words {
			append(&fstarts, s)
		}
		slice.sort(fstarts[:])
		for s in fstarts {
			fn := funcs[s]
			n := int(fn.size / 4)
			rw := make([]u32, n)
			bw := make([]u32, n)
			for k in 0 ..< n {
				rw[k] = be32(R, int(s) + 4 * k)
				bw[k] = be32(B, int(s) + 4 * k)
			}
			// pairs: each D-form use, its base register defined by a lis scanning back within the function
			Pair :: struct {
				lis, use: int,
				ar, ab:   u64,
				datum:    int,
				ok:       bool,
				why:      string,
			}
			pairs := make([dynamic]Pair)
			for k in 0 ..< n {
				reg, disp_r, is_or_r, ok := use_of(rw[k])
				if !ok {
					continue
				}
				for i := k - 1; i >= 0; i -= 1 {
					e := effect(rw[i])
					if e.may_write & gpr(reg) == 0 {
						continue
					}
					if rt, l := is_lis(rw[i]); l && rt == reg {
						if rw[i] == bw[i] && rw[k] == bw[k] {
							break // nothing differs: nothing to explain
						}
						p := Pair{lis = i, use = k, datum = -1}
						_, lb := is_lis(bw[i])
						_, _, _, ub := use_of(bw[k])
						if !(same_but_immediate(rw[i], bw[i]) || rw[i] == bw[i]) || !(same_but_immediate(rw[k], bw[k]) || rw[k] == bw[k]) || !lb || !ub {
							p.why = "not the same instructions but for their immediates"
						} else {
							p.ar = address_of(rw[i], rw[k])
							p.ab = address_of(bw[i], bw[k])
							if p.ar == p.ab {
								p.why = "the same address formed differently"
							} else if d := datum_at_retail(datums[:], p.ar); d < 0 {
								p.why = "retail's address is in no owned datum"
							} else if p.ab != datums[d].built + (p.ar - datums[d].retail) {
								p.datum = d
								p.why = fmt.aprintf("not %s's built copy at the same offset (0x%x)", datums[d].name, datums[d].built + (p.ar - datums[d].retail))
							} else {
								p.datum = d
								p.ok = true
							}
						}
						append(&pairs, p)
					} else if !is_or_r && rw[i] >> 26 == 14 && (rw[i] >> 21) & 31 == reg && (rw[i] >> 16) & 31 != 0 {
						reg0 := (rw[i] >> 16) & 31
						for j := i - 1; j >= 0; j -= 1 {
							if effect(rw[j]).may_write & gpr(reg0) == 0 {
								continue
							}
							if rt0, l0 := is_lis(rw[j]); l0 && rt0 == reg0 {
								if rw[j] == bw[j] && rw[i] == bw[i] && rw[k] == bw[k] {
									break
								}
								p := Pair{lis = i, use = k, datum = -1}
								_, lb0 := is_lis(bw[j])
								_, disp_b, is_or_b, ub := use_of(bw[k])
								if !(same_but_immediate(rw[j], bw[j]) || rw[j] == bw[j]) ||
									!(same_but_immediate(rw[i], bw[i]) || rw[i] == bw[i]) ||
									!(same_but_immediate(rw[k], bw[k]) || rw[k] == bw[k]) ||
									!lb0 || bw[i] >> 26 != 14 || !ub || is_or_b {
									p.why = "not the same instructions but for their immediates"
								} else {
									p.ar = u64(i64(address_of(rw[j], rw[i])) + disp_r) & 0xFFFF_FFFF
									p.ab = u64(i64(address_of(bw[j], bw[i])) + disp_b) & 0xFFFF_FFFF
									if p.ar == p.ab {
										p.why = "the same address formed differently"
									} else if d := datum_at_retail(datums[:], p.ar); d < 0 {
										p.why = "retail's address is in no owned datum"
									} else if p.ab != datums[d].built + (p.ar - datums[d].retail) {
										p.datum = d
										p.why = fmt.aprintf("not %s's built copy at the same offset (0x%x)", datums[d].name, datums[d].built + (p.ar - datums[d].retail))
									} else {
										p.datum = d
										p.ok = true
									}
								}
								append(&pairs, p)
							}
							break
						}
					}
					break
				}
			}
			explained := make([]bool, n)
			for p in pairs {
				if p.ok && rw[p.use] != bw[p.use] {
					explained[p.use] = true
				}
			}
			// a differing lis: explained when every use it pairs with is, and nothing else reads its register
			for i in 0 ..< n {
				rt, l := is_lis(rw[i])
				if !l || rw[i] == bw[i] || !same_but_immediate(rw[i], bw[i]) {
					continue
				}
				used, all_ok := 0, true
				for p in pairs {
					if p.lis == i {
						used += 1
						if !p.ok {
							all_ok = false
						}
					}
				}
				if used == 0 || !all_ok {
					continue
				}
				clean := true
				for k in i + 1 ..< n {
					e := effect(rw[k])
					if e.may_read & gpr(rt) != 0 {
						paired := false
						for p in pairs {
							if p.lis == i && p.use == k {
								paired = true
							}
						}
						if !paired {
							clean = false
							break
						}
					}
					if e.must_write & gpr(rt) != 0 {
						break
					}
				}
				if clean {
					explained[i] = true
				}
			}
			for p in pairs {
				if p.ok && explained[p.lis] || p.ok && rw[p.lis] == bw[p.lis] {
					if p.datum >= 0 {
						datums[p.datum].refs += 1
					}
				}
				append(&pair_notes, Pair_Note{va = base + s + u64(4 * p.use), lis_va = base + s + u64(4 * p.lis), ar = p.ar, ab = p.ab, datum = p.datum, ok = p.ok && (explained[p.lis] || rw[p.lis] == bw[p.lis]), why = p.why})
			}
			for w in code_words[s] {
				k := int((w - s) / 4)
				if k < n && explained[k] {
					explained_words += 1
					for o in w ..< w + 4 {
						if class[o] == CLASS_BAD {
							class[o] = CLASS_OWN
						}
					}
				}
			}
		}
	}
	// SEH (__C_specific_handler, retail 0x8270d644): verify every placed SEH member's C_SCOPE_TABLE word-for-word
	// against retail's C_SCOPE_TABLE (Count + 16-byte [Begin, End, Handler, Target] records), whether spliced in-place
	// (sr == sb) or placed in .xdata/.XBLD under own-data.
	seh_funclet_unit := make(map[u64]int)
	for u, ui in units {
		for rva in u.members {
			if rva < 8 || rva > u64(n_cmp) {
				continue
			}
			if be32(R, int(rva) - 8) != 0x8270d644 || be32(B, int(rva) - 8) != 0x8270d644 {
				continue
			}
			sr := u64(be32(R, int(rva) - 4))
			sb := u64(be32(B, int(rva) - 4))
			ok_loc := sr >= base && sr - base + 4 <= u64(len(R))
			cnt: u64 = 0
			if ok_loc {
				cnt = u64(be32(R, int(sr - base)))
				if cnt == 0 || cnt > 64 || sr - base + 4 + 16 * cnt > u64(len(R)) {
					ok_loc = false
				}
			}
			if ok_loc {
				for idx: u64 = 0; idx < cnt; idx += 1 {
					handler_va := u64(be32(R, int(sr - base + 4 + 16 * idx + 8)))
					if handler_va > base {
						seh_funclet_unit[handler_va - base] = ui
					}
				}
			}
			tbl_size := ok_loc ? 4 + 16 * cnt : 4
			differ_words := 0
			if ok_loc && sb < wpl.base {
				ok_loc = false
			}
			if ok_loc {
				for off: u64 = 0; off < tbl_size; off += 4 {
					word_same := true
					for k: u64 = 0; k < 4; k += 1 {
						bb, okb := linked_byte(&wpl, sb + off + k - wpl.base)
						rb := R[sr - base + off + k]
						if !okb || bb != rb {
							word_same = false
						}
					}
					if !word_same {
						differ_words += 1
					}
				}
			}
			append(&datums, Datum{
				name        = fmt.aprintf("$seh_scope_0x%x", rva),
				unit        = ui,
				built       = sb,
				size        = tbl_size,
				size_source = "SEH C_SCOPE_TABLE",
				located     = ok_loc,
				retail      = sr,
				how         = fmt.aprintf("SEH prefix at 0x%x", base + rva - 4),
				compared    = ok_loc,
				refs        = sr == sb ? 0 : 1,
				differ      = differ_words,
			})
			if own_allowed && ok_loc && differ_words == 0 {
				any_bad := false
				for o in rva - 4 ..< rva {
					if class[o] == CLASS_BAD {
						class[o] = CLASS_OWN
						any_bad = true
					}
				}
				if any_bad {
					explained_words += 1
				}
			}
		}
	}
	own_bytes := 0
	bad_bytes := 0
	pdata_bytes := 0
	for c in class {
		switch c {
		case CLASS_OWN:
			own_bytes += 1
		case CLASS_BAD:
			bad_bytes += 1
		case CLASS_PDATA:
			pdata_bytes += 1
		}
	}
	// .pdata's differing bytes: an excused foreign entry's count for its row, the rest is order
	order_bytes := 0
	for o in pdata_union_lo ..< min(pdata_union_hi, len(class)) {
		if class[o] != CLASS_PDATA {
			continue
		}
		if o >= bp_lo {
			if ai, ok := entry_allow[bp_lo + (o - bp_lo) / 8 * 8]; ok {
				allowances[ai].bytes += 1
				continue
			}
		}
		order_bytes += 1
	}
	order_ok := order_bytes == 0
	if order_bytes > 0 {
		if ai := allowance_of(allowances[:], "pdata-order"); ai >= 0 {
			order_ok = true
			allowances[ai].used = true
			allowances[ai].bytes += order_bytes
			append(&allowances[ai].excused, fmt.aprintf("%d built entries; %d bytes differ by order", len(built_pdata), order_bytes))
		}
	}
	pdata_ok := len(missing) == 0 && unexcused_extra == 0 && order_ok
	if !pdata_ok {
		b := strings.builder_make()
		fmt.sbprintf(&b, ".pdata: %d retail entries, %d built: %d missing, %d foreign no allowance names", len(retail_pdata), len(built_pdata), len(missing), unexcused_extra)
		for e, i in missing {
			if i >= list_max {
				break
			}
			fmt.sbprintf(&b, "; missing %s", entry_text(e, &lm, &funcs, base))
		}
		shown := 0
		for e, i in extra {
			if extra_ok[i] || shown >= list_max {
				continue
			}
			shown += 1
			fmt.sbprintf(&b, "; foreign %s", entry_text(e, &lm, &funcs, base))
		}
		if !order_ok {
			fmt.sbprintf(&b, "; %d bytes differ by order (no pdata-order allowance)", order_bytes)
		}
		append(&reasons, Reason{"pdata", strings.to_string(b)})
	}
	if own_bytes > 0 {
		ai := allowance_of(allowances[:], "own-data")
		allowances[ai].used = true
		allowances[ai].bytes += own_bytes
		for d in datums {
			if d.refs > 0 {
				append(&allowances[ai].excused, fmt.aprintf("%s (%s): retail 0x%x -> built 0x%x, %d operand pairs", d.name, units[d.unit].path, d.retail, d.built, d.refs))
			}
		}
	}
	for d in datums {
		if !d.located {
			append(&reasons, Reason{"own-data", fmt.aprintf("owned datum %s (%s, built 0x%x, %d bytes) has no retail address: %s", d.name, units[d.unit].path, d.built, d.size, d.how)})
		} else if d.differ > 0 {
			append(&reasons, Reason{"own-data", fmt.aprintf("owned datum %s (%s): %d of its words differ from retail's at 0x%x (built copy 0x%x, %d bytes)", d.name, units[d.unit].path, d.differ, d.retail, d.built, d.size)})
		} else if !own_allowed {
			if d.built != d.retail {
				append(&reasons, Reason{"own-data", fmt.aprintf("owned datum %s (%s) is at built 0x%x instead of retail 0x%x (no own-data allowance)", d.name, units[d.unit].path, d.built, d.retail)})
			} else if literal_size(d.name) == 0 && !strings.has_prefix(d.name, "??_7") && !strings.has_prefix(d.name, "$seh_scope_") {
				has_stub, has_real := false, false
				for k := sym_lower(&lm, d.built); k < len(lm.syms) && lm.syms[k].va == d.built; k += 1 {
					if lm.syms[k].sec == 0 {
						continue
					}
					if is_stub_object(lm.syms[k].object) {
						has_stub = true
					} else {
						has_real = true
					}
				}
				if has_stub && !has_real {
					append(&reasons, Reason{"own-data", fmt.aprintf("owned datum %s (%s) at 0x%x comes from retail stub instead of compiled unit", d.name, units[d.unit].path, d.built)})
				}
			}
		}
	}

	// ============================================================== d. provenance and membership
	members := [dynamic]Member{}
	member_at := make(map[u64]int) // rva -> member
	for u, ui in units {
		for rva in u.members {
			fn, known := funcs[rva]
			m := Member{rva = rva, unit = ui, extent = fn.size, from = fn.from, name = fn.name}
			if prev, dup := member_at[rva]; dup {
				append(&m.problems, fmt.aprintf("also listed by %s", units[members[prev].unit].path))
			}
			if !known {
				append(&m.problems, "not a retail function start (.pdata, extents.json, retail-names.tsv)")
			}
			va := base + rva
			stub := ""
			for k := sym_lower(&lm, va); k < len(lm.syms) && lm.syms[k].va == va; k += 1 {
				s := lm.syms[k]
				if s.func && s.object == u.object {
					m.compiled = true
					if m.name == "" {
						m.name = s.name
					}
				}
				if is_stub_object(s.object) {
					stub = fmt.aprintf("%s [%s]", s.name, s.object)
				}
			}
			if !m.compiled {
				b := strings.builder_make()
				strings.write_string(&b, "not compiled from its unit: the map has")
				any := false
				for k := sym_lower(&lm, va); k < len(lm.syms) && lm.syms[k].va == va; k += 1 {
					fmt.sbprintf(&b, " %s [%s]", lm.syms[k].name, lm.syms[k].object)
					any = true
				}
				if !any {
					strings.write_string(&b, " no symbol")
				}
				fmt.sbprintf(&b, " at 0x%x", va)
				append(&m.problems, strings.to_string(b))
			} else if stub != "" {
				append(&m.problems, fmt.aprintf("a stub also defines its address: %s", stub))
			}
			// every byte of its extent from the unit's object: no other object's symbol inside it
			if known && m.compiled {
				for k := sym_lower(&lm, va + 1); k < len(lm.syms) && lm.syms[k].va < va + fn.size; k += 1 {
					s := lm.syms[k]
					if s.object != u.object && s.sec != 0 {
						append(&m.problems, fmt.aprintf("its extent holds %s [%s] at +0x%x", s.name, s.object, s.va - va))
						break
					}
				}
			}
			member_at[rva] = len(members)
			append(&members, m)
		}
	}
	crt_init_unit := attribute_crt_initializers(&retail, &funcs, &lm, units[:], datums[:])
	crt_checked := make(map[u64]bool)
	unlisted := [dynamic]string{}
	stray := [dynamic]string{}
	unattributed := [dynamic]string{}
	for s in lm.syms {
		if !s.func || s.sec == 0 {
			continue
		}
		if strings.has_prefix(s.name, "__wpl_keep_") && s.va >= base + 0x11df900 {
			continue
		}
		if ui, is_unit := unit_of_object[s.object]; is_unit {
			rva := s.va - base
			mi, listed := member_at[rva]
			if listed && members[mi].unit == ui {
				continue
			}
			if seh_u, is_seh := seh_funclet_unit[rva]; is_seh && seh_u == ui {
				continue
			}
			if crt_u, is_crt := crt_init_unit[rva]; is_crt && crt_u == ui && s.va >= base {
				if !crt_checked[rva] {
					crt_checked[rva] = true
					for k := sym_lower(&lm, s.va); k < len(lm.syms) && lm.syms[k].va == s.va; k += 1 {
						if is_stub_object(lm.syms[k].object) {
							append(&reasons, Reason{"provenance", fmt.aprintf("0x%x %s (%s): a stub also defines its address: %s [%s]", rva, s.name, units[ui].path, lm.syms[k].name, lm.syms[k].object)})
							break
						}
					}
					if fn, known := funcs[rva]; known {
						for k := sym_lower(&lm, s.va + 1); k < len(lm.syms) && lm.syms[k].va < s.va + fn.size; k += 1 {
							if lm.syms[k].object != units[ui].object && lm.syms[k].sec != 0 {
								append(&reasons, Reason{"provenance", fmt.aprintf("0x%x %s (%s): its extent holds %s [%s] at +0x%x", rva, s.name, units[ui].path, lm.syms[k].name, lm.syms[k].object, lm.syms[k].va - s.va)})
								break
							}
						}
					}
				}
				continue
			}
			if _, start := funcs[rva]; start && s.va >= base {
				append(&unlisted, fmt.aprintf("0x%x %s [%s]: a retail function start %s does not list", rva, s.name, s.object, units[ui].path))
			} else {
				append(&stray, fmt.aprintf("0x%x %s [%s]: %s's code at no member address (%s)", s.va, s.name, s.object, units[ui].path, section_name(&retail, s.va - base)))
			}
		} else if !is_stub_object(s.object) {
			where_ := "outside retail's sections: not in image.pe"
			if i := section_at(&retail, s.va - base); i >= 0 && s.va >= base {
				// in image.pe when its first linked bytes (wpl.pe) are there (imagexex lays the resources over .XBLD)
				rva := s.va - base
				there := true
				for k: u64 = 0; k < 16; k += 1 {
					lb, ok := linked_byte(&wpl, rva + k)
					if !ok || rva + k >= u64(len(B)) || B[rva + k] != lb {
						there = false
						break
					}
				}
				where_ = fmt.aprintf("%s, retail's %s", there ? "in image.pe" : "not in image.pe (other bytes there)", retail.sections[i].name)
				if mi, at_member := member_at[rva]; at_member {
					where_ = fmt.aprintf("an alias at member 0x%x of %s", rva, units[members[mi].unit].path)
				}
			}
			append(&unattributed, fmt.aprintf("0x%x %s [%s] (%s)", s.va, s.name, s.object, where_))
		}
	}
	not_compiled := 0
	for m in members {
		if !m.compiled {
			not_compiled += 1
		}
		for p in m.problems {
			append(&reasons, Reason{"provenance", fmt.aprintf("0x%x %s (%s): %s", m.rva, m.name, units[m.unit].path, p)})
		}
	}
	for x in unlisted {
		append(&reasons, Reason{"provenance", fmt.aprintf("unlisted member: %s", x)})
	}
	for x in stray {
		append(&reasons, Reason{"provenance", fmt.aprintf("unit code outside its members: %s", x)})
	}

	// ============================================================== e. unexplained bytes, as runs
	runs := [dynamic]Run{}
	for o in 0 ..< len(class) {
		if class[o] != CLASS_BAD {
			continue
		}
		if len(runs) > 0 && u64(o) <= runs[len(runs) - 1].end + 3 {
			runs[len(runs) - 1].end = u64(o) + 1
			runs[len(runs) - 1].n += 1
		} else {
			append(&runs, Run{off = u64(o), end = u64(o) + 1, n = 1})
		}
	}
	run_text :: proc(r: Run, retail: ^Pe, lm: ^Link_Map, base: u64) -> string {
		return fmt.aprintf("0x%x (%d bytes, %d differ) %s %s", r.off, r.end - r.off, r.n, section_name(retail, r.off), nearest(lm, base + r.off))
	}
	if bad_bytes > 0 {
		b := strings.builder_make()
		fmt.sbprintf(&b, "%d unexplained bytes in %d runs:", bad_bytes, len(runs))
		for r, i in runs {
			if i >= list_max {
				fmt.sbprintf(&b, " ...")
				break
			}
			fmt.sbprintf(&b, "%s %s", i == 0 ? "" : ";", run_text(r, &retail, &lm, base))
		}
		append(&reasons, Reason{"unexplained", strings.to_string(b)})
	}
	if len(R) != len(B) {
		append(&reasons, Reason{"unexplained", fmt.aprintf("sizes differ: retail %d bytes, image %d", len(R), len(B))})
	}

	// ============================================================== f. each member function over its extent
	identical, own_only, differ, uncompiled_same := 0, 0, 0, 0
	for &m in members {
		if m.extent == 0 {
			append(&reasons, Reason{"function", fmt.aprintf("0x%x %s (%s): no extent known", m.rva, m.name, units[m.unit].path)})
			continue
		}
		for o := m.rva; o < m.rva + m.extent && o < u64(len(class)); o += 1 {
			if class[o] == CLASS_BAD || class[o] == CLASS_PDATA {
				if m.bad_bytes == 0 {
					m.first_bad = o
				}
				m.bad_bytes += 1
			}
		}
		for w := m.rva; w < m.rva + m.extent; w += 4 {
			for o in w ..< w + 4 {
				if o < u64(len(class)) && class[o] == CLASS_OWN {
					m.own_words += 1
					break
				}
			}
		}
		if m.bad_bytes > 0 {
			differ += 1
			append(&reasons, Reason{"function", fmt.aprintf("0x%x %s (%s): %d of %d bytes differ unexplained, first at 0x%x", m.rva, m.name, units[m.unit].path, m.bad_bytes, m.extent, base + m.first_bad)})
		} else if !m.compiled {
			uncompiled_same += 1 // (retail's own bytes: d. fails it)
		} else if m.own_words > 0 {
			own_only += 1
		} else {
			identical += 1
		}
	}

	// ============================================================== summary
	pass := len(reasons) == 0
	out := strings.builder_make()
	post_hdr_start := min(int(hdr_end), len(R), len(B))
	post_header_differ := abs(len(R) - len(B))
	for o in post_hdr_start ..< min(len(R), len(B)) {
		if R[o] != B[o] {
			post_header_differ += 1
		}
	}
	post_header_identical := post_header_differ == 0
	retail_post_sha := sha256_hex(R[min(int(hdr_end), len(R)):])
	image_post_sha := sha256_hex(B[min(int(hdr_end), len(B)):])
	located := 0
	for d in datums {
		if d.located {
			located += 1
		}
	}
	units_with_data := make(map[int]bool)
	for d in datums {
		units_with_data[d.unit] = true
	}
	fmt.sbprintf(&out, "imagejudge: %d units, %d member functions; image %d bytes, retail %d; %d bytes differ (%d post-header from 0x%x; post-header sha256 %s, retail %s)\n", len(units), len(members), len(B), len(R), diff_count, post_header_differ, hdr_end, image_post_sha, retail_post_sha)
	fmt.sbprintf(&out, "a. PE headers: %s; e_lfanew 0x%x (Rich header %d entries) in retail, 0x%x (%d entries) built: %d bytes from 0x3c to e_lfanew differ (%s); %d of 0x%x header bytes differ at equal offsets\n", headers_ok ? "ok" : "FAIL", retail.e, rich_r, image.e, rich_b, rich_differ, rich_differ == 0 ? "identical" : (rich_ok ? "rich-header allowance" : "NOT ALLOWED"), raw_header_differ, hdr_end)
	if nt_differ > 0 {
		fmt.sbprintf(&out, "   NT headers + section table (at each e_lfanew): %d bytes differ in %d fields:\n", nt_differ, len(field_diffs))
		for fd in field_diffs {
			fmt.sbprintf(&out, "     %-46s retail %-12s built %-12s %s\n", fd.name, fd.retail, fd.built, fd.allowed >= 0 ? fmt.aprintf("allowed (%s)", allowances[fd.allowed].item) : "NOT ALLOWED")
		}
	}
	if dos_differ > 0 || pad_nonzero > 0 {
		fmt.sbprintf(&out, "   DOS header: %d bytes differ; header padding: %d non-zero bytes\n", dos_differ, pad_nonzero)
	}
	fmt.sbprintf(&out, "b. .pdata: %s; %d retail entries, %d built, %d missing, %d foreign (%d of them allowed); %d bytes of the .pdata windows differ, %d by order (%s)\n", pdata_ok ? "ok" : "FAIL", len(retail_pdata), len(built_pdata), len(missing), len(extra), len(extra) - unexcused_extra, pdata_bytes, order_bytes, order_bytes == 0 ? "none" : (order_ok ? "pdata-order allowance" : "NOT ALLOWED"))
	for e, i in missing {
		if i >= list_max {
			break
		}
		fmt.sbprintf(&out, "   missing %s\n", entry_text(e, &lm, &funcs, base))
	}
	for e, i in extra {
		if i >= list_max {
			break
		}
		fmt.sbprintf(&out, "   foreign %s: %s\n", entry_text(e, &lm, &funcs, base), extra_ok[i] ? "allowed (pdata-entry)" : "NOT ALLOWED")
	}
	own_ok := true
	for r in reasons {
		if r.check == "own-data" {
			own_ok = false
		}
	}
	explained_pairs := 0
	for p in pair_notes {
		if p.ok {
			explained_pairs += 1
		}
	}
	fmt.sbprintf(&out, "c. own data: %s; %d datums owned by %d units, %d located by name; %s: %d instructions (%d bytes) explained, %d operand pairs; %d pairs not explained (their bytes count under e.)\n", own_ok ? "ok" : "FAIL", len(datums), len(units_with_data), located, own_allowed ? "own-data allowance" : "no own-data allowance", explained_words, own_bytes, explained_pairs, len(pair_notes) - explained_pairs)
	for f in data_folds {
		fmt.sbprintf(&out, "   identical-data fold: %s\n", f)
	}
	for d in datums {
		if d.located {
			fmt.sbprintf(&out, "   %s (%s): retail 0x%x -> built 0x%x, %d bytes (size: %s), %s; %d operand pairs; contents %s\n", d.name, units[d.unit].path, d.retail, d.built, d.size, d.size_source, d.how, d.refs, d.differ == 0 ? "equal" : fmt.aprintf("%d words differ", d.differ))
		} else {
			fmt.sbprintf(&out, "   %s (%s): built 0x%x, %d bytes (size: %s); NOT LOCATED: %s\n", d.name, units[d.unit].path, d.built, d.size, d.size_source, d.how)
		}
	}
	shown := 0
	for p in pair_notes {
		if p.ok || shown >= list_max {
			continue
		}
		shown += 1
		fmt.sbprintf(&out, "   operand 0x%x (lis 0x%x): retail 0x%x, built 0x%x: %s\n", p.va, p.lis_va, p.ar, p.ab, p.why)
	}
	prov_ok := true
	for r in reasons {
		if r.check == "provenance" {
			prov_ok = false
		}
	}
	fmt.sbprintf(&out, "d. provenance: %s; %d of %d members compiled from their units' objects; %d unlisted; %d stray\n", prov_ok ? "ok" : "FAIL", len(members) - not_compiled, len(members), len(unlisted), len(stray))
	if len(unattributed) > 0 {
		fmt.sbprintf(&out, "   compiled code with no unit attribution (%d):\n", len(unattributed))
		for x, i in unattributed {
			if i >= list_max {
				fmt.sbprintf(&out, "     ...\n")
				break
			}
			fmt.sbprintf(&out, "     %s\n", x)
		}
	}
	fmt.sbprintf(&out, "e. unexplained: %s; %d bytes in %d runs\n", bad_bytes == 0 ? "ok" : "FAIL", bad_bytes, len(runs))
	for r, i in runs {
		if i >= list_max {
			fmt.sbprintf(&out, "   ... (%d runs)\n", len(runs))
			break
		}
		fmt.sbprintf(&out, "   %s\n", run_text(r, &retail, &lm, base))
	}
	fmt.sbprintf(&out, "f. functions: %s; %d identical, %d identical but for own-data operands, %d differ; %d with retail's bytes but not compiled from their unit (d.)\n", differ == 0 ? "ok" : "FAIL", identical, own_only, differ, uncompiled_same)
	for u, ui in units {
		n, same, own, bad := 0, 0, 0, 0
		for m in members {
			if m.unit != ui {
				continue
			}
			n += 1
			if m.bad_bytes > 0 || len(m.problems) > 0 || !m.compiled {
				bad += 1
			} else if m.own_words > 0 {
				own += 1
			} else {
				same += 1
			}
		}
		if bad > 0 || own > 0 {
			fmt.sbprintf(&out, "   %s: %d functions, %d identical, %d own-data operands only, %d failing\n", u.path, n, same, own, bad)
		}
	}
	used_rows := 0
	for a in allowances {
		if a.used {
			used_rows += 1
		}
	}
	fmt.sbprintf(&out, "allowances (%s): %d of %d rows used\n", allowances_path, used_rows, len(allowances))
	for a in allowances {
		if a.used {
			fmt.sbprintf(&out, "   %-11s %-46s %d bytes (removal: %s)\n", a.kind, a.item, a.bytes, a.removal)
		}
	}
	for a in allowances {
		if !a.used {
			fmt.sbprintf(&out, "   %-11s %-46s unused\n", a.kind, a.item)
		}
	}
	if pass {
		strings.write_string(&out, "imagejudge: PASS\n")
	} else {
		strings.write_string(&out, "reasons:\n")
		for r, i in reasons {
			fmt.sbprintf(&out, "  %d. [%s] %s\n", i + 1, r.check, r.text)
		}
		fmt.sbprintf(&out, "imagejudge: FAIL (%d reasons)\n", len(reasons))
	}
	fmt.print(strings.to_string(out))

	// ============================================================== JSON
	if json_path != "" {
		j := Json{b = strings.builder_make()}
		j_begin(&j, "", '{')
		j_str(&j, "verdict", pass ? "PASS" : "FAIL")
		j_int(&j, "reason_count", len(reasons))
		j_begin(&j, "reasons", '[')
		for r in reasons {
			j_begin(&j, "", '{')
			j_str(&j, "check", r.check)
			j_str(&j, "text", r.text)
			j_end(&j, '}')
		}
		j_end(&j, ']')
		j_begin(&j, "files", '{')
		j_str(&j, "retail", retail_path)
		j_str(&j, "image", image_path)
		j_str(&j, "wpl_pe", wpl_path)
		j_str(&j, "map", map_path)
		j_str(&j, "units", units_path)
		j_str(&j, "root", root)
		j_str(&j, "names", names_path)
		j_str(&j, "data_owners", owners_path)
		j_str(&j, "data_sizes", sizes_path)
		j_str(&j, "extents", extents_path)
		j_end(&j, '}')
		j_begin(&j, "counts", '{')
		j_int(&j, "units", len(units))
		j_int(&j, "members", len(members))
		j_int(&j, "image_bytes", len(B))
		j_int(&j, "retail_bytes", len(R))
		j_int(&j, "differing_bytes", diff_count)
		j_int(&j, "post_header_differing_bytes", post_header_differ)
		j_bool(&j, "post_header_identical", post_header_identical)
		j_str(&j, "retail_post_header_sha256", retail_post_sha)
		j_str(&j, "image_post_header_sha256", image_post_sha)
		j_int(&j, "functions_identical", identical)
		j_int(&j, "functions_own_data_only", own_only)
		j_int(&j, "functions_differ", differ)
		j_int(&j, "functions_not_compiled_but_identical", uncompiled_same)
		j_int(&j, "unexplained_bytes", bad_bytes)
		j_end(&j, '}')
		j_str(&j, "allowance_table", allowances_path)
		j_begin(&j, "allowances", '[')
		for a in allowances {
			j_begin(&j, "", '{')
			j_str(&j, "kind", a.kind)
			j_str(&j, "item", a.item)
			j_str(&j, "reason", a.reason)
			j_str(&j, "removal", a.removal)
			j_bool(&j, "used", a.used)
			j_int(&j, "bytes", a.bytes)
			j_begin(&j, "excused", '[')
			for x in a.excused {
				j_str(&j, "", x)
			}
			j_end(&j, ']')
			j_end(&j, '}')
		}
		j_end(&j, ']')
		j_begin(&j, "own_data_summary", '{')
		j_int(&j, "instructions", explained_words)
		j_int(&j, "bytes", own_bytes)
		j_int(&j, "pairs", explained_pairs)
		j_int(&j, "datums_referenced", count_referenced(datums[:]))
		j_end(&j, '}')
		j_begin(&j, "headers", '{')
		j_bool(&j, "ok", headers_ok)
		j_hex(&j, "retail_e_lfanew", u64(retail.e))
		j_hex(&j, "built_e_lfanew", u64(image.e))
		j_int(&j, "retail_rich_entries", rich_r)
		j_int(&j, "built_rich_entries", rich_b)
		j_int(&j, "stub_rich_bytes_differ", rich_differ)
		j_int(&j, "header_bytes_differ_at_equal_offsets", raw_header_differ)
		j_int(&j, "nt_bytes_differ", nt_differ)
		j_int(&j, "dos_bytes_differ", dos_differ)
		j_int(&j, "padding_nonzero", pad_nonzero)
		j_begin(&j, "fields", '[')
		for fd in field_diffs {
			j_begin(&j, "", '{')
			j_str(&j, "field", fd.name)
			j_str(&j, "retail", fd.retail)
			j_str(&j, "built", fd.built)
			j_int(&j, "bytes", fd.bytes)
			j_str(&j, "allowed_by", fd.allowed >= 0 ? allowances[fd.allowed].item : "")
			j_end(&j, '}')
		}
		j_end(&j, ']')
		j_end(&j, '}')
		j_begin(&j, "pdata", '{')
		j_bool(&j, "ok", pdata_ok)
		j_int(&j, "retail_entries", len(retail_pdata))
		j_int(&j, "built_entries", len(built_pdata))
		j_int(&j, "bytes_differ", pdata_bytes)
		j_int(&j, "bytes_differ_by_order", order_bytes)
		j_begin(&j, "missing", '[')
		for e in missing {
			j_str(&j, "", entry_text(e, &lm, &funcs, base))
		}
		j_end(&j, ']')
		j_begin(&j, "foreign", '[')
		for e, i in extra {
			j_begin(&j, "", '{')
			j_str(&j, "entry", entry_text(e, &lm, &funcs, base))
			j_bool(&j, "allowed", extra_ok[i])
			j_end(&j, '}')
		}
		j_end(&j, ']')
		j_end(&j, '}')
		j_begin(&j, "own_data", '{')
		j_begin(&j, "datums", '[')
		for d in datums {
			j_begin(&j, "", '{')
			j_str(&j, "name", d.name)
			j_str(&j, "unit", units[d.unit].path)
			j_hex(&j, "built", d.built)
			j_int(&j, "size", int(d.size))
			j_str(&j, "size_source", d.size_source)
			j_bool(&j, "located", d.located)
			if d.located {
				j_hex(&j, "retail", d.retail)
			}
			j_str(&j, "how", d.how)
			j_int(&j, "operand_pairs", d.refs)
			j_int(&j, "content_words_differ", d.differ)
			j_end(&j, '}')
		}
		j_end(&j, ']')
		j_begin(&j, "operand_pairs", '[')
		for p in pair_notes {
			j_begin(&j, "", '{')
			j_hex(&j, "use", p.va)
			j_hex(&j, "lis", p.lis_va)
			j_hex(&j, "retail_address", p.ar)
			j_hex(&j, "built_address", p.ab)
			j_str(&j, "datum", p.datum >= 0 ? datums[p.datum].name : "")
			j_bool(&j, "ok", p.ok)
			if !p.ok {
				j_str(&j, "why", p.why)
			}
			j_end(&j, '}')
		}
		j_end(&j, ']')
		j_end(&j, '}')
		j_begin(&j, "provenance", '{')
		j_int(&j, "not_compiled", not_compiled)
		j_begin(&j, "unlisted", '[')
		for x in unlisted {
			j_str(&j, "", x)
		}
		j_end(&j, ']')
		j_begin(&j, "stray", '[')
		for x in stray {
			j_str(&j, "", x)
		}
		j_end(&j, ']')
		j_begin(&j, "unattributed_code", '[')
		for x in unattributed {
			j_str(&j, "", x)
		}
		j_end(&j, ']')
		j_end(&j, '}')
		j_begin(&j, "unexplained", '{')
		j_int(&j, "bytes", bad_bytes)
		j_int(&j, "runs", len(runs))
		j_begin(&j, "list", '[')
		for r, i in runs {
			if i >= 200 {
				break
			}
			j_str(&j, "", run_text(r, &retail, &lm, base))
		}
		j_end(&j, ']')
		j_end(&j, '}')
		j_begin(&j, "units", '[')
		for u, ui in units {
			j_begin(&j, "", '{')
			j_str(&j, "unit", u.path)
			j_str(&j, "object", u.object)
			j_begin(&j, "functions", '[')
			for m in members {
				if m.unit != ui {
					continue
				}
				j_begin(&j, "", '{')
				j_hex(&j, "rva", m.rva)
				j_str(&j, "name", m.name)
				j_int(&j, "extent", int(m.extent))
				j_str(&j, "extent_from", m.from)
				j_bool(&j, "compiled_from_unit", m.compiled)
				status := m.compiled ? "identical" : "retail's bytes, not compiled from the unit"
				if m.bad_bytes > 0 {
					status = "differs"
				} else if m.own_words > 0 {
					status = "own-data operands only"
				}
				j_str(&j, "bytes", status)
				j_int(&j, "own_data_words", m.own_words)
				j_int(&j, "unexplained_bytes", m.bad_bytes)
				j_begin(&j, "problems", '[')
				for p in m.problems {
					j_str(&j, "", p)
				}
				j_end(&j, ']')
				j_end(&j, '}')
			}
			j_end(&j, ']')
			j_end(&j, '}')
		}
		j_end(&j, ']')
		j_end(&j, '}')
		strings.write_byte(&j.b, '\n')
		if os.write_entire_file(json_path, strings.to_string(j.b)) != nil {
			die("imagejudge: cannot write %s", json_path)
		}
	}
	os.exit(pass ? 0 : 1)
}

count_referenced :: proc(datums: []Datum) -> int {
	n := 0
	for d in datums {
		if d.refs > 0 {
			n += 1
		}
	}
	return n
}

// ---------------------------------------------------------------------------------------------------------- JSON

Json :: struct {
	b:     strings.Builder,
	first: [dynamic]bool,
}

json_str :: proc(b: ^strings.Builder, s: string) {
	strings.write_byte(b, '"')
	for c in transmute([]u8)s {
		switch c {
		case '"':
			strings.write_string(b, "\\\"")
		case '\\':
			strings.write_string(b, "\\\\")
		case '\n':
			strings.write_string(b, "\\n")
		case '\t':
			strings.write_string(b, "\\t")
		case '\r':
			strings.write_string(b, "\\r")
		case:
			if c < 0x20 {
				fmt.sbprintf(b, "\\u%04x", c)
			} else {
				strings.write_byte(b, c)
			}
		}
	}
	strings.write_byte(b, '"')
}

j_sep :: proc(j: ^Json, key: string) {
	n := len(j.first)
	if n > 0 {
		if !j.first[n - 1] {
			strings.write_byte(&j.b, ',')
		}
		j.first[n - 1] = false
	}
	if key != "" {
		json_str(&j.b, key)
		strings.write_byte(&j.b, ':')
	}
}

j_begin :: proc(j: ^Json, key: string, c: u8) {
	j_sep(j, key)
	strings.write_byte(&j.b, c)
	append(&j.first, true)
}

j_end :: proc(j: ^Json, c: u8) {
	pop(&j.first)
	strings.write_byte(&j.b, c)
}

j_str :: proc(j: ^Json, key: string, v: string) {
	j_sep(j, key)
	json_str(&j.b, v)
}

j_int :: proc(j: ^Json, key: string, v: int) {
	j_sep(j, key)
	fmt.sbprintf(&j.b, "%d", v)
}

j_bool :: proc(j: ^Json, key: string, v: bool) {
	j_sep(j, key)
	strings.write_string(&j.b, v ? "true" : "false")
}

j_hex :: proc(j: ^Json, key: string, v: u64) {
	j_sep(j, key)
	fmt.sbprintf(&j.b, "\"0x%x\"", v)
}
