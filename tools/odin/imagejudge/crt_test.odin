package main

import "core:testing"

put_be32 :: proc(buf: []u8, off: int, v: u32) {
	buf[off + 0] = u8(v >> 24)
	buf[off + 1] = u8(v >> 16)
	buf[off + 2] = u8(v >> 8)
	buf[off + 3] = u8(v)
}

@(test)
test_crt_initializer_attribution_and_negative_controls :: proc(t: ^testing.T) {
	context.allocator = context.temp_allocator
	base := u64(0x8200_0000)
	buf := make([]u8, 0x3000)
	retail := Pe{
		data = buf,
		base = base,
		sections = make([dynamic]Section),
	}
	// .text: [0x1000, 0x2000), executable; .data: [0x2000, 0x3000), writable
	append(&retail.sections, Section{name = ".text", va = 0x1000, vsize = 0x1000, ptr = 0x1000, rsize = 0x1000, flags = 0x6000_0020})
	append(&retail.sections, Section{name = ".data", va = 0x2000, vsize = 0x1000, ptr = 0x2000, rsize = 0x1000, flags = 0xC000_0040})

	// Functions in .text:
	// 0x1100: atexit (size 4: blr)
	// 0x1200: E0 (size 12: lis r3, 0x8200; addi r3, r3, 0x1300; b 0x1100)
	// 0x1300: F0 (size 12: lis r11, 0x8200; stw r9, 0x2100(r11); blr) -> touches datum0 at 0x82002100 (unit 0)
	// 0x1210: E1 (size 12: lis r3, 0x8200; addi r3, r3, 0x1310; b 0x1100) -> atexit-only + empty F1
	// 0x1310: F1 (size 4: blr)
	// 0x1220: E2 (size 12: lis r3, 0x8200; addi r3, r3, 0x2200; blr) -> touches datum1 at 0x82002200 (unit 1)
	put_be32(buf, 0x1100, 0x4e80_0020)

	// E0 @ 0x1200 -> calls atexit(0x82001300)
	put_be32(buf, 0x1200, 0x3c60_8200) // lis r3, -0x7e00 (0x8200)
	put_be32(buf, 0x1204, 0x3863_1300) // addi r3, r3, 0x1300
	put_be32(buf, 0x1208, 0x4bff_fef8) // b 0x1100 (-0x108)

	// F0 @ 0x1300 -> writes 0x82002100
	put_be32(buf, 0x1300, 0x3d60_8200) // lis r11, 0x8200
	put_be32(buf, 0x1304, 0x912b_2100) // stw r9, 0x2100(r11)
	put_be32(buf, 0x1308, 0x4e80_0020) // blr

	// E1 @ 0x1210 -> calls atexit(0x82001310)
	put_be32(buf, 0x1210, 0x3c60_8200) // lis r3, 0x8200
	put_be32(buf, 0x1214, 0x3863_1310) // addi r3, r3, 0x1310
	put_be32(buf, 0x1218, 0x4bff_fee8) // b 0x1100 (-0x118)

	// F1 @ 0x1310 -> empty blr
	put_be32(buf, 0x1310, 0x4e80_0020)

	// E2 @ 0x1220 -> touches 0x82002200 (unit 1), no atexit
	put_be32(buf, 0x1220, 0x3c60_8200) // lis r3, 0x8200
	put_be32(buf, 0x1224, 0x3863_2200) // addi r3, r3, 0x2200
	put_be32(buf, 0x1228, 0x4e80_0020) // blr

	// .CRT$XCU table at 0x2010: [0, 0x82001200, 0x82001210, 0x82001220, 0]
	put_be32(buf, 0x2010, 0)
	put_be32(buf, 0x2014, 0x8200_1200)
	put_be32(buf, 0x2018, 0x8200_1210)
	put_be32(buf, 0x201c, 0x8200_1220)
	put_be32(buf, 0x2020, 0)

	funcs := make(map[u64]Func)
	funcs[0x1100] = Func{rva = 0x1100, size = 4, name = "atexit", named = true}
	funcs[0x1200] = Func{rva = 0x1200, size = 12}
	funcs[0x1300] = Func{rva = 0x1300, size = 12}
	funcs[0x1210] = Func{rva = 0x1210, size = 12}
	funcs[0x1310] = Func{rva = 0x1310, size = 4}
	funcs[0x1220] = Func{rva = 0x1220, size = 12}

	xcu := find_retail_xcu_entries(&retail, &funcs)
	testing.expect_value(t, len(xcu), 3)
	testing.expect_value(t, xcu[0], u64(0x1200))
	testing.expect_value(t, xcu[1], u64(0x1210))
	testing.expect_value(t, xcu[2], u64(0x1220))

	units := []Unit{
		{path = "tu/foo.cpp", object = "foo.obj"},
		{path = "tu/bar.cpp", object = "bar.obj"},
	}
	datums := []Datum{
		{name = "g_foo", unit = 0, built = 0x8200_2100, retail = 0x8200_2100, size = 12, located = true},
		{name = "g_bar", unit = 1, built = 0x8200_2200, retail = 0x8200_2200, size = 16, located = true},
	}

	// Positive case: foo.obj compiles E0+F0 and adjacent empty-F E1+F1; bar.obj compiles E2.
	lm_ok: Link_Map
	append(&lm_ok.syms, Sym{va = 0x8200_1200, sec = 1, name = "__wpl_init_1200", func = true, object = "foo.obj"})
	append(&lm_ok.syms, Sym{va = 0x8200_1210, sec = 1, name = "__wpl_init_1210", func = true, object = "foo.obj"})
	append(&lm_ok.syms, Sym{va = 0x8200_1220, sec = 1, name = "__wpl_init_1220", func = true, object = "bar.obj"})
	append(&lm_ok.syms, Sym{va = 0x8200_1300, sec = 1, name = "__wpl_init_1300", func = true, object = "foo.obj"})
	append(&lm_ok.syms, Sym{va = 0x8200_1310, sec = 1, name = "__wpl_init_1310", func = true, object = "foo.obj"})

	got := attribute_crt_initializers(&retail, &funcs, &lm_ok, units, datums)
	testing.expect_value(t, got[0x1200], 0)
	testing.expect_value(t, got[0x1300], 0)
	testing.expect_value(t, got[0x1210], 0)
	testing.expect_value(t, got[0x1310], 0)
	testing.expect_value(t, got[0x1220], 1)

	// Negative case 1: foo.obj tries to claim E2 (whose datum belongs to bar.obj) -> rejected.
	lm_bad1: Link_Map
	append(&lm_bad1.syms, Sym{va = 0x8200_1220, sec = 1, name = "__wpl_init_1220", func = true, object = "foo.obj"})
	got_bad1 := attribute_crt_initializers(&retail, &funcs, &lm_bad1, units, datums)
	_, has_1220 := got_bad1[0x1220]
	testing.expect(t, !has_1220, "foreign datum's CRT slot must not be attributed to foo.obj")

	// Negative case 2: foo.obj tries to claim ONLY E1+F1 (unanchored empty blr) -> rejected.
	lm_bad2: Link_Map
	append(&lm_bad2.syms, Sym{va = 0x8200_1210, sec = 1, name = "__wpl_init_1210", func = true, object = "foo.obj"})
	append(&lm_bad2.syms, Sym{va = 0x8200_1310, sec = 1, name = "__wpl_init_1310", func = true, object = "foo.obj"})
	got_bad2 := attribute_crt_initializers(&retail, &funcs, &lm_bad2, units, datums)
	_, has_1210 := got_bad2[0x1210]
	testing.expect(t, !has_1210, "unanchored empty-F CRT slot must not be attributed")
}
