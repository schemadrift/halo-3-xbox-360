package unitrecords

import "core:strconv"
import "core:strings"

// An explicitly empty unit is a retired ownership entry, not an uncompiled
// source file. Only blank lines and line comments may remain in it.
parse :: proc(raw: string) -> (rvas: [dynamic]u32, err: string) {
	lines := strings.split_lines(raw)
	defer delete(lines)
	for line in lines[:min(len(lines), 5)] {
		header := strings.trim_space(line)
		if !strings.has_prefix(header, "//") { continue }
		pos := strings.index(header, "from the records ")
		if pos < 0 { continue }
		rest := strings.trim_space(header[pos + len("from the records "):])
		if rest == "none" {
			for source_line in lines {
				t := strings.trim_space(source_line)
				if t != "" && !strings.has_prefix(t, "//") {
					return rvas, "an empty unit ('from the records none') may contain only blank lines and // comments"
				}
			}
			return rvas, ""
		}
		if rest == "data" {
			return rvas, ""
		}
		if rest == "" { return rvas, "empty member list: use 'from the records none' for a retired unit or 'data' for a data-only unit" }
		tokens := strings.fields(rest)
		defer delete(tokens)
		for tok in tokens {
			if !(strings.has_prefix(tok, "0x") || strings.has_prefix(tok, "0X")) {
				return rvas, "member list must contain only hexadecimal RVAs, or exactly 'none' or 'data'"
			}
			v, ok := strconv.parse_u64_of_base(tok[2:], 16)
			if !ok || v > 0xffffffff { return rvas, "invalid RVA in member list" }
			append(&rvas, u32(v))
		}
		return rvas, ""
	}
	return rvas, "missing '// <lib>/<obj>.obj: from the records 0x...' (or 'none' / 'data') header in top 5 lines"
}
