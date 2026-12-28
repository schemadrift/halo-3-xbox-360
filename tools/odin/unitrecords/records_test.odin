package unitrecords

import "core:testing"

@(test)
headers :: proc(t: ^testing.T) {
	valid := []string{
		"// lib/a.obj: from the records 0x123 0X456\nvoid example();\n",
		"// lib/a.obj: from the records none\n// @flags /TP /O2 /Oc\n",
		"// lib/a.obj: from the records none\r\n\r\n",
		"// lib/a.obj: from the records data\n// @flags /TP /O2 /Oc\nint datum = 1;\n",
	}
	for raw in valid {
		rvas, err := parse(raw)
		delete(rvas)
		testing.expect(t, err == "", raw)
	}
	invalid := []string{
		"// no header\n",
		"// lib/a.obj: from the records \n",
		"// lib/a.obj: from the records none 0x123\n",
		"// lib/a.obj: from the records 0x123 none\n",
		"// lib/a.obj: from the records data 0x123\n",
		"// lib/a.obj: from the records 0x123 data\n",
		"// lib/a.obj: from the records 0x100000000\n",
		"// lib/a.obj: from the records 0xnope\n",
		"// lib/a.obj: from the records none\nint silently_ignored;\n",
		"int silently_ignored;\n// lib/a.obj: from the records none\n",
		"// lib/a.obj: from the records none\n#include \"hidden.h\"\n",
		"\n\n\n\n\n// lib/a.obj: from the records none\n",
	}
	for raw in invalid {
		rvas, err := parse(raw)
		delete(rvas)
		testing.expect(t, err != "", raw)
	}
	rvas, err := parse(valid[0])
	defer delete(rvas)
	testing.expect(t, err == "" && len(rvas) == 2 && rvas[0] == 0x123 && rvas[1] == 0x456)
	drvas, derr := parse(valid[3])
	defer delete(drvas)
	testing.expect(t, derr == "" && len(drvas) == 0)
}
