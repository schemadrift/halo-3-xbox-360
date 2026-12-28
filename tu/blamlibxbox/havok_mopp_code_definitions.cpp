// blamlibxbox/havok_mopp_code_definitions.obj: from the records 0xf6988 0x259d98 0x259e00
// @flags /TP /O2 /Oc
#include "cseries/crt_xdk.h"
// @address 0x259e00 ??1phys_bvh_bytecode@@UAA@XZ
// @address 0x259d98 ??_Gphys_bvh_bytecode@@UAAPAXI@Z
#include "tag_files/tag_groups.h"
#include "phys/phys_collide.h"
#include "physics/havok_mopp_code_definitions.h"

phys_bvh_bytecode::~phys_bvh_bytecode()
{
}

// @address 0xf6988 ?havok_mopp_code_definitions_fixup@@YAXPAUs_tag_block@@@Z
void havok_mopp_code_definitions_fixup(s_tag_block *mopp_codes)
{
    for (long mopp_code_index = 0; mopp_code_index < mopp_codes->count; mopp_code_index++)
    {
        s_havok_mopp_code_definition *definition =
            TAG_BLOCK_GET_ELEMENT(mopp_codes, mopp_code_index, s_havok_mopp_code_definition);
        phys_bvh_bytecode *mopp_code = &definition->runtime_mopp_code;
        phys_bvh_bytecode::bytecode_info code_info = mopp_code->m_bvh_info;
        new (mopp_code) phys_bvh_bytecode(code_info, static_cast<const unsigned char *>(definition->mopp_code.address),
            definition->mopp_code.count);
        mopp_code->m_object_ref_count = 128;
    }
}
