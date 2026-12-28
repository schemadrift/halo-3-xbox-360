#ifndef PHYSICS_COLLISION_BSP_PHYSICS_DEFINITIONS_H
#define PHYSICS_COLLISION_BSP_PHYSICS_DEFINITIONS_H

// Functions defined in tu/blamlibxbox/collision_bsp_physics_definitions.cpp that other units call.

struct collision_bsp;
struct s_collision_bsp_physics_definition {
    char m_geometry_shape[80];
    char m_mopp_shape[32];
};
struct s_tag_block;

bool collision_bsp_physics_definition_fixup(s_collision_bsp_physics_definition *definition, long index, s_tag_block *mopp_codes, const collision_bsp *bsp);


#endif // PHYSICS_COLLISION_BSP_PHYSICS_DEFINITIONS_H
