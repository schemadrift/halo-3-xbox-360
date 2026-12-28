// blamlibxbox/character_physics_definitions.obj: from the records 0x2df710
// @flags /TP /O2 /Oc
#include "tag_files/tag_groups.h"
#include <stddef.h>
#include "physics/character_physics_definitions.h"
#include "physics/character_physics_shapes.h"
#include "phys/phys_base.h"
#include "physics/character_physics_definitions_internals.h"

// @address 0x1c00d8 ??0c_transform_shape@@QAA@Vphys_fixup_tag@@JPAVphys_shape@@@Z
// @address 0x2df710 ?character_physics_definition_fixup@@YAXPAUs_character_physics_definition@@@Z
void character_physics_definition_fixup(s_character_physics_definition *definition)
{
    for (long i = 0; i < definition->dead_spheres.count; i++)
    {
        sphere_definition *sphere = (sphere_definition *)character_physics_definitions_get_element(
            &definition->dead_spheres, i, sizeof(sphere_definition));
        c_sphere_shape *shape = new (&sphere->sphere) c_sphere_shape(phys_fixup_tag());
        c_transform_shape *transform = new (&sphere->transform) c_transform_shape(phys_fixup_tag(), 0, &sphere->sphere);
    }
    for (long i = 0; i < definition->pills.count; i++)
    {
        pill_definition *pill = (pill_definition *)character_physics_definitions_get_element(&definition->pills, i, sizeof(pill_definition));
        c_capsule_shape *shape = new (&pill->pill) c_capsule_shape(phys_fixup_tag());
    }
    for (long i = 0; i < definition->spheres.count; i++)
    {
        sphere_definition *sphere = (sphere_definition *)character_physics_definitions_get_element(&definition->spheres, i, sizeof(sphere_definition));
        c_sphere_shape *shape = new (&sphere->sphere) c_sphere_shape(phys_fixup_tag());
        c_transform_shape *transform = new (&sphere->transform) c_transform_shape(phys_fixup_tag(), 0, &sphere->sphere);
    }
}

const phys_shape *character_physics_definition_get_shape(const s_character_physics_definition *definition,
    s_character_physics_definition::e_shape_type shape_type)
{
    const phys_shape *shape = NULL;
    if (definition->pills.count)
        shape = &TAG_BLOCK_GET_ELEMENT(&definition->pills, shape_type, pill_definition)->pill;
    else if (!character_physics_definition_test_flag(definition, s_character_physics_definition::_use_spheres))
        shape = &TAG_BLOCK_GET_ELEMENT(&definition->spheres, shape_type, sphere_definition)->transform;
    else
        shape = &TAG_BLOCK_GET_ELEMENT(&definition->spheres, shape_type, sphere_definition)->sphere;
    return shape;
}
