// blamlibxbox/havok_vehicle_physics_definitions.obj: from the records 0xdc560 0x2de828
// @flags /TP /O2 /Oc
#include "math/real_math_types.h"
#include <stddef.h>
#include "tag_files/tag_types.h"
#include "tag_files/tag_groups.h"
#include "physics/havok_vehicle_physics_definitions.h"
// @address 0x2de828 ?havok_vehicle_physics_definition_fixup@@YAXPAUs_havok_vehicle_physics_definition@@@Z
// @address 0x6203c8 ??0phys_list_shape@@QAA@Vphys_fixup_tag@@@Z
// @address 0x61fe00 ?recompute_bounds_extents@phys_list_shape@@QAAXXZ


#include "physics/physics_model_shape_internal.h"
#include "physics/havok_vehicle_physics.h"

//  0xdc560 ?havok_vehicle_physics_get_phantom_aabb@@@@
bool havok_vehicle_physics_get_phantom_aabb(const s_havok_vehicle_physics_definition *definition, real_rectangle3d *aabb)
{
    bool result = false;
    if (definition->shapes.count != 0) {
        s_havok_vehicle_physics_shapes *shapes = (s_havok_vehicle_physics_shapes *)tag_block_get_element_with_size(
            &definition->shapes, 0, sizeof(s_havok_vehicle_physics_shapes));
        if ((shapes->flags & 1) != 0) {
            *aabb = shapes->phantom_aabb;
            result = true;
        }
    }
    return result;
}

void havok_vehicle_physics_definition_fixup(s_havok_vehicle_physics_definition *definition)
{
    if (definition->shapes.count != 0)
    {
        s_havok_vehicle_physics_shapes *shapes = (s_havok_vehicle_physics_shapes *)tag_block_get_element_with_size(
            &definition->shapes, 0, sizeof(s_havok_vehicle_physics_shapes));

        for (long shape_index = 0; shape_index < shapes->shape_count; shape_index++)
        {
            c_multi_sphere_shape *multi_sphere_shape = new (&shapes->spheres[shape_index]) c_multi_sphere_shape(phys_fixup_tag());
        }

        if (shapes->shape_count > 0)
        {
            phys_list_shape::child_shape_entry *child_infos = shapes->child_infos;

            for (long shape_index = 0; shape_index < shapes->shape_count; shape_index++)
            {
                child_infos[shape_index].m_proxy_shape = &shapes->spheres[shape_index];
                child_infos[shape_index].m_collision_filter_info = 0;
                const_cast<phys_shape *>(child_infos[shape_index].m_proxy_shape)->set_user_data(shape_index + 1);
            }

            c_list_shape *list_shape = new (&shapes->list_shape) c_list_shape(phys_fixup_tag());
            shapes->list_shape.m_child_info.m_data = shapes->child_infos;
            shapes->list_shape.recompute_bounds_extents();
        }
    }
}
