#ifndef PHYSICS_COLLISION_INSTANCED_GEOMETRY_DEFINITION_TYPES_H
#define PHYSICS_COLLISION_INSTANCED_GEOMETRY_DEFINITION_TYPES_H

struct s_collision_instanced_geometry_definition {
    char m_cluster_shape[44];
    char m_mopp_shape[28];
    s_tag_block m_mopp_codes;
};

#endif // PHYSICS_COLLISION_INSTANCED_GEOMETRY_DEFINITION_TYPES_H
