#ifndef CACHE_TAG_RESOURCE_PAGING_TASK_H
#define CACHE_TAG_RESOURCE_PAGING_TASK_H

#include <stddef.h>
#include "cache/tag_resource_paging_decoder.h"

class c_tag_resource_paging_receiver
{
public:
    virtual void handle(unsigned __int64 buffer) = 0;
};

// 0x2af730, 0x2af618. The fifth operation constructs the context's object.
class c_tag_resource_paging_task
{
public:
    virtual int is_receiver_null();
    virtual c_tag_resource_paging_receiver *process();
    virtual c_tag_resource_paging_receiver *process_and_handle(unsigned __int64 buffer);
    virtual void reset_receiver(int value, int slot, int argument);
    virtual void initialize_context(void *context) = 0;

    __declspec(align(8)) char context[24];
    c_tag_resource_paging_receiver *receiver;
};

class c_tag_resource_paging_secondary_task
{
public:
    virtual int is_receiver_null();
    virtual s_saved_film_stream_compressor *process();
    virtual s_saved_film_stream_compressor *process_and_handle(unsigned __int64 buffer);
    virtual void reset_receiver(int value, int slot, int argument);
    virtual void initialize_context(void *context);

    __declspec(align(8)) s_tag_resource_paging_owner context;
};

typedef char paging_stream_factory_base_size[(sizeof(c_tag_resource_paging_task) == 0x28) ? 1 : -1];
typedef char paging_task_context_offset[(offsetof(c_tag_resource_paging_task, context) == 8) ? 1 : -1];
typedef char paging_task_receiver_offset[(offsetof(c_tag_resource_paging_task, receiver) == 0x20) ? 1 : -1];
typedef char paging_secondary_task_context_offset[(offsetof(c_tag_resource_paging_secondary_task, context) == 8) ? 1 : -1];
typedef char paging_secondary_task_receiver_offset[
    (offsetof(c_tag_resource_paging_secondary_task, context) + offsetof(s_tag_resource_paging_owner, decoder) == 0x9858) ? 1 : -1];

#endif
