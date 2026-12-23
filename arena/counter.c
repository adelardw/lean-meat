#include <stdint.h>
#include <stdio.h>
#include <inttypes.h>
#include <qemu-plugin.h>
QEMU_PLUGIN_EXPORT int qemu_plugin_version = QEMU_PLUGIN_VERSION;
static qemu_plugin_u64 total;
static void count(qemu_plugin_id_t id, struct qemu_plugin_tb *tb){
 qemu_plugin_register_vcpu_tb_exec_inline_per_vcpu(tb,QEMU_PLUGIN_INLINE_ADD_U64,total,qemu_plugin_tb_n_insns(tb));
}
static void finish(qemu_plugin_id_t id, void *p){
 fprintf(stderr,"guest_insns=%" PRIu64 "\n",qemu_plugin_u64_sum(total));
}
QEMU_PLUGIN_EXPORT int qemu_plugin_install(qemu_plugin_id_t id,const qemu_info_t *info,int argc,char **argv){
 total=qemu_plugin_scoreboard_u64(qemu_plugin_scoreboard_new(sizeof(uint64_t)));
 qemu_plugin_register_vcpu_tb_trans_cb(id,count);
 qemu_plugin_register_atexit_cb(id,finish,NULL);
 return 0;
}
