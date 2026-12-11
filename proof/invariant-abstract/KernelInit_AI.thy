(*
 * Copyright 2014, General Dynamics C4 Systems
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(* Show that the initial set of ADT states init_A is not empty and provide a property
   interface for the initial states to the refinement proofs that does not depend on
   the example states. *)

theory KernelInit_AI
imports
  ArchKernelInit_AI
  DetSchedInvs_AI
begin

arch_requalify_facts ct_idle_init_A_st invs_A init_arch_kheap_ArchObj


section \<open>Initial ADT state set properties\<close>

lemma akernel_init_invs:
  "\<forall>((tc, s), m, e) \<in> Init_A.
     invs s \<and> (m = UserMode \<and> ct_running s \<or> m = IdleMode \<and> ct_idle s)"
  by (auto simp: Init_A_def)


section \<open>The initial ADT state set is not empty\<close>

(* The following properties about init_A_st are here, because we can prove them generically here. *)

lemma valid_list_init_A_st:
  "valid_list init_A_st"
  by (simp add: valid_list_2_def init_A_st_simps init_cdt_def const_def)

lemma valid_domain_list_init_A_st:
  "valid_domain_list init_A_st"
  using numDomainSchedules_gt_1
  by (simp add: init_A_st_simps valid_domain_list_def nth_Cons')

lemma init_kheap_TCB:
  "init_kheap p = Some (TCB tcb) \<Longrightarrow> p = idle_thread_ptr \<and> tcb = init_idle_tcb"
  by (auto simp: init_kheap_def init_gen_kheap_def init_irq_cnodes_def map_add_def
           dest: init_arch_kheap_ArchObj
           split: option.splits if_split_asm)

lemma init_kheap_SchedContext:
  "init_kheap p = Some (SchedContext sc n) \<Longrightarrow> p = idle_sc_ptr \<and> sc = init_idle_sc \<and> n = 0"
  by (auto simp: init_kheap_def init_gen_kheap_def init_irq_cnodes_def map_add_def
           dest: init_arch_kheap_ArchObj
           split: option.splits if_split_asm)

lemma init_kheap_no_ipc_objs:
  "init_kheap p \<noteq> Some (Endpoint ep)"
  "init_kheap p \<noteq> Some (Notification ntfn)"
  "init_kheap p \<noteq> Some (Reply reply)"
  by (auto simp: init_kheap_def init_gen_kheap_def init_irq_cnodes_def map_add_def
           dest: init_arch_kheap_ArchObj
           split: option.splits if_split_asm)

lemma init_kheap_idle_sc:
  "init_kheap idle_sc_ptr = Some (SchedContext init_idle_sc 0)"
  using invs_valid_idle[OF invs_A]
  by (fastforce simp: valid_idle_def obj_at_def init_A_st_simps dest: init_kheap_SchedContext)

lemma valid_sched_init_A_st:
  "valid_sched init_A_st"
  sorry

lemma cur_sc_active_init_A_st:
  "cur_sc_active init_A_st"
  by (clarsimp simp: init_A_st_simps init_kheap_idle_sc vs_all_heap_simps active_sc_def
                     init_idle_sc_def MIN_REFILLS_def)

lemma ct_not_in_release_q_init_A_st:
  "ct_not_in_release_q init_A_st"
  by (clarsimp simp: init_A_st_simps not_in_release_q_def in_queue_2_def)

lemma valid_machine_time_init_A_st:
  "valid_machine_time init_A_st"
  by (clarsimp simp: init_A_st_simps valid_machine_time_def init_machine_state_def)

lemma current_time_bounded_init_A_st:
  "current_time_bounded init_A_st"
  using getCurrentTime_buffer_no_overflow
  by (clarsimp simp: current_time_bounded_def init_A_st_simps)

lemma consumed_time_bounded_init_A_st:
  "consumed_time_bounded init_A_st"
  by (clarsimp simp: init_A_st_simps)

lemma cur_sc_offset_ready_init_A_st:
  "cur_sc_offset_ready (consumed_time init_A_st) init_A_st"
  by (clarsimp simp: init_A_st_simps)

lemma cur_sc_offset_sufficient_init_A_st:
  "cur_sc_offset_sufficient (consumed_time init_A_st) init_A_st"
  by (clarsimp simp: init_A_st_simps)

(* Init_A is not empty. *)
lemma init_A_st_Init_A:
  "((tc, init_A_st), IdleMode, None) \<in> Init_A"
  unfolding Init_A_def
  using invs_A ct_idle_init_A_st valid_list_init_A_st valid_sched_init_A_st
        valid_domain_list_init_A_st cur_sc_active_init_A_st ct_not_in_release_q_init_A_st
        valid_machine_time_init_A_st current_time_bounded_init_A_st
        consumed_time_bounded_init_A_st cur_sc_offset_ready_init_A_st
        cur_sc_offset_sufficient_init_A_st
  by (simp add: init_A_st_simps)

end
