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
  "init_kheap p = Some (TCB tcb) \<Longrightarrow> tcb = init_idle_tcb"
  by (auto simp: init_kheap_def init_gen_kheap_def init_irq_cnodes_def map_add_def
           dest: init_arch_kheap_ArchObj
           split: option.splits if_split_asm)

lemma valid_sched_init_A_st:
  "valid_sched init_A_st"
  using ct_idle_init_A_st
  by (clarsimp simp: valid_sched_def init_A_st_simps const_def valid_queues_2_def
                     ct_not_in_q_def valid_sched_action_def weak_valid_sched_action_def
                     switch_in_cur_domain_def ct_in_cur_domain_2_def not_queued_def
                     is_activatable_def valid_blocked_def valid_idle_etcb_def etcb_at'_def
                     etcbs_of'_def ct_in_state_def pred_tcb_at_def obj_at_def
                     st_tcb_at_kh_def obj_at_kh_def)
     (fastforce dest: init_kheap_TCB simp: init_idle_tcb_def etcb_of_def
                split: option.splits kernel_object.splits)

(* Init_A is not empty. *)
lemma init_A_st_Init_A:
  "((tc, init_A_st), IdleMode, None) \<in> Init_A"
  unfolding Init_A_def
  using invs_A ct_idle_init_A_st valid_list_init_A_st valid_sched_init_A_st
        valid_domain_list_init_A_st
  by (simp add: init_A_st_simps)

end
