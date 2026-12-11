(*
 * Copyright 2026, Proofcraft Pty Ltd
 * Copyright 2014, General Dynamics C4 Systems
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

chapter "An Initial Kernel State"

theory Init_A
imports ArchInit_A
begin

text \<open>
  This is not a specification of true kernel initialisation. This theory describes a dummy
  initial state only, to show that the invariants and refinement relation are consistent.
\<close>

arch_requalify_consts (A)
  init_irq_node_ptr
  init_arch_tcb
  init_arch_state
  init_arch_kheap

arch_requalify_facts (A)
  init_arch_kheap_def

definition init_idle_tcb :: tcb where
  "init_idle_tcb \<equiv> \<lparr>
     tcb_ctable = NullCap,
     tcb_vtable = NullCap,
     tcb_ipcframe = NullCap,
     tcb_fault_handler = NullCap,
     tcb_timeout_handler = NullCap,
     tcb_state = IdleThreadState,
     tcb_ipc_buffer = 0,
     tcb_fault = None,
     tcb_bound_notification = None,
     tcb_mcpriority = minBound,
     tcb_sched_context = Some idle_sc_ptr,
     tcb_yield_to = None,
     tcb_priority = 0,
     tcb_domain = default_domain,
     tcb_flags = {},
     tcb_arch = init_arch_tcb\<rparr>"

definition init_idle_sc :: sched_context where
  "init_idle_sc \<equiv>
     default_sched_context
       \<lparr>sc_tcb := Some idle_thread_ptr,
        sc_refills := [\<lparr>r_time = 0, r_amount = MAX_PERIOD\<rparr>,
                       \<lparr>r_time = MAX_PERIOD, r_amount = 0\<rparr>],
        sc_budget := MAX_PERIOD,
        sc_refill_max := MIN_REFILLS\<rparr>"

definition init_irq_cnodes :: kheap where
  "init_irq_cnodes \<equiv>
     \<lambda>p. if \<exists>irq::irq. init_irq_node_ptr + (ucast irq << cte_level_bits) = p
         then Some (CNode 0 (empty_cnode 0))
         else None"

(* The architecture-independent objects of the initial kernel heap. *)
definition init_gen_kheap :: kheap where
  "init_gen_kheap \<equiv>
     init_irq_cnodes(idle_thread_ptr \<mapsto> TCB init_idle_tcb,
                     idle_sc_ptr \<mapsto> SchedContext init_idle_sc 0)"

definition init_kheap :: kheap where
  "init_kheap \<equiv> init_gen_kheap ++ init_arch_kheap"

lemmas init_kheap_defs = init_kheap_def init_gen_kheap_def init_irq_cnodes_def init_idle_tcb_def
                         init_idle_sc_def init_arch_kheap_def

definition init_cdt :: cdt where
  "init_cdt \<equiv> Map.empty"

definition init_ioc :: "cslot_ptr \<Rightarrow> bool" where
  "init_ioc \<equiv>
     \<lambda>(a,b). \<exists>obj. init_kheap a = Some obj \<and> (\<exists>cap. cap_of obj b = Some cap \<and> cap \<noteq> NullCap)"

definition init_A_st :: "'z::state_ext state" where
  "init_A_st \<equiv> \<lparr>
     kheap = init_kheap,
     cdt = init_cdt,
     is_original_cap = init_ioc,
     cur_thread = idle_thread_ptr,
     idle_thread = idle_thread_ptr,
     consumed_time = 0,
     cur_time = 0,
     cur_sc = idle_sc_ptr,
     reprogram_timer = False,
     scheduler_action = resume_cur_thread,
     domain_list = (0, -1) # replicate (numDomainSchedules - 1) (0, 0),
     domain_index = 0,
     domain_start_index = 0,
     cur_domain = 0,
     domain_time = 15,
     ready_queues = const (const []),
     release_queue = [],
     machine_state = init_machine_state,
     interrupt_irq_node = \<lambda>irq. init_irq_node_ptr + (ucast irq << cte_level_bits),
     interrupt_states = \<lambda>_. IRQInactive,
     arch_state = init_arch_state,
     exst = ext_init\<rparr>"

lemma init_A_st_simps:
  "kheap init_A_st = init_kheap"
  "cdt init_A_st = init_cdt"
  "cur_thread init_A_st = idle_thread_ptr"
  "idle_thread init_A_st = idle_thread_ptr"
  "consumed_time init_A_st = 0"
  "cur_time init_A_st = 0"
  "cur_sc init_A_st = idle_sc_ptr"
  "reprogram_timer init_A_st = False"
  "scheduler_action init_A_st = resume_cur_thread"
  "domain_list init_A_st = (0, -1) # replicate (numDomainSchedules - 1) (0, 0)"
  "domain_index init_A_st = 0"
  "domain_start_index init_A_st = 0"
  "cur_domain init_A_st = 0"
  "domain_time init_A_st = 15"
  "ready_queues init_A_st = const (const [])"
  "release_queue init_A_st = []"
  "machine_state init_A_st = init_machine_state"
  "interrupt_irq_node init_A_st = (\<lambda>irq. init_irq_node_ptr + (ucast irq << cte_level_bits))"
  "interrupt_states init_A_st = (\<lambda>_. irq_state.IRQInactive)"
  "arch_state init_A_st = init_arch_state"
  "cdt_list (init_A_st :: det_state) = const []"
  "work_units_completed (init_A_st :: det_state) = 0"
  by (simp_all add: init_A_st_def ext_init_det_ext_ext_def)

end
