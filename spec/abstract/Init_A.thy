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

definition init_idle_tcb :: tcb where
  "init_idle_tcb \<equiv> \<lparr>
     tcb_ctable = NullCap,
     tcb_vtable = NullCap,
     tcb_reply = NullCap,
     tcb_caller = NullCap,
     tcb_ipcframe = NullCap,
     tcb_state = IdleThreadState,
     tcb_fault_handler = replicate word_bits False,
     tcb_ipc_buffer = 0,
     tcb_fault = None,
     tcb_bound_notification = None,
     tcb_mcpriority = minBound,
     tcb_priority = 0,
     tcb_time_slice = timeSlice,
     tcb_domain = default_domain,
     tcb_flags = {},
     tcb_arch = init_arch_tcb\<rparr>"

definition init_irq_cnodes :: kheap where
  "init_irq_cnodes \<equiv>
     \<lambda>p. if \<exists>irq::irq. init_irq_node_ptr + (ucast irq << cte_level_bits) = p
         then Some (CNode 0 (empty_cnode 0))
         else None"

(* The architecture-independent objects of the initial kernel heap. *)
definition init_gen_kheap :: kheap where
  "init_gen_kheap \<equiv> init_irq_cnodes(idle_thread_ptr \<mapsto> TCB init_idle_tcb)"

definition init_kheap :: kheap where
  "init_kheap \<equiv> init_gen_kheap ++ init_arch_kheap"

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
     scheduler_action = resume_cur_thread,
     domain_list = [(0, -1), (0, 0)],
     domain_index = 0,
     domain_start_index = 0,
     cur_domain = 0,
     domain_time = 15,
     ready_queues = const (const []),
     machine_state = init_machine_state,
     interrupt_irq_node = \<lambda>irq. init_irq_node_ptr + (ucast irq << cte_level_bits),
     interrupt_states = \<lambda>_. IRQInactive,
     arch_state = init_arch_state,
     exst = ext_init\<rparr>"

end
