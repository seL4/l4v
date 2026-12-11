(*
 * Copyright 2014, General Dynamics C4 Systems
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(*
Dummy initial kernel state. Real kernel boot up is more complex.
*)

chapter "Architecture-specific Initial Kernel State"

theory ArchInit_A
imports Retype_A
begin

context Arch begin arch_global_naming (A)

text \<open>
  This is not a specification of true kernel
  initialisation. This theory describes a dummy initial state only, to
  show that the invariants and refinement relation are consistent.
\<close>

definition
  idle_thread_ptr :: word32 where
  "idle_thread_ptr = kernel_base + 0x1000"

definition
  init_tcb_ptr :: word32 where
  "init_tcb_ptr = kernel_base + 0x2000"

definition
  init_irq_node_ptr :: word32 where
  "init_irq_node_ptr = kernel_base + 0x8000"

definition
  init_globals_frame :: word32 where
  "init_globals_frame = kernel_base + 0x5000"

definition
  "us_global_pd_ptr = kernel_base + 0x60000"

definition
  "init_arch_state \<equiv> \<lparr>
    arm_asid_table = Map.empty,
    arm_hwasid_table = Map.empty,
    arm_next_asid = hw_asid_min,
    arm_asid_map = Map.empty,
    arm_current_vcpu = None,
    arm_gicvcpu_numlistregs = 4, \<comment> \<open>a concrete value small enough for GICv2 and GICv3\<close>
    arm_kernel_vspace = (\<lambda>ref.
      if ref \<in> {kernel_base .. kernel_base + mask 20}
      then ArmVSpaceKernelWindow
      else ArmVSpaceInvalidRegion),
    arm_us_global_pd = us_global_pd_ptr
  \<rparr>"

definition [simp]: "us_global_pd \<equiv> ArchObj (PageDirectory (\<lambda>_. InvalidPDE))"

(* The architecture-specific objects of the initial kernel heap *)
definition init_arch_kheap :: kheap where
  "init_arch_kheap \<equiv> [us_global_pd_ptr \<mapsto> us_global_pd]"

end

arch_requalify_consts (A) idle_thread_ptr

end
