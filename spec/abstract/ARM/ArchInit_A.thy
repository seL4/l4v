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

(* picked such that init_objs_base \<ge> kernel_base for all platforms, with sufficient alignment
   for ARMSection *)
definition
  init_objs_base :: machine_word where
  "init_objs_base = 0xf0000000"

definition
  idle_thread_ptr :: vspace_ref where
  "idle_thread_ptr = init_objs_base + 0x1000"

definition
  init_tcb_ptr :: word32 where
  "init_tcb_ptr = init_objs_base + 0x2000"

definition
  init_irq_node_ptr :: word32 where
  "init_irq_node_ptr = init_objs_base + 0x8000"

(* It is easy to remove a memory slot here, but once if we want to reserve other slots of memory, we have to do the proof of disjoint for example state again.
   Comment is left here so that next time we need 4k memory, we don't need to fix example state and can simply change its name. *)
definition
  init_globals_frame :: word32 where
  "init_globals_frame = init_objs_base + 0x5000"

definition
  init_global_pd :: word32 where
  "init_global_pd = init_objs_base + 0x60000"

(* A global page table (second level). Necessary for correspondence to a C state in the end.
   It only has to exist, it does not need to be linked into the global page directory. *)
definition init_global_pt :: word32 where
  "init_global_pt = init_objs_base + 0x6000"

definition
  "init_arch_state \<equiv> \<lparr>
    arm_asid_table = Map.empty,
    arm_hwasid_table = Map.empty,
    arm_next_asid = hw_asid_min,
    arm_asid_map = Map.empty,
    arm_global_pd = init_global_pd,
    arm_global_pts = [init_global_pt],
    arm_kernel_vspace = \<lambda>ref.
      if ref \<in> {init_objs_base .. init_objs_base + mask 20}
      then ArmVSpaceKernelWindow
      else ArmVSpaceInvalidRegion
  \<rparr>"

definition
  [simp]:
  "global_pd \<equiv> (\<lambda>_. InvalidPDE)(ucast (init_objs_base >> 20) :=
                                  SectionPDE (addrFromPPtr init_objs_base) {} 0 {})"

(* The architecture-specific objects of the initial kernel heap *)
definition init_arch_kheap :: kheap where
  "init_arch_kheap \<equiv>
     [init_globals_frame \<mapsto> ArchObj (DataPage False ARMSmallPage),
      init_global_pd \<mapsto> ArchObj (PageDirectory global_pd),
      init_global_pt \<mapsto> ArchObj (PageTable (\<lambda>_. InvalidPTE))]"

end

arch_requalify_consts (A) idle_thread_ptr

end
