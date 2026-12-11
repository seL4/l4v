(*
 * Copyright 2022, Proofcraft Pty Ltd
 * Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

chapter "Architecture-specific Initial Kernel State"

theory ArchInit_A
imports
  Retype_A
  "Lib.SplitRule"
begin

context Arch begin arch_global_naming (A)

text \<open>
  This is not a specification of true kernel initialisation. This theory describes a dummy
  initial state only, to show that the invariants and refinement relation are consistent.
\<close>

(* Some address sufficiently aligned for two pages *)
definition arm_global_pt_ptr :: obj_ref where
  "arm_global_pt_ptr = kernel_elf_base + 0x4000"

(* Sufficiently aligned for irq type + cte_level_bits *)
definition init_irq_node_ptr :: obj_ref where
  "init_irq_node_ptr = kernel_elf_base + 0xc000"

(* The highest user-virtual address that is still canonical.
   It can be larger than user_vtop, which is the highest address we allow to be mapped.
   For AArch64-hyp, user-virtual addresses are IPAs and since there is no sign extension,
   the value is the top of the entire IPA address space. *)
definition canonical_user :: "vspace_ref" where
  "canonical_user \<equiv> mask ipa_size"

(* This is not the layout the real kernel uses, but we are only trying to show that
   the invariants are consistent. These apply to the mappings of the (separate) kernel-level
   page table in hyp mode, not the user-level page tables, which have no kernel mappings. *)
definition init_vspace_uses :: "vspace_ref \<Rightarrow> arm_vspace_region_use" where
  "init_vspace_uses p \<equiv>
     if p \<in> {pptr_base ..< pptrTop} then ArmVSpaceKernelWindow
     else if p \<in> {kernel_elf_base ..< kdev_base} then ArmVSpaceKernelELFWindow
     else ArmVSpaceInvalidRegion"


definition init_arch_state :: arch_state where
  "init_arch_state \<equiv> \<lparr>
     arm_asid_table = Map.empty,
     arm_kernel_vspace = init_vspace_uses,
     arm_asid_map = Map.empty,
     arm_vmid_table = Map.empty,
     arm_next_vmid = vmid_min,
     arm_us_global_vspace = arm_global_pt_ptr,
     arm_current_vcpu = None,
     arm_gicvcpu_numlistregs = 4, \<comment> \<open>a concrete value small enough for GICv2 and GICv3\<close>
     arm_current_fpu_owner = None
   \<rparr>"


(* The user-level global table in hyp mode is entirely empty.
   Kernel-level mappings are in a separate kernel page table, which is not modeled here. *)
definition global_pt_obj :: arch_kernel_obj where
  "global_pt_obj \<equiv> PageTable (VSRootPT (\<lambda>_. InvalidPTE))"

(* The architecture-specific objects of the initial kernel heap *)
definition init_arch_kheap :: kheap where
  "init_arch_kheap \<equiv> [arm_global_pt_ptr \<mapsto> ArchObj global_pt_obj]"

end

end
