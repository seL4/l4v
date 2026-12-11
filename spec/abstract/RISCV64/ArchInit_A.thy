(*
 * Copyright 2023, Proofcraft Pty Ltd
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

(* Some address sufficiently aligned address for one page *)
definition riscv_global_pt_ptr :: obj_ref
  where
  "riscv_global_pt_ptr = pptr_base + 0x2000"

(* A second-level global page table. Necessary for correspondence to a C state in the end.
   It only has to exist, it does not need to be linked into the top-level table. *)
definition riscv_global_level1_pt_ptr :: obj_ref
  where
  "riscv_global_level1_pt_ptr = pptr_base + 0x3000"

(* Sufficiently aligned for irq type + cte_level_bits. irq_len can be up to 10, depending on
   platform, so we need an alignment of at least 15 bits. *)
definition init_irq_node_ptr :: obj_ref
  where
  "init_irq_node_ptr = pptr_base + 0x30000"

(* Alignment check *)
lemma is_aligned_init_irq_cte:
  "is_aligned init_irq_node_ptr (irq_len + cte_level_bits)"
  by (simp add: cte_level_bits_def init_irq_node_ptr_def pptr_base_def pptrBase_def
                canonical_bit_def irq_len_val is_aligned_def)

(* The highest user-level virtual address that is still canonical.
   It can be larger than user_vtop, which is the highest address we allow to be mapped.
   We need canonical_user, because the page tables have to have valid mappings there. *)
definition canonical_user :: "vspace_ref" where
  "canonical_user \<equiv> mask canonical_bit"

(* Kernel and ELF window are constructed so that they can be covered with one max_pt_level entry
   each. This is not the layout the real kernel uses, but we are only trying to show that
   the invariants are consistent.

   The values we pick here for the size of these regions constrain pptr_base and kernel_elf_base in
   real kernel configurations, so we pick relatively small values that are reasonable lower bounds
   for real platforms and that are still large enough to work for the examples. In particular, the
   InfoFlow example gives a constraint that the kernel window is at least large enough to contain a
   RISCVLargePage and a minimal set of other objects. This leads to picking values of:
   4M physical memory (1 << 22) and one page (1 << pageBits) for the kernel elf region. *)
definition kernel_window_bits :: nat where
  "kernel_window_bits \<equiv> 22"

definition init_vspace_uses :: "vspace_ref \<Rightarrow> riscvvspace_region_use"
  where
  "init_vspace_uses p \<equiv>
     if p \<in> {pptr_base ..< pptr_base + (1 << kernel_window_bits)} then RISCVVSpaceKernelWindow
     else if p \<in> {kernel_elf_base ..< kernel_elf_base + (1 << pageBits)} then RISCVVSpaceKernelELFWindow
     else if p \<le> canonical_user then RISCVVSpaceUserRegion
     else RISCVVSpaceInvalidRegion"

definition init_arch_state :: arch_state
  where
  "init_arch_state \<equiv> \<lparr>
     riscv_asid_table = Map.empty,
     riscv_global_pts = (\<lambda>level. if level = max_pt_level then {riscv_global_pt_ptr}
                                 else if level = max_pt_level - 1 then {riscv_global_level1_pt_ptr}
                                 else {}),
     riscv_kernel_vspace = init_vspace_uses
   \<rparr>"

definition toplevel_bits :: nat
  where
  "toplevel_bits = pt_bits_left max_pt_level"

definition elf_index :: pt_index
  where
  "elf_index = ucast (pt_index max_pt_level kernel_elf_base)"

(* {pptr_base ..< pptr_base + (1 << kernel_window_bits)} is pt index 0x100 at max_pt_level,
   {kernel_elf_base ..< kernel_elf_base + (1 << pageBits)} comes out to elf_index.
   The rest is constructed such that the translation lines up with what the invariants want. *)
definition global_pte :: "pt_index \<Rightarrow> pte"
  where
  "global_pte idx \<equiv>
     if idx = 0x100
     then PagePTE ((ucast (idx && mask (ptTranslationBits - 1)) << ptTranslationBits * size max_pt_level))
                  {Execute} vm_kernel_only
     else if idx = elf_index
     then PagePTE (ucast ((kernelELFPAddrBase && ~~mask toplevel_bits) >> pageBits)) {Execute}
                  vm_kernel_only
     else InvalidPTE"

definition init_global_pt :: kernel_object
  where
  "init_global_pt \<equiv> ArchObj $ PageTable (\<lambda>idx. if idx \<in> kernel_mapping_slots
                                                then global_pte idx
                                                else InvalidPTE)"

definition init_global_level1_pt :: kernel_object
  where
  "init_global_level1_pt \<equiv> ArchObj $ PageTable (\<lambda>_. InvalidPTE)"

(* The architecture-specific objects of the initial kernel heap *)
definition init_arch_kheap :: kheap where
  "init_arch_kheap \<equiv>
     [riscv_global_pt_ptr \<mapsto> init_global_pt,
      riscv_global_level1_pt_ptr \<mapsto> init_global_level1_pt]"

end

end
