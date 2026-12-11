(*
 * Copyright 2023, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(* Architecture-specific lemmas constraining Kernel_Config definitions *)

theory Arch_Kernel_Config_Lemmas
  imports
    Kernel_Config_Lemmas
    Platform
begin

context Arch begin global_naming X64

(* Make sure that ioapicIRQLines_def inside Arch later takes precedence over Kernel_C.ioapicIRQLines_def *)
lemmas ioapicIRQLines_def = ioapicIRQLines_def

lemma maxNumIOAPIC_not_zero:
  "(1::machine_word) \<le> of_nat Kernel_Config.maxNumIOAPIC"
  by (simp add: Kernel_Config.maxNumIOAPIC_def)


(* Root CNode size conditions *)

(* 7 = seL4_PageBits - seL4_SlotBits, but these names are not defined yet. The C code requires
   the root CNode to take up at least one page. *)
definition min_root_cnode_size :: nat where
  "min_root_cnode_size \<equiv> 7"

(* compile_assert root_cnode_size_valid in C *)
lemma CONFIG_ROOT_CNODE_SIZE_BITS_ge_page:
  "min_root_cnode_size \<le> CONFIG_ROOT_CNODE_SIZE_BITS"
  by (simp add: min_root_cnode_size_def Kernel_Config.CONFIG_ROOT_CNODE_SIZE_BITS_def)

(* The initial caps fit into the minimum initial CNode size *)
lemma seL4_NumInitialCaps_le_page:
  "seL4_NumInitialCaps \<le> 2 ^ min_root_cnode_size"
  by (simp add: seL4_NumInitialCaps_def min_root_cnode_size_def)

lemma seL4_NumInitialCaps_le_root_cnode_size:
  "seL4_NumInitialCaps \<le> 2 ^ CONFIG_ROOT_CNODE_SIZE_BITS"
  by (rule order_trans, rule seL4_NumInitialCaps_le_page)
     (simp add: CONFIG_ROOT_CNODE_SIZE_BITS_ge_page)

end

end
