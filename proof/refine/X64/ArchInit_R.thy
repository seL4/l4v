(*
 * Copyright 2021, Data61, CSIRO (ABN 41 687 119 230)
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

theory ArchInit_R
imports
  Init_R
begin

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Init_R locale *)

definition zeroed_arch_abstract_state :: arch_state where
  "zeroed_arch_abstract_state \<equiv> \<lparr>
    x64_asid_table         = Map.empty,
    x64_global_pml4        = 0,
    x64_kernel_vspace      = K X64VSpaceUserRegion,
    x64_global_pts         = [],
    x64_global_pdpts       = [],
    x64_global_pds         = [],
    x64_current_cr3        = cr3 0 0 ,
    x64_allocated_io_ports = \<bottom>,
    x64_num_ioapics        = 0,
    x64_ioapic_nirqs       = K 0,
    x64_irq_state          = K IRQFree,
    x64_current_fpu_owner = None\<rparr>"

definition zeroed_arch_intermediate_state :: Arch.kernel_state where
  "zeroed_arch_intermediate_state \<equiv>
     X64KernelState Map.empty 0 [] [] [] (CR3 0 0)
                    (K X64VSpaceUserRegion) \<bottom> 0 (K 0) (K X64IRQFree) None"

(* the None maps are a result of unfolding zeroed_main_abstract_state *)
lemma ghost_relation_wrapper_arch_intermediate_state[Arch_assms]:
  "ghost_relation_wrapper_2 (\<lambda>_. None) (\<lambda>_. None) (\<lambda>_. None) zeroed_arch_intermediate_state"
  unfolding ghost_relation_wrapper_def ghost_relation_def zeroed_arch_intermediate_state_def
  by simp

lemma non_empty_refine_arch_state_relation[Arch_assms]:
  "(zeroed_arch_abstract_state, zeroed_arch_intermediate_state) \<in> arch_state_relation Map.empty"
  unfolding zeroed_arch_abstract_state_def zeroed_arch_intermediate_state_def arch_state_relation_def
  by (simp add: cr3_relation_def x64_irq_relation_def comp_def)

lemmas Init_R_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

interpretation Init_R?: Init_R X64.zeroed_arch_abstract_state
                                X64.zeroed_arch_intermediate_state
proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; (fact X64.Init_R_assms)?)?)
qed


section \<open>Kernel data\<close>

context Arch begin arch_global_naming

(* Global objects the formalisation cares about *)
definition init_global_refs' :: "obj_ref set" where
  "init_global_refs' \<equiv>
     mask_range idle_thread_ptr tcbBlockSizeBits \<union>
     mask_range init_global_pml4 pml4Bits \<union>
     mask_range init_global_pdpt pdptBits \<union> mask_range init_global_pd pdBits \<union>
     mask_range init_irq_node_ptr (LENGTH(irq_len) + cteSizeBits)"

(* Example init state range of memory for user objects. Must not include the global objects. *)
definition init_user_obj_range' :: "obj_ref set" where
  "init_user_obj_range' \<equiv>
     {pptr_base ..< pptr_base + (1 << pdpt_shift_bits)} - init_global_refs'"

end (* Arch *)

(* Avoid fully defining kernel_data_refs here, because the C level has additional requirements.
   Instead, provide only the necessary conditions via "specification", using the definitions above
   as witnesses. *)
qualify X64 (in Arch)

specification (X64.kernel_data_refs)
  init_global_refs'_kernel_data_refs:
    "X64.init_global_refs' \<subseteq> X64.kernel_data_refs"
  kernel_data_refs_init_user_obj_range':
    "X64.kernel_data_refs \<inter> X64.init_user_obj_range' = {}"
  by (rule exI[of _ "X64.init_global_refs'"])
     (auto simp: X64.init_user_obj_range'_def)

end_qualify

context Arch begin arch_global_naming

lemma kernel_data_refs_disj_init_user_obj_range':
  "S \<subseteq> init_user_obj_range' \<Longrightarrow> kernel_data_refs \<inter> S = {}"
  using kernel_data_refs_init_user_obj_range'
  by blast

end

end
