(*
 * Copyright 2023, Proofcraft Pty Ltd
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
    arm_asid_table    = Map.empty,
    arm_kernel_vspace = K ArmVSpaceUserRegion,
    arm_asid_map = Map.empty,
    arm_vmid_table = Map.empty,
    arm_next_vmid = 0,
    arm_us_global_vspace = 0,
    arm_current_vcpu = None,
    arm_gicvcpu_numlistregs = 0,
    arm_current_fpu_owner = None
  \<rparr>"

definition zeroed_arch_intermediate_state :: Arch.kernel_state where
  "zeroed_arch_intermediate_state \<equiv>
     ARMKernelState Map.empty (K ArmVSpaceUserRegion)
                    Map.empty 0 0 None 0 Map.empty None"

(* the None maps are a result of unfolding zeroed_main_abstract_state *)
lemma ghost_relation_wrapper_arch_intermediate_state[Arch_assms]:
  "ghost_relation_wrapper_2 (\<lambda>_. None) (\<lambda>_. None) (\<lambda>_. None) zeroed_arch_intermediate_state"
  unfolding ghost_relation_wrapper_def ghost_relation_def zeroed_arch_intermediate_state_def
  by simp

lemma non_empty_refine_arch_state_relation[Arch_assms]:
  "(zeroed_arch_abstract_state, zeroed_arch_intermediate_state) \<in> arch_state_relation Map.empty"
  unfolding zeroed_arch_abstract_state_def zeroed_arch_intermediate_state_def arch_state_relation_def
  by (simp add: vmid_for_asid_2'_def obind_def)

lemmas Init_R_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

interpretation Init_R?: Init_R AARCH64.zeroed_arch_abstract_state
                                AARCH64.zeroed_arch_intermediate_state
proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; (fact AARCH64.Init_R_assms)?)?)
qed


section \<open>Kernel data\<close>

context Arch begin arch_global_naming

(* Global objects the formalisation cares about *)
definition init_global_refs' :: "obj_ref set" where
  "init_global_refs' \<equiv>
     mask_range idle_thread_ptr tcbBlockSizeBits \<union>
     mask_range arm_global_pt_ptr (ptBits VSRootPT_T) \<union>
     mask_range init_irq_node_ptr (LENGTH(irq_len) + cteSizeBits)"

(* Example init state range of memory for user objects. Must not include the global objects. *)
definition init_user_obj_range' :: "obj_ref set" where
  "init_user_obj_range' \<equiv>
     {pptr_base ..< pptr_base + 2 * 2 ^ pageBitsForSize ARMHugePage} - init_global_refs'"

end (* Arch *)

(* Avoid fully defining kernel_data_refs here, because the C level has additional requirements.
   Instead, provide only the necessary conditions via "specification", using the definitions above
   as witnesses. *)
qualify AARCH64 (in Arch)

specification (AARCH64.kernel_data_refs)
  init_global_refs'_kernel_data_refs:
    "AARCH64.init_global_refs' \<subseteq> AARCH64.kernel_data_refs"
  kernel_data_refs_init_user_obj_range':
    "AARCH64.kernel_data_refs \<inter> AARCH64.init_user_obj_range' = {}"
  by (rule exI[of _ "AARCH64.init_global_refs'"])
     (auto simp: AARCH64.init_user_obj_range'_def)

end_qualify

context Arch begin arch_global_naming

lemma kernel_data_refs_disj_init_user_obj_range':
  "S \<subseteq> init_user_obj_range' \<Longrightarrow> kernel_data_refs \<inter> S = {}"
  using kernel_data_refs_init_user_obj_range'
  by blast

end

end
