(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

theory ArchInit_R
imports
  Init_R
begin

section \<open>Kernel data\<close>

context Arch begin arch_global_naming

(* Global objects the formalisation cares about *)
definition init_global_refs' :: "obj_ref set" where
  "init_global_refs' \<equiv>
     mask_range idle_thread_ptr tcbBlockSizeBits \<union>
     mask_range us_global_pd_ptr pdBits \<union>
     mask_range init_irq_node_ptr (LENGTH(irq_len) + cteSizeBits)"

(* Memory for the global variables of the C kernel. These have no counterpart in the design spec.
   The region is outside the range for user objects below. *)
definition init_kernel_globals_ptr :: obj_ref where
  "init_kernel_globals_ptr = kernel_base + 0x8000000"

definition init_kernel_globals_bits :: nat where
  "init_kernel_globals_bits \<equiv> 26"

(* Example init state range of memory for user objects. Must not include the global objects. *)
definition init_user_obj_range' :: "obj_ref set" where
  "init_user_obj_range' \<equiv>
     {kernel_base .. kernel_base + mask (pageBitsForSize ARMSection)} - init_global_refs'"

lemma init_kernel_globals_user_obj_range':
  "mask_range init_kernel_globals_ptr init_kernel_globals_bits \<inter> init_user_obj_range' = {}"
  apply (clarsimp simp: init_user_obj_range'_def init_kernel_globals_ptr_def
                        init_kernel_globals_bits_def kernel_base_def pptrBase_def
                        mask_def disjoint_iff)
  apply unat_arith
  done

end (* Arch *)

(* Avoid fully defining kernel_data_refs here, because the C level has additional requirements.
   Instead, provide only the necessary conditions via "specification", using the definitions above
   as witnesses. *)
qualify ARM_HYP (in Arch)

specification (ARM_HYP.kernel_data_refs)
  init_global_refs'_kernel_data_refs:
    "ARM_HYP.init_global_refs' \<subseteq> ARM_HYP.kernel_data_refs"
  kernel_data_refs_init_user_obj_range':
    "ARM_HYP.kernel_data_refs \<inter> ARM_HYP.init_user_obj_range' = {}"
  init_kernel_globals_kernel_data_refs:
    "mask_range ARM_HYP.init_kernel_globals_ptr ARM_HYP.init_kernel_globals_bits
     \<subseteq> ARM_HYP.kernel_data_refs"
  using ARM_HYP.init_kernel_globals_user_obj_range'
  by (intro exI[of _ "ARM_HYP.init_global_refs' \<union>
                      mask_range ARM_HYP.init_kernel_globals_ptr
                                 ARM_HYP.init_kernel_globals_bits"])
     (auto simp: ARM_HYP.init_user_obj_range'_def)

end_qualify

context Arch begin arch_global_naming

lemma kernel_data_refs_disj_init_user_obj_range':
  "S \<subseteq> init_user_obj_range' \<Longrightarrow> kernel_data_refs \<inter> S = {}"
  using kernel_data_refs_init_user_obj_range'
  by blast

end


section \<open>Initial state\<close>

context Arch begin arch_global_naming

definition init_global_pd_slot :: "pd_index \<Rightarrow> obj_ref" where
  "init_global_pd_slot idx \<equiv> us_global_pd_ptr + (ucast idx << pdeBits)"

definition init_arch_objs_H :: "obj_ref \<rightharpoonup> kernel_object" where
  "init_arch_objs_H \<equiv>
     \<lambda>p. if p \<in> range init_global_pd_slot then Some (KOArch (KOPDE InvalidPDE)) else None"

definition init_user_pages_H :: "obj_ref \<rightharpoonup> vmpage_size" where
  "init_user_pages_H \<equiv> Map.empty"

definition init_arch_tcb_H :: arch_tcb where
  "init_arch_tcb_H \<equiv> atcbContextSet empty_context newArchTCB"

definition init_arch_state_H :: Arch.kernel_state where
  "init_arch_state_H \<equiv>
     ARMKernelState
       Map.empty                                 \<comment> \<open>armKSASIDTable\<close>
       Map.empty                                 \<comment> \<open>armKSHWASIDTable\<close>
       hwASIDMin                                 \<comment> \<open>armKSNextASID\<close>
       Map.empty                                 \<comment> \<open>armKSASIDMap\<close>
       None                                      \<comment> \<open>armHSCurVCPU\<close>
       (arm_gicvcpu_numlistregs init_arch_state) \<comment> \<open>armKSGICVCPUNumListRegs\<close>
       us_global_pd_ptr                          \<comment> \<open>armUSGlobalPD\<close>
       (arm_kernel_vspace init_arch_state)       \<comment> \<open>armKSKernelVSpace\<close>"

end (* Arch *)

interpretation Init_R?: Init_R ARM_HYP.init_arch_objs_H ARM_HYP.init_user_pages_H
                               ARM_HYP.init_arch_tcb_H ARM_HYP.init_arch_state_H .

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Init_R_2 locale *)

lemmas [Arch_assms] = init_arch_kheap_ArchObj init_kheap_0

lemma init_irq_node_ptr_aligned[Arch_assms]:
  "is_aligned init_irq_node_ptr (size (0::irq) + cteSizeBits)"
  using is_aligned_init_irq_node_ptr
  by (simp add: cteSizeBits_cte_level_bits word_size add.commute)

lemma us_global_pd_ptr_aligned:
  "is_aligned us_global_pd_ptr pdBits"
  using init_kheap_aligned[of us_global_pd_ptr us_global_pd]
  by (simp add: init_kheap_defs)

lemma init_arch_objs_H_slot:
  "init_arch_objs_H (init_global_pd_slot idx) = Some (KOArch (KOPDE InvalidPDE))"
  by (simp add: init_arch_objs_H_def)

lemma dom_init_arch_objs_H:
  "dom init_arch_objs_H = range init_global_pd_slot"
  by (auto simp: init_arch_objs_H_def split: if_splits)

lemma init_global_pde_relation:
  "pde_relation idx us_global_pd (KOArch (KOPDE InvalidPDE))"
  by (simp add: pde_relation_def pde_relation_aligned_def)

lemma init_global_pd_cuts:
  "obj_relation_cuts us_global_pd us_global_pd_ptr =
   (\<lambda>idx. (init_global_pd_slot idx, pde_relation idx)) ` UNIV"
  by (simp add: init_global_pd_slot_def)

lemma init_arch_pspace_relation[Arch_assms]:
  "pspace_relation init_arch_kheap init_arch_objs_H"
  by (auto simp: init_arch_kheap_def pspace_relation_def pspace_dom_def dom_init_arch_objs_H
                 init_global_pd_cuts init_arch_objs_H_slot init_global_pde_relation image_image
           simp del: obj_relation_cuts.simps us_global_pd_def)

lemma init_arch_objs_H_type[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> (\<exists>ako. ko = KOArch ako) \<or> ko = KOUserData"
  by (auto simp: init_arch_objs_H_def split: if_split_asm)

lemma init_arch_tcb_relation[Arch_assms]:
  "arch_tcb_relation init_arch_tcb init_arch_tcb_H"
  by (simp add: arch_tcb_relation_def init_arch_tcb_H_def atcbContextSet_def init_arch_tcb_def
                newArchTCB_def)

lemma init_arch_state_relation[Arch_assms]:
  "(init_arch_state, init_arch_state_H) \<in> arch_state_relation (aobjs_of' init_H_st)"
  by (simp add: arch_state_relation_def init_arch_state_def init_arch_state_H_def
                hw_asid_min_def hwASIDMin_def comp_def)

lemmas Init_R_2_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

interpretation Init_R_2?: Init_R_2 ARM_HYP.init_arch_objs_H ARM_HYP.init_user_pages_H
                                   ARM_HYP.init_arch_tcb_H ARM_HYP.init_arch_state_H
proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; (fact ARM_HYP.Init_R_2_assms)?)?)
qed

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Init_R_3 locale *)

lemma init_arch_objs_H_valid[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> valid_obj' ko init_H_st"
  by (auto simp: init_arch_objs_H_def valid_obj'_def split: if_split_asm)

lemma init_arch_objs_H_not_live[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> \<not> live' ko"
  by (auto simp: init_arch_objs_H_def live'_def arch_live'_def hyp_live'_def split: if_split_asm)

lemma init_arch_objs_H_hyp_refs[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> hyp_refs_of' ko = {}"
  by (auto simp: init_arch_objs_H_def split: if_split_asm)

lemma atcbVCPUPtr_init_arch_tcb_H:
  "atcbVCPUPtr init_arch_tcb_H = None"
  by (simp add: init_arch_tcb_H_def newArchTCB_def atcbContextSet_def)

lemma init_arch_tcb_H_valid[Arch_assms]:
  "valid_arch_tcb' init_arch_tcb_H init_H_st"
  by (simp add: valid_arch_tcb'_def atcbVCPUPtr_init_arch_tcb_H)

lemma init_idle_tcb_H_not_hyp_live[Arch_assms]:
  "\<not> hyp_live' (KOTCB init_idle_tcb_H)"
  by (simp add: hyp_live'_def init_idle_tcb_H_def atcbVCPUPtr_init_arch_tcb_H)

lemma init_arch_tcb_H_hyp_refs[Arch_assms]:
  "tcb_hyp_refs' init_arch_tcb_H = {}"
  by (simp add: tcb_hyp_refs'_def atcbVCPUPtr_init_arch_tcb_H)

lemma init_pspace_H_KOArch:
  "init_pspace_H p = Some (KOArch ako) \<Longrightarrow> ako = KOPDE InvalidPDE"
  by (drule init_pspace_H_cases)
     (auto simp: init_arch_objs_H_def split: if_split_asm)

lemma init_valid_pde_mappings':
  "valid_pde_mappings' init_H_st"
  by (clarsimp simp: valid_pde_mappings'_def obj_at'_def ksPSpace_init_H_st valid_pde_mapping'_def
               dest!: init_pspace_H_KOArch)

lemma init_arch_state_H_simps[simp]:
  "armKSASIDTable init_arch_state_H = Map.empty"
  "armKSHWASIDTable init_arch_state_H = Map.empty"
  "armKSNextASID init_arch_state_H = hwASIDMin"
  "armKSASIDMap init_arch_state_H = Map.empty"
  "armHSCurVCPU init_arch_state_H = None"
  "armKSGICVCPUNumListRegs init_arch_state_H = arm_gicvcpu_numlistregs init_arch_state"
  "armUSGlobalPD init_arch_state_H = us_global_pd_ptr"
  "armKSKernelVSpace init_arch_state_H = arm_kernel_vspace init_arch_state"
  by (simp_all add: init_arch_state_H_def)

lemma init_gicvcpu_numlistregs_le:
  "arm_gicvcpu_numlistregs init_arch_state \<le> max_armKSGICVCPUNumListRegs"
  by (simp add: init_arch_state_def max_armKSGICVCPUNumListRegs_def)

lemma init_valid_arch_state'[Arch_assms]:
  "valid_arch_state' init_H_st"
  by (simp add: valid_arch_state'_def init_valid_pde_mappings' init_gicvcpu_numlistregs_le
                valid_asid_table'_def is_inv_def valid_asid_map'_def)

lemma init_pspace_canonical'[Arch_assms]:
  "pspace_canonical' init_H_st"
  by simp

lemma init_pspace_in_kernel_mappings'[Arch_assms]:
  "pspace_in_kernel_mappings' init_H_st"
  by simp

lemma init_H_st_global_refs'[Arch_assms]:
  "global_refs' init_H_st \<subseteq> kernel_data_refs"
  apply (rule order_trans[OF _ init_global_refs'_kernel_data_refs])
  apply (insert init_idle_thread_range init_irq_node_slot_range
                is_aligned_no_overflow_mask[OF us_global_pd_ptr_aligned])
  apply (auto simp: global_refs'_def init_global_refs'_def word_size cteSizeBits_def shiftl_t2n)
  done

lemma init_underlying_memory[Arch_assms]:
  "underlying_memory init_machine_state p = 0"
  by (simp add: init_machine_state_def init_underlying_memory_def)

lemma init_H_st_vs_valid_duplicates'[Arch_assms]:
  "vs_valid_duplicates' (ksPSpace init_H_st)"
  by (auto simp: vs_valid_duplicates'_def ksPSpace_init_H_st isSuperSection_def
           dest!: init_pspace_H_KOArch
           split: option.split kernel_object.split arch_kernel_object.split)

lemma init_ghost_relation[Arch_assms]:
  "ghost_relation_wrapper_2 init_kheap init_user_pages_H init_cnodes_H init_arch_state_H"
  unfolding ghost_relation_wrapper_def ghost_relation_def init_user_pages_H_def init_cnodes_H_def
  by (auto simp: init_kheap_irq_node cteSizeBits_cte_level_bits well_formed_cnode_n_def
                 empty_cnode_def dom_def init_arch_kheap_def
           dest!: init_kheap_cases
           split: if_split_asm)

lemmas Init_R_3_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

interpretation Init_R_3?: Init_R_3 ARM_HYP.init_arch_objs_H ARM_HYP.init_user_pages_H
                                   ARM_HYP.init_arch_tcb_H ARM_HYP.init_arch_state_H
proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; (fact ARM_HYP.Init_R_3_assms)?)?)
qed

end
