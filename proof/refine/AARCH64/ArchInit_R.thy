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
     mask_range arm_global_pt_ptr (ptBits VSRootPT_T) \<union>
     mask_range init_irq_node_ptr (LENGTH(irq_len) + cteSizeBits)"

(* Memory for the global variables of the C kernel. These have no counterpart in the design spec.
   The region is outside the range for user objects below. *)
definition init_kernel_globals_ptr :: obj_ref where
  "init_kernel_globals_ptr = pptr_base + 0x100000000"

definition init_kernel_globals_bits :: nat where
  "init_kernel_globals_bits \<equiv> 28"

(* Example init state range of memory for user objects. Must not include the global objects. *)
definition init_user_obj_range' :: "obj_ref set" where
  "init_user_obj_range' \<equiv>
     {pptr_base ..< pptr_base + 2 * 2 ^ pageBitsForSize ARMHugePage} - init_global_refs'"

lemma init_kernel_globals_user_obj_range':
  "mask_range init_kernel_globals_ptr init_kernel_globals_bits \<inter> init_user_obj_range' = {}"
  apply (clarsimp simp: init_user_obj_range'_def init_kernel_globals_ptr_def
                        init_kernel_globals_bits_def pptr_base_def pptrBase_def bit_simps
                        mask_def disjoint_iff)
  apply unat_arith
  done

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
  init_kernel_globals_kernel_data_refs:
    "mask_range AARCH64.init_kernel_globals_ptr AARCH64.init_kernel_globals_bits
     \<subseteq> AARCH64.kernel_data_refs"
  using AARCH64.init_kernel_globals_user_obj_range'
  by (intro exI[of _ "AARCH64.init_global_refs' \<union>
                      mask_range AARCH64.init_kernel_globals_ptr
                                 AARCH64.init_kernel_globals_bits"])
     (auto simp: AARCH64.init_user_obj_range'_def)

end_qualify

context Arch begin arch_global_naming

lemma kernel_data_refs_disj_init_user_obj_range':
  "S \<subseteq> init_user_obj_range' \<Longrightarrow> kernel_data_refs \<inter> S = {}"
  using kernel_data_refs_init_user_obj_range'
  by blast

end


section \<open>Initial state\<close>

context Arch begin arch_global_naming

(* The root table size is config-dependent. Use machine_word as index, as in obj_relation_cuts. *)
definition init_global_pt_slot :: "machine_word \<Rightarrow> obj_ref" where
  "init_global_pt_slot idx \<equiv> arm_global_pt_ptr + (idx << pteBits)"

definition init_arch_objs_H :: "obj_ref \<rightharpoonup> kernel_object" where
  "init_arch_objs_H \<equiv>
     \<lambda>p. if p \<in> init_global_pt_slot ` {0 .. mask (ptTranslationBits VSRootPT_T)}
         then Some (KOArch (KOPTE InvalidPTE))
         else None"

definition init_user_pages_H :: "obj_ref \<rightharpoonup> vmpage_size" where
  "init_user_pages_H \<equiv> Map.empty"

definition init_arch_tcb_H :: arch_tcb where
  "init_arch_tcb_H \<equiv> atcbContextSet empty_context newArchTCB"

definition init_arch_state_H :: Arch.kernel_state where
  "init_arch_state_H \<equiv>
     ARMKernelState
       Map.empty                                 \<comment> \<open>armKSASIDTable\<close>
       init_vspace_uses                          \<comment> \<open>armKSKernelVSpace\<close>
       Map.empty                                 \<comment> \<open>armKSVMIDTable\<close>
       vmid_min                                  \<comment> \<open>armKSNextVMID\<close>
       arm_global_pt_ptr                         \<comment> \<open>armKSGlobalUserVSpace\<close>
       None                                      \<comment> \<open>armHSCurVCPU\<close>
       (arm_gicvcpu_numlistregs init_arch_state) \<comment> \<open>armKSGICVCPUNumListRegs\<close>
       [arm_global_pt_ptr \<mapsto> VSRootPT_T]          \<comment> \<open>gsPTTypes\<close>
       None                                      \<comment> \<open>armKSCurFPUOwner\<close>"

end (* Arch *)

interpretation Init_R?: Init_R AARCH64.init_arch_objs_H AARCH64.init_user_pages_H
                               AARCH64.init_arch_tcb_H AARCH64.init_arch_state_H .

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Init_R_2 locale *)

lemmas [Arch_assms] = init_arch_kheap_ArchObj init_kheap_0

lemma init_irq_node_ptr_aligned[Arch_assms]:
  "is_aligned init_irq_node_ptr (size (0::irq) + cteSizeBits)"
  using is_aligned_init_irq_node_ptr
  by (simp add: irq_node_bits_def cteSizeBits_cte_level_bits word_size
                add.commute[of cte_level_bits])

lemma init_arch_objs_H_slot:
  "idx \<le> mask (ptTranslationBits VSRootPT_T) \<Longrightarrow>
   init_arch_objs_H (init_global_pt_slot idx) = Some (KOArch (KOPTE InvalidPTE))"
  by (simp add: init_arch_objs_H_def)

lemma dom_init_arch_objs_H:
  "dom init_arch_objs_H = init_global_pt_slot ` {0 .. mask (ptTranslationBits VSRootPT_T)}"
  by (auto simp: init_arch_objs_H_def split: if_splits)

lemma init_global_pte_relation:
  "pte_relation idx (ArchObj global_pt_obj) (KOArch (KOPTE InvalidPTE))"
  by (simp add: pte_relation_def global_pt_obj_def)

lemma init_global_pt_cuts:
  "aobj_relation_cuts global_pt_obj arm_global_pt_ptr =
   (\<lambda>idx. (init_global_pt_slot idx, pte_relation idx)) ` {0 .. mask (ptTranslationBits VSRootPT_T)}"
  by (simp add: global_pt_obj_def init_global_pt_slot_def)

lemma init_arch_pspace_relation[Arch_assms]:
  "pspace_relation init_arch_kheap init_arch_objs_H"
  by (auto simp: init_arch_kheap_def pspace_relation_def pspace_dom_def dom_init_arch_objs_H
                 init_global_pt_cuts init_arch_objs_H_slot init_global_pte_relation image_image)

lemma init_arch_objs_H_type[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> (\<exists>ako. ko = KOArch ako) \<or> ko = KOUserData"
  by (auto simp: init_arch_objs_H_def split: if_split_asm)

lemma init_arch_tcb_relation[Arch_assms]:
  "arch_tcb_relation init_arch_tcb init_arch_tcb_H"
  by (simp add: arch_tcb_relation_def init_arch_tcb_H_def atcbContextSet_def init_arch_tcb_def)

lemma init_arch_state_relation[Arch_assms]:
  "(init_arch_state, init_arch_state_H) \<in> arch_state_relation (aobjs_of' init_H_st)"
  by (simp add: arch_state_relation_def init_arch_state_def init_arch_state_H_def fun_eq_iff
                vmid_for_asid_2'_def obind_def)

lemmas Init_R_2_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

interpretation Init_R_2?: Init_R_2 AARCH64.init_arch_objs_H AARCH64.init_user_pages_H
                                   AARCH64.init_arch_tcb_H AARCH64.init_arch_state_H
proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; (fact AARCH64.Init_R_2_assms)?)?)
qed

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Init_R_3 locale *)

lemma init_arch_state_H_simps[simp]:
  "armKSASIDTable init_arch_state_H = Map.empty"
  "armKSKernelVSpace init_arch_state_H = init_vspace_uses"
  "armKSVMIDTable init_arch_state_H = Map.empty"
  "armKSNextVMID init_arch_state_H = vmid_min"
  "armKSGlobalUserVSpace init_arch_state_H = arm_global_pt_ptr"
  "armHSCurVCPU init_arch_state_H = None"
  "armKSGICVCPUNumListRegs init_arch_state_H = arm_gicvcpu_numlistregs init_arch_state"
  "gsPTTypes init_arch_state_H = [arm_global_pt_ptr \<mapsto> VSRootPT_T]"
  "armKSCurFPUOwner init_arch_state_H = None"
  by (simp_all add: init_arch_state_H_def)

lemma init_arch_objs_H_valid[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> valid_obj' ko init_H_st"
  by (auto simp: init_arch_objs_H_def valid_obj'_def ppn_bounded_def split: if_split_asm)

lemma init_arch_objs_H_not_live[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> \<not> live' ko"
  by (auto simp: init_arch_objs_H_def live'_def arch_live'_def hyp_live'_def split: if_split_asm)

lemma init_arch_objs_H_hyp_refs[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> hyp_refs_of' ko = {}"
  by (auto simp: init_arch_objs_H_def split: if_split_asm)

lemma atcbVCPUPtr_init_arch_tcb_H:
  "atcbVCPUPtr init_arch_tcb_H = None"
  by (simp add: init_arch_tcb_H_def atcbContextSet_def)

lemma init_arch_tcb_H_valid[Arch_assms]:
  "valid_arch_tcb' init_arch_tcb_H init_H_st"
  by (simp add: valid_arch_tcb'_def atcbVCPUPtr_init_arch_tcb_H)

lemma init_idle_tcb_H_not_hyp_live[Arch_assms]:
  "\<not> hyp_live' (KOTCB init_idle_tcb_H)"
  by (simp add: hyp_live'_def init_idle_tcb_H_def atcbVCPUPtr_init_arch_tcb_H)

lemma init_arch_tcb_H_hyp_refs[Arch_assms]:
  "tcb_hyp_refs' init_arch_tcb_H = {}"
  by (simp add: tcb_hyp_refs'_def atcbVCPUPtr_init_arch_tcb_H)

lemma init_gicvcpu_numlistregs_le:
  "arm_gicvcpu_numlistregs init_arch_state \<le> max_armKSGICVCPUNumListRegs"
  by (simp add: init_arch_state_def max_armKSGICVCPUNumListRegs_def)

lemma init_valid_arch_state'[Arch_assms]:
  "valid_arch_state' init_H_st"
  by (simp add: valid_arch_state'_def valid_asid_table'_def init_gicvcpu_numlistregs_le
                kernel_elf_window_range_addrFromKPPtr_canonical arm_global_pt_ptr_kernel_elf_window)

(* Cross over from abstract init state: all objects of the initial state are in the ELF window. *)
lemma init_pspace_H_kernel_elf_window:
  "init_pspace_H p = Some ko' \<Longrightarrow> p \<in> kernel_elf_window_range"
  apply (drule pspace_relation_mask_range[OF init_pspace_relation, rotated])
   apply (erule init_kheap_aligned)
  apply clarsimp
  apply (drule init_kheap_obj_addrs_kernel_elf_window)
  apply (auto simp: kernel_elf_window_init_st add_mask_fold)
  done

lemma init_pspace_canonical'[Arch_assms]:
  "pspace_canonical' init_H_st"
  by (auto simp: pspace_canonical'_def ksPSpace_init_H_st
           dest!: init_pspace_H_kernel_elf_window
           intro: kernel_window_ranges_canonical)

lemma init_pspace_in_kernel_mappings'[Arch_assms]:
  "pspace_in_kernel_mappings' init_H_st"
  by simp

lemma init_H_st_global_refs'[Arch_assms]:
  "global_refs' init_H_st \<subseteq> kernel_data_refs"
  apply (rule order_trans[OF _ init_global_refs'_kernel_data_refs])
  apply (prop_tac "table_refs' arm_global_pt_ptr \<subseteq>
                   mask_range arm_global_pt_ptr (ptBits VSRootPT_T)")
   apply (simp only: table_refs'_def)
   apply (intro image_subsetI is_aligned_add_mask_range)
    apply simp
   apply simp
   apply (erule le_mask_shiftl_le_mask[rotated])
   apply (simp add: pt_bits_def table_size_def)
  apply (insert init_idle_thread_range init_irq_node_slot_range)
  apply (auto simp: global_refs'_def init_global_refs'_def word_size)
  done

lemma init_underlying_memory[Arch_assms]:
  "underlying_memory init_machine_state p = 0"
  by (simp add: init_machine_state_def init_underlying_memory_def)

lemma init_H_st_vs_valid_duplicates'[Arch_assms]:
  "vs_valid_duplicates' (ksPSpace init_H_st)"
  by simp

lemma init_ghost_relation[Arch_assms]:
  "ghost_relation_wrapper_2 init_kheap init_user_pages_H init_cnodes_H init_arch_state_H"
  unfolding ghost_relation_wrapper_def ghost_relation_def init_user_pages_H_def init_cnodes_H_def
  by (auto simp: init_kheap_irq_node cteSizeBits_cte_level_bits well_formed_cnode_n_def
                 empty_cnode_def dom_def init_arch_kheap_def init_kheap_global_pt global_pt_obj_def
           dest!: init_kheap_cases
           split: if_split_asm)

lemmas Init_R_3_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

interpretation Init_R_3?: Init_R_3 AARCH64.init_arch_objs_H AARCH64.init_user_pages_H
                                   AARCH64.init_arch_tcb_H AARCH64.init_arch_state_H
proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; (fact AARCH64.Init_R_3_assms)?)?)
qed

section \<open>Further facts about the example state\<close>

(* For use in the C-level example state proofs. *)

context Arch begin arch_global_naming

lemma init_arch_objs_H_pte:
  "init_arch_objs_H p = Some ko \<Longrightarrow> ko = KOArch (KOPTE InvalidPTE)"
  by (auto simp: init_arch_objs_H_def split: if_split_asm)

lemma init_pspace_H_obj_cases:
  "init_pspace_H p = Some ko \<Longrightarrow>
   ko = KOCTE makeObject \<or> ko = KOTCB init_idle_tcb_H \<or> ko = KOArch (KOPTE InvalidPTE)"
  by (auto dest!: init_pspace_H_cases init_arch_objs_H_pte)

lemma image_mask_range_of_nat:
  "n < LENGTH('a) \<Longrightarrow>
   f ` {0 .. mask n :: 'a::len word} = (\<lambda>k. f (of_nat k)) ` {k. k < 2 ^ n}"
  apply (rule set_eqI, rule iffI; clarsimp)
   apply (rename_tac x)
   apply (rule_tac x="unat x" in image_eqI; simp add: le_mask_iff_lt_2n[THEN iffD1] unat_less_power)
  apply (simp add: of_nat_le_pow)
  done

lemma init_global_pt_slots:
  "dom init_arch_objs_H =
   (\<lambda>k. arm_global_pt_ptr + of_nat k * 2 ^ pteBits) ` {k. k < 2 ^ ptTranslationBits VSRootPT_T}"
  unfolding dom_init_arch_objs_H
  apply (subst image_mask_range_of_nat)
   apply (simp add: bit_simps)
  apply (simp add: init_global_pt_slot_def shiftl_t2n mult.commute)
  done

lemma init_pspace_H_arch_iff:
  "(init_pspace_H p = Some (KOArch ako)) = (init_arch_objs_H p = Some (KOArch ako))"
  by (auto dest!: init_pspace_H_cases simp: init_pspace_H_arch)

lemma init_pspace_H_pte:
  "init_arch_objs_H p = Some ko \<Longrightarrow> init_pspace_H p = Some (KOArch (KOPTE InvalidPTE))"
  by (frule init_arch_objs_H_pte)
     (simp add: init_pspace_H_arch)

lemma init_irq_node_slots:
  "range (\<lambda>irq::irq. init_irq_node_ptr + (ucast irq << cteSizeBits)) =
   (\<lambda>k. init_irq_node_ptr + of_nat k * 2 ^ cteSizeBits) ` {k. k < 2 ^ LENGTH(irq_len)}"
  apply (rule set_eqI, rule iffI; clarsimp simp: shiftl_t2n mult.commute)
   apply (rename_tac irq)
   apply (rule_tac x="unat irq" in image_eqI; simp add: ucast_nat_def)
   apply (rule unat_lt2p[where 'a=irq_len, simplified])
  apply (rename_tac k)
  apply (rule_tac x="of_nat k" in range_eqI)
  apply (simp add: ucast_of_nat_small)
  done

lemma init_cte_at'_iff:
  "cte_at' p init_H_st =
   (p \<in> (\<lambda>k. init_irq_node_ptr + of_nat k * 2 ^ cteSizeBits) ` {k. k < 2 ^ LENGTH(irq_len)} \<union>
        (\<lambda>k. idle_thread_ptr + of_nat k * 2 ^ cteSizeBits) ` {k. k < tcb_cte_slots})"
  by (simp add: init_cte_at'_range_iff init_irq_node_slots dom_tcb_cte_cases_of_nat image_image)

lemma map_to_ctes_init_pspace_H:
  "map_to_ctes init_pspace_H =
   (\<lambda>p. if p \<in> (\<lambda>k. init_irq_node_ptr + of_nat k * 2 ^ cteSizeBits) `
                  {k. k < 2 ^ LENGTH(irq_len)} \<union>
                (\<lambda>k. idle_thread_ptr + of_nat k * 2 ^ cteSizeBits) ` {k. k < tcb_cte_slots}
        then Some (CTE NullCap nullMDBNode)
        else None)"
  unfolding init_cte_at'_iff[symmetric]
  by (auto simp: fun_eq_iff cte_wp_at_ctes_of ksPSpace_init_H_st
           dest: init_ctes_of_Null[simplified ksPSpace_init_H_st])

lemma arm_global_pt_ptr_neq_0:
  "arm_global_pt_ptr \<noteq> 0"
  using init_arch_objs_H_slot[of 0, THEN init_pspace_H_arch, THEN init_pspace_H_neq_0]
  by (simp add: init_global_pt_slot_def)

end (* Arch *)

end
