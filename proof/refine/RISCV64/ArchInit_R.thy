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
     mask_range riscv_global_pt_ptr ptBits \<union>
     mask_range riscv_global_level1_pt_ptr ptBits \<union>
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
     {pptr_base ..< pptr_base + (1 << kernel_window_bits)} - init_global_refs'"

lemma init_kernel_globals_user_obj_range':
  "mask_range init_kernel_globals_ptr init_kernel_globals_bits \<inter> init_user_obj_range' = {}"
  apply (clarsimp simp: init_user_obj_range'_def init_kernel_globals_ptr_def
                        init_kernel_globals_bits_def pptr_base_def pptrBase_def canonical_bit_def
                        kernel_window_bits_def
                        mask_def disjoint_iff)
  apply unat_arith
  done

end (* Arch *)

(* Avoid fully defining kernel_data_refs here, because the C level has additional requirements.
   Instead, provide only the necessary conditions via "specification", using the definitions above
   as witnesses. *)
qualify RISCV64 (in Arch)

specification (RISCV64.kernel_data_refs)
  init_global_refs'_kernel_data_refs:
    "RISCV64.init_global_refs' \<subseteq> RISCV64.kernel_data_refs"
  kernel_data_refs_init_user_obj_range':
    "RISCV64.kernel_data_refs \<inter> RISCV64.init_user_obj_range' = {}"
  init_kernel_globals_kernel_data_refs:
    "mask_range RISCV64.init_kernel_globals_ptr RISCV64.init_kernel_globals_bits
     \<subseteq> RISCV64.kernel_data_refs"
  using RISCV64.init_kernel_globals_user_obj_range'
  by (intro exI[of _ "RISCV64.init_global_refs' \<union>
                      mask_range RISCV64.init_kernel_globals_ptr
                                 RISCV64.init_kernel_globals_bits"])
     (auto simp: RISCV64.init_user_obj_range'_def)

end_qualify

context Arch begin arch_global_naming

lemma kernel_data_refs_disj_init_user_obj_range':
  "S \<subseteq> init_user_obj_range' \<Longrightarrow> kernel_data_refs \<inter> S = {}"
  using kernel_data_refs_init_user_obj_range'
  by blast

end


section \<open>Initial state\<close>

context Arch begin arch_global_naming

definition init_pte_to_H :: "RISCV64_A.pte \<Rightarrow> pte" where
  "init_pte_to_H pte \<equiv>
     case pte of
         RISCV64_A.PagePTE ppn attrs rights \<Rightarrow>
           PagePTE (ucast ppn) (Global \<in> attrs) (User \<in> attrs) (Execute \<in> attrs)
                   (vmrights_map rights)
       | _ \<Rightarrow> InvalidPTE"

definition init_global_pte_H :: "pt_index \<Rightarrow> pte" where
  "init_global_pte_H idx \<equiv>
     init_pte_to_H (if idx \<in> kernel_mapping_slots then global_pte idx else RISCV64_A.InvalidPTE)"

definition init_global_pt_slot :: "pt_index \<Rightarrow> obj_ref" where
  "init_global_pt_slot idx \<equiv> riscv_global_pt_ptr + (ucast idx << pteBits)"

definition init_global_level1_pt_slot :: "pt_index \<Rightarrow> obj_ref" where
  "init_global_level1_pt_slot idx \<equiv> riscv_global_level1_pt_ptr + (ucast idx << pteBits)"

definition init_arch_objs_H :: "obj_ref \<rightharpoonup> kernel_object" where
  "init_arch_objs_H \<equiv>
     \<lambda>p. if p \<in> range init_global_pt_slot
         then Some (KOArch (KOPTE (init_global_pte_H (inv init_global_pt_slot p))))
         else if p \<in> range init_global_level1_pt_slot
         then Some (KOArch (KOPTE InvalidPTE))
         else None"

definition init_user_pages_H :: "obj_ref \<rightharpoonup> vmpage_size" where
  "init_user_pages_H \<equiv> Map.empty"

definition init_arch_tcb_H :: arch_tcb where
  "init_arch_tcb_H \<equiv> atcbContextSet empty_context newArchTCB"

definition init_arch_state_H :: Arch.kernel_state where
  "init_arch_state_H \<equiv>
     RISCVKernelState
       Map.empty                                                          \<comment> \<open>riscvKSASIDTable\<close>
       (\<lambda>level. if level = maxPTLevel then [riscv_global_pt_ptr]
                else if level = maxPTLevel - 1 then [riscv_global_level1_pt_ptr]
                else [])                                                  \<comment> \<open>riscvKSGlobalPTs\<close>
       init_vspace_uses                                                   \<comment> \<open>riscvKSKernelVSpace\<close>"

end (* Arch *)

interpretation Init_R?: Init_R RISCV64.init_arch_objs_H RISCV64.init_user_pages_H
                               RISCV64.init_arch_tcb_H RISCV64.init_arch_state_H .

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Init_R_2 locale *)

lemmas [Arch_assms] = init_arch_kheap_ArchObj init_kheap_0

lemma init_irq_node_ptr_aligned[Arch_assms]:
  "is_aligned init_irq_node_ptr (size (0::irq) + cteSizeBits)"
  using is_aligned_init_irq_cte
  by (simp add: cteSizeBits_cte_level_bits word_size irq_len_val)

lemma inj_init_global_pt_slot:
  "inj init_global_pt_slot"
  unfolding inj_def init_global_pt_slot_def
  by (clarsimp simp: bit_simps)
     word_bitwise

lemma init_arch_objs_H_slot:
  "init_arch_objs_H (init_global_pt_slot idx) = Some (KOArch (KOPTE (init_global_pte_H idx)))"
  by (simp add: init_arch_objs_H_def inj_init_global_pt_slot)

lemma init_global_pt_slots_neq:
  "init_global_level1_pt_slot idx \<noteq> init_global_pt_slot idx'"
  unfolding init_global_level1_pt_slot_def init_global_pt_slot_def riscv_global_pt_ptr_def
            riscv_global_level1_pt_ptr_def
  by (simp add: bit_simps)
     word_bitwise

lemma init_arch_objs_H_level1_slot:
  "init_arch_objs_H (init_global_level1_pt_slot idx) = Some (KOArch (KOPTE InvalidPTE))"
  by (auto simp: init_arch_objs_H_def init_global_pt_slots_neq)

lemma dom_init_arch_objs_H:
  "dom init_arch_objs_H = range init_global_pt_slot \<union> range init_global_level1_pt_slot"
  by (auto simp: init_arch_objs_H_def split: if_splits)

lemma init_global_pte_relation:
  "pte_relation idx init_global_pt (KOArch (KOPTE (init_global_pte_H idx)))"
  by (simp add: pte_relation_def init_global_pt_def init_global_pte_H_def global_pte_def
                init_pte_to_H_def)

lemma init_global_pt_cuts:
  "obj_relation_cuts init_global_pt riscv_global_pt_ptr =
   (\<lambda>idx. (init_global_pt_slot idx, pte_relation idx)) ` UNIV"
  by (simp add: init_global_pt_def init_global_pt_slot_def)

lemma init_global_level1_pte_relation:
  "pte_relation idx init_global_level1_pt (KOArch (KOPTE InvalidPTE))"
  by (simp add: pte_relation_def init_global_level1_pt_def)

lemma init_global_level1_pt_cuts:
  "obj_relation_cuts init_global_level1_pt riscv_global_level1_pt_ptr =
   (\<lambda>idx. (init_global_level1_pt_slot idx, pte_relation idx)) ` UNIV"
  by (simp add: init_global_level1_pt_def init_global_level1_pt_slot_def)

lemma init_global_pt_ptrs_neq:
  "riscv_global_pt_ptr \<noteq> riscv_global_level1_pt_ptr"
  by (simp add: riscv_global_pt_ptr_def riscv_global_level1_pt_ptr_def)

lemma init_arch_pspace_relation[Arch_assms]:
  "pspace_relation init_arch_kheap init_arch_objs_H"
  by (auto simp: init_arch_kheap_def pspace_relation_def pspace_dom_def dom_init_arch_objs_H
                 init_global_pt_cuts init_arch_objs_H_slot init_global_pte_relation image_image
                 init_global_level1_pt_cuts init_arch_objs_H_level1_slot
                 init_global_level1_pte_relation init_global_pt_ptrs_neq
           simp del: obj_relation_cuts.simps)

lemma init_arch_objs_H_type[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> (\<exists>ako. ko = KOArch ako) \<or> ko = KOUserData"
  by (auto simp: init_arch_objs_H_def split: if_split_asm)

lemma init_arch_tcb_relation[Arch_assms]:
  "arch_tcb_relation init_arch_tcb init_arch_tcb_H"
  by (simp add: arch_tcb_relation_def init_arch_tcb_H_def atcbContextSet_def init_arch_tcb_def)

lemma size_max_pt_level_minus_1:
  "size (max_pt_level - 1) = maxPTLevel - 1"
  by (simp add: level_defs maxPTLevel_def)

lemma size_eq_maxPTLevel:
  "(size level = maxPTLevel) = (level = max_pt_level)"
  "(size level = maxPTLevel - Suc 0) = (level = max_pt_level - 1)"
  using bit0.size_inj[of level max_pt_level] bit0.size_inj[of level "max_pt_level - 1"]
  by (simp_all add: size_max_pt_level_minus_1 del: bit0.size_inj)

lemma init_arch_state_relation[Arch_assms]:
  "(init_arch_state, init_arch_state_H) \<in> arch_state_relation (aobjs_of' init_H_st)"
  by (simp add: arch_state_relation_def init_arch_state_def init_arch_state_H_def fun_eq_iff
                size_eq_maxPTLevel size_max_pt_level_minus_1)

lemmas Init_R_2_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

interpretation Init_R_2?: Init_R_2 RISCV64.init_arch_objs_H RISCV64.init_user_pages_H
                                   RISCV64.init_arch_tcb_H RISCV64.init_arch_state_H
proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; (fact RISCV64.Init_R_2_assms)?)?)
qed

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Init_R_3 locale *)

lemma init_arch_objs_H_valid[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> valid_obj' ko init_H_st"
  by (auto simp: init_arch_objs_H_def valid_obj'_def valid_arch_obj'_def split: if_split_asm)

lemma init_arch_objs_H_not_live[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> \<not> live' ko"
  by (auto simp: init_arch_objs_H_def live'_def arch_live'_def hyp_live'_def split: if_split_asm)

lemma init_arch_objs_H_hyp_refs[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> hyp_refs_of' ko = {}"
  by (auto simp: init_arch_objs_H_def split: if_split_asm)

lemma init_arch_tcb_H_valid[Arch_assms]:
  "valid_arch_tcb' init_arch_tcb_H init_H_st"
  by (simp add: valid_arch_tcb'_def)

lemma init_idle_tcb_H_not_hyp_live[Arch_assms]:
  "\<not> hyp_live' (KOTCB init_idle_tcb_H)"
  by (simp add: hyp_live'_def)

lemma init_arch_tcb_H_hyp_refs[Arch_assms]:
  "tcb_hyp_refs' init_arch_tcb_H = {}"
  by (simp add: tcb_hyp_refs'_def)

lemma init_global_page_table_at':
  "page_table_at' riscv_global_pt_ptr init_H_st"
  using init_ko_wp_at'I[OF init_pspace_H_arch[OF init_arch_objs_H_slot]]
  by (simp add: page_table_at'_def typ_at'_def init_global_pt_slot_def)

lemma init_global_level1_page_table_at':
  "page_table_at' riscv_global_level1_pt_ptr init_H_st"
  using init_ko_wp_at'I[OF init_pspace_H_arch[OF init_arch_objs_H_level1_slot]]
  by (simp add: page_table_at'_def typ_at'_def init_global_level1_pt_slot_def)

lemma init_arch_state_H_simps[simp]:
  "riscvKSASIDTable init_arch_state_H = Map.empty"
  "riscvKSGlobalPTs init_arch_state_H =
   (\<lambda>level. if level = maxPTLevel then [riscv_global_pt_ptr]
            else if level = maxPTLevel - 1 then [riscv_global_level1_pt_ptr]
            else [])"
  "riscvKSKernelVSpace init_arch_state_H = init_vspace_uses"
  by (simp_all add: init_arch_state_H_def)

lemma init_valid_arch_state'[Arch_assms]:
  "valid_arch_state' init_H_st"
  by (simp add: valid_arch_state'_def valid_asid_table'_def valid_global_pts'_def
                init_global_page_table_at' init_global_level1_page_table_at')

(* Cross over from abstract init state: all objects of the initial state are in the kernel window. *)
lemma init_pspace_H_pptr_base:
  "init_pspace_H p = Some ko' \<Longrightarrow> pptr_base \<le> p"
  apply (drule pspace_relation_mask_range[OF init_pspace_relation, rotated])
   apply (erule init_kheap_aligned)
  apply (insert invs_pspace_in_kernel_window[OF invs_A])
  apply (clarsimp simp: pspace_in_kernel_window_def kernel_window_2_def init_A_st_simps
                        init_arch_state_def add_mask_fold)
  apply (fastforce simp: init_vspace_uses_def split: if_split_asm)
  done

lemma init_pspace_canonical'[Arch_assms]:
  "pspace_canonical' init_H_st"
  by (auto simp: pspace_canonical'_def ksPSpace_init_H_st
           dest!: init_pspace_H_pptr_base
           intro: above_pptr_base_canonical)

lemma init_pspace_in_kernel_mappings'[Arch_assms]:
  "pspace_in_kernel_mappings' init_H_st"
  by (auto simp: pspace_in_kernel_mappings'_def kernel_mappings_def ksPSpace_init_H_st
           dest!: init_pspace_H_pptr_base)

lemma table_refs'_mask_range:
  "is_aligned pt ptBits \<Longrightarrow> table_refs' pt \<subseteq> mask_range pt ptBits"
  apply (simp only: table_refs'_def)
  apply (intro image_subsetI is_aligned_add_mask_range)
   apply simp
  apply simp
  apply (erule le_mask_shiftl_le_mask[rotated])
  apply (simp add: pt_bits_def table_size_def)
  done

lemma init_H_st_global_refs'[Arch_assms]:
  "global_refs' init_H_st \<subseteq> kernel_data_refs"
  apply (rule order_trans[OF _ init_global_refs'_kernel_data_refs])
  apply (insert init_idle_thread_range init_irq_node_slot_range)
  apply (auto simp: global_refs'_def init_global_refs'_def word_size
              split: if_split_asm
              dest!: subsetD[OF table_refs'_mask_range, rotated])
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
                 empty_cnode_def dom_def init_arch_kheap_def init_global_pt_def
                 init_global_level1_pt_def
           dest!: init_kheap_cases
           split: if_split_asm)

lemmas Init_R_3_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

interpretation Init_R_3?: Init_R_3 RISCV64.init_arch_objs_H RISCV64.init_user_pages_H
                                   RISCV64.init_arch_tcb_H RISCV64.init_arch_state_H
proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; (fact RISCV64.Init_R_3_assms)?)?)
qed

section \<open>Further facts about the example state\<close>

(* For use in the C-level example state proofs. *)

context Arch begin arch_global_naming

lemma init_arch_objs_H_pte:
  "init_arch_objs_H p = Some ko \<Longrightarrow> \<exists>pte. ko = KOArch (KOPTE pte)"
  by (auto simp: init_arch_objs_H_def split: if_split_asm)

lemma init_pspace_H_obj_cases:
  "init_pspace_H p = Some ko \<Longrightarrow>
   ko = KOCTE makeObject \<or> ko = KOTCB init_idle_tcb_H \<or> (\<exists>pte. ko = KOArch (KOPTE pte))"
  by (auto dest!: init_pspace_H_cases init_arch_objs_H_pte)

lemma init_pspace_H_arch_iff:
  "(init_pspace_H p = Some (KOArch ako)) = (init_arch_objs_H p = Some (KOArch ako))"
  by (auto dest!: init_pspace_H_cases simp: init_pspace_H_arch)

(* The index of the kernel window entry in the global top-level page table. *)
definition init_kernel_window_index :: pt_index where
  "init_kernel_window_index \<equiv> ucast (pt_index max_pt_level pptr_base)"

lemma init_kernel_window_index_value:
  "init_kernel_window_index = 0x100"
  by (simp add: init_kernel_window_index_def pt_index_def pptr_base_def pptrBase_def
                canonical_bit_def pt_bits_left_def level_defs bit_simps mask_def)

(* The entries of the global page tables. Only two entries of the top-level table are valid. *)
lemma init_global_pte_H_invalid:
  "\<lbrakk> idx \<noteq> init_kernel_window_index; idx \<noteq> elf_index \<rbrakk> \<Longrightarrow>
   init_global_pte_H idx = InvalidPTE"
  by (simp add: init_global_pte_H_def global_pte_def init_pte_to_H_def
                init_kernel_window_index_value)

lemma init_pt_slots_of_nat:
  fixes base :: machine_word
  shows
    "range (\<lambda>idx::pt_index. base + (ucast idx << pteBits)) =
     (\<lambda>k. base + of_nat k * 2 ^ pteBits) ` {k. k < 2 ^ ptTranslationBits}"
  apply (rule set_eqI, rule iffI; clarsimp simp: shiftl_t2n mult.commute)
   apply (rename_tac idx)
   apply (rule_tac x="unat idx" in image_eqI; simp add: ucast_nat_def)
   apply (simp add: ptTranslationBits_def unat_lt2p[where 'a=pt_index_len, simplified])
  apply (rename_tac k)
  apply (rule_tac x="of_nat k" in range_eqI)
  apply (simp add: ucast_of_nat_small ptTranslationBits_def)
  done

lemmas init_global_pt_slots =
  init_pt_slots_of_nat[of riscv_global_pt_ptr, folded init_global_pt_slot_def]
  init_pt_slots_of_nat[of riscv_global_level1_pt_ptr, folded init_global_level1_pt_slot_def]

(* The page-table-sized aligned blocks of PTEs in the example state are exactly the two global
   page tables, for the array relation of the state relation. *)
lemma init_pt_slot_cover:
  fixes p :: machine_word
  assumes p_base: "p && ~~ mask ptBits = base"
  assumes p_al: "is_aligned p pteBits"
  shows "p \<in> range (\<lambda>idx::pt_index. base + (ucast idx << pteBits))"
proof -
  have "p = base + (ucast (ucast (p >> pteBits) :: pt_index) << pteBits)"
    using p_base p_al
    apply (clarsimp simp: bit_simps is_aligned_mask mask_def)
    apply word_bitwise
    done
  then show ?thesis
    by (rule range_eqI)
qed

lemma init_pt_slot_aligned_base:
  fixes base :: machine_word
  assumes base: "is_aligned base ptBits"
  assumes p: "is_aligned (base + (ucast (idx::pt_index) << pteBits)) ptBits"
  shows "base + (ucast idx << pteBits) = base"
proof -
  have "is_aligned (ucast idx << pteBits :: machine_word) ptBits"
    by (rule is_aligned_addD1[OF p base])
  then have "(ucast idx << pteBits :: machine_word) = 0"
    apply (clarsimp simp: bit_simps is_aligned_mask mask_def)
    apply word_bitwise
    done
  then show ?thesis
    by simp
qed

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

lemma riscv_global_pt_ptr_neq_0:
  "riscv_global_pt_ptr \<noteq> 0"
  using init_arch_objs_H_slot[of 0, THEN init_pspace_H_arch, THEN init_pspace_H_neq_0]
  by (simp add: init_global_pt_slot_def)

lemma riscv_global_level1_pt_ptr_neq_0:
  "riscv_global_level1_pt_ptr \<noteq> 0"
  using init_arch_objs_H_level1_slot[of 0, THEN init_pspace_H_arch, THEN init_pspace_H_neq_0]
  by (simp add: init_global_level1_pt_slot_def)

end (* Arch *)

end
