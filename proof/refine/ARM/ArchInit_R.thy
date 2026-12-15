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
     mask_range init_global_pd pdBits \<union>
     mask_range init_global_pt ptBits \<union>
     mask_range init_irq_node_ptr (LENGTH(irq_len) + cteSizeBits)"

(* Memory for the global variables of the C kernel. These have no counterpart in the design spec.
   The region is outside the range for user objects below. *)
definition init_kernel_globals_ptr :: obj_ref where
  "init_kernel_globals_ptr = init_objs_base + 0x8000000"

definition init_kernel_globals_bits :: nat where
  "init_kernel_globals_bits \<equiv> 26"

(* Example init state range of memory for user objects. Must not include the global objects. *)
definition init_user_obj_range' :: "obj_ref set" where
  "init_user_obj_range' \<equiv>
     {init_objs_base .. init_objs_base + mask (pageBitsForSize ARMSection)} - init_global_refs'"

lemma init_kernel_globals_user_obj_range':
  "mask_range init_kernel_globals_ptr init_kernel_globals_bits \<inter> init_user_obj_range' = {}"
  apply (clarsimp simp: init_user_obj_range'_def init_kernel_globals_ptr_def
                        init_kernel_globals_bits_def init_objs_base_def
                        mask_def disjoint_iff)
  apply unat_arith
  done

end (* Arch *)

(* Avoid fully defining kernel_data_refs here, because the C level has additional requirements.
   Instead, provide only the necessary conditions via "specification", using the definitions above
   as witnesses. *)
qualify ARM (in Arch)

specification (ARM.kernel_data_refs)
  init_global_refs'_kernel_data_refs:
    "ARM.init_global_refs' \<subseteq> ARM.kernel_data_refs"
  kernel_data_refs_init_user_obj_range':
    "ARM.kernel_data_refs \<inter> ARM.init_user_obj_range' = {}"
  init_kernel_globals_kernel_data_refs:
    "mask_range ARM.init_kernel_globals_ptr ARM.init_kernel_globals_bits
     \<subseteq> ARM.kernel_data_refs"
  using ARM.init_kernel_globals_user_obj_range'
  by (intro exI[of _ "ARM.init_global_refs' \<union>
                      mask_range ARM.init_kernel_globals_ptr
                                 ARM.init_kernel_globals_bits"])
     (auto simp: ARM.init_user_obj_range'_def)

end_qualify

context Arch begin arch_global_naming

lemma kernel_data_refs_disj_init_user_obj_range':
  "S \<subseteq> init_user_obj_range' \<Longrightarrow> kernel_data_refs \<inter> S = {}"
  using kernel_data_refs_init_user_obj_range'
  by blast

end


section \<open>Initial state\<close>

context Arch begin arch_global_naming

definition init_pde_to_H :: "ARM_A.pde \<Rightarrow> pde" where
  "init_pde_to_H pde \<equiv>
     case pde of
         ARM_A.SectionPDE base attrs domain rights \<Rightarrow>
           SectionPDE base (ParityEnabled \<in> attrs) domain (PageCacheable \<in> attrs)
                      (Global \<in> attrs) (XNever \<in> attrs) (vmrights_map rights)
       | _ \<Rightarrow> InvalidPDE"

definition init_global_pde_H :: "pd_index \<Rightarrow> pde" where
  "init_global_pde_H idx \<equiv> init_pde_to_H (global_pd idx)"

definition init_global_pd_slot :: "pd_index \<Rightarrow> obj_ref" where
  "init_global_pd_slot idx \<equiv> init_global_pd + (ucast idx << pdeBits)"

definition init_global_pt_slot :: "pt_index \<Rightarrow> obj_ref" where
  "init_global_pt_slot idx \<equiv> init_global_pt + (ucast idx << pteBits)"

definition init_arch_objs_H :: "obj_ref \<rightharpoonup> kernel_object" where
  "init_arch_objs_H \<equiv>
     (\<lambda>p. if p \<in> range init_global_pd_slot
          then Some (KOArch (KOPDE (init_global_pde_H (inv init_global_pd_slot p))))
          else if p \<in> range init_global_pt_slot
          then Some (KOArch (KOPTE InvalidPTE))
          else None) ++
     [init_globals_frame \<mapsto> KOUserData]"

definition init_user_pages_H :: "obj_ref \<rightharpoonup> vmpage_size" where
  "init_user_pages_H \<equiv> [init_globals_frame \<mapsto> ARMSmallPage]"

definition init_arch_tcb_H :: arch_tcb where
  "init_arch_tcb_H \<equiv> atcbContextSet empty_context newArchTCB"

definition init_arch_state_H :: Arch.kernel_state where
  "init_arch_state_H \<equiv>
     ARMKernelState
       Map.empty                           \<comment> \<open>armKSASIDTable\<close>
       Map.empty                           \<comment> \<open>armKSHWASIDTable\<close>
       hwASIDMin                           \<comment> \<open>armKSNextASID\<close>
       Map.empty                           \<comment> \<open>armKSASIDMap\<close>
       init_global_pd                      \<comment> \<open>armKSGlobalPD\<close>
       [init_global_pt]                    \<comment> \<open>armKSGlobalPTs\<close>
       (arm_kernel_vspace init_arch_state) \<comment> \<open>armKSKernelVSpace\<close>"

end (* Arch *)

interpretation Init_R?: Init_R ARM.init_arch_objs_H ARM.init_user_pages_H
                               ARM.init_arch_tcb_H ARM.init_arch_state_H .

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Init_R_2 locale *)

lemmas [Arch_assms] = init_arch_kheap_ArchObj init_kheap_0

lemma init_irq_node_ptr_aligned[Arch_assms]:
  "is_aligned init_irq_node_ptr (size (0::irq) + cteSizeBits)"
  using is_aligned_init_irq_node_ptr
  by (simp add: cteSizeBits_cte_level_bits word_size add.commute)

lemma init_global_pd_aligned:
  "is_aligned init_global_pd pdBits"
  using init_kheap_aligned[OF init_kheap_global_pd]
  by (simp add: pdBits_eq pd_bits_def pageBits_def)

lemma init_global_pd_slot_range:
  "init_global_pd_slot idx \<in> mask_range init_global_pd pdBits"
  unfolding init_global_pd_slot_def
  using ucast_shiftl_le_mask[where x=idx and n=pdeBits]
  by (intro is_aligned_add_mask_range init_global_pd_aligned)
     (simp add: pdBits_def)

(* Follows from pspace_distinct of the abstract state, no reasoning about concrete addresses. *)
lemma init_global_pd_slot_neq_globals_frame:
  "init_global_pd_slot idx \<noteq> init_globals_frame"
  using init_kheap_distinct[OF init_kheap_globals_frame init_kheap_global_pd
                               init_globals_frame_neq_global_pd]
        init_global_pd_slot_range[of idx]
        init_kheap_aligned[OF init_kheap_globals_frame, THEN is_aligned_no_overflow_mask]
  by (auto simp: pdBits_eq pd_bits_def pageBits_def)

lemma init_global_pt_aligned:
  "is_aligned init_global_pt ptBits"
  using init_kheap_aligned[OF init_kheap_global_pt]
  by (simp add: ptBits_eq pt_bits_def pageBits_def)

lemma init_global_pt_slot_range:
  "init_global_pt_slot idx \<in> mask_range init_global_pt ptBits"
  unfolding init_global_pt_slot_def
  using ucast_shiftl_le_mask[where x=idx and n=pteBits]
  by (intro is_aligned_add_mask_range init_global_pt_aligned)
     (simp add: ptBits_def)

lemma init_global_pt_slot_neq_globals_frame:
  "init_global_pt_slot idx \<noteq> init_globals_frame"
  using init_kheap_distinct[OF init_kheap_globals_frame init_kheap_global_pt
                               init_global_pt_neq(1)]
        init_global_pt_slot_range[of idx]
        init_kheap_aligned[OF init_kheap_globals_frame, THEN is_aligned_no_overflow_mask]
  by (auto simp: ptBits_eq pt_bits_def pageBits_def)

lemma init_global_pt_slot_neq_pd_slot:
  "init_global_pt_slot idx \<noteq> init_global_pd_slot idx'"
  using init_kheap_distinct[OF init_kheap_global_pd init_kheap_global_pt init_global_pt_neq(2)]
        init_global_pt_slot_range[of idx] init_global_pd_slot_range[of idx']
  by (auto simp: ptBits_eq pt_bits_def pdBits_eq pd_bits_def pageBits_def)

lemma inj_init_global_pd_slot:
  "inj init_global_pd_slot"
  unfolding inj_def init_global_pd_slot_def
  by (clarsimp simp: pdeBits_def)
     word_bitwise

lemma init_arch_objs_H_slot:
  "init_arch_objs_H (init_global_pd_slot idx) = Some (KOArch (KOPDE (init_global_pde_H idx)))"
  by (simp add: init_arch_objs_H_def inj_init_global_pd_slot
                init_global_pd_slot_neq_globals_frame)

lemma init_arch_objs_H_pt_slot:
  "init_arch_objs_H (init_global_pt_slot idx) = Some (KOArch (KOPTE InvalidPTE))"
  by (auto simp: init_arch_objs_H_def init_global_pt_slot_neq_globals_frame
                 init_global_pt_slot_neq_pd_slot)

lemma init_arch_objs_H_globals_frame:
  "init_arch_objs_H init_globals_frame = Some KOUserData"
  by (simp add: init_arch_objs_H_def)

lemma dom_init_arch_objs_H:
  "dom init_arch_objs_H =
   insert init_globals_frame (range init_global_pd_slot \<union> range init_global_pt_slot)"
  by (auto simp: init_arch_objs_H_def split: if_splits)

lemma init_global_pde_relation:
  "pde_relation idx (ArchObj (PageDirectory global_pd)) (KOArch (KOPDE (init_global_pde_H idx)))"
  by (simp add: pde_relation_def pde_relation_aligned_def init_global_pde_H_def
                init_pde_to_H_def)

lemma init_global_pd_cuts:
  "obj_relation_cuts (ArchObj (PageDirectory global_pd)) init_global_pd =
   (\<lambda>idx. (init_global_pd_slot idx, pde_relation idx)) ` UNIV"
  by (simp add: init_global_pd_slot_def pdeBits_def)

lemma init_global_pte_relation:
  "pte_relation idx (ArchObj (PageTable (\<lambda>_. ARM_A.InvalidPTE))) (KOArch (KOPTE InvalidPTE))"
  by (simp add: pte_relation_def pte_relation_aligned_def)

lemma init_global_pt_cuts:
  "obj_relation_cuts (ArchObj (PageTable (\<lambda>_. ARM_A.InvalidPTE))) init_global_pt =
   (\<lambda>idx. (init_global_pt_slot idx, pte_relation idx)) ` UNIV"
  by (simp add: init_global_pt_slot_def pteBits_def)

lemma init_globals_frame_cuts:
  "obj_relation_cuts (ArchObj (DataPage False ARMSmallPage)) init_globals_frame =
   {(init_globals_frame, \<lambda>_ obj. obj = KOUserData)}"
  by (auto simp: pageBits_def)

lemma init_arch_pspace_relation[Arch_assms]:
  "pspace_relation init_arch_kheap init_arch_objs_H"
  by (auto simp: init_arch_kheap_def pspace_relation_def pspace_dom_def dom_init_arch_objs_H
                 init_global_pd_cuts init_globals_frame_cuts init_arch_objs_H_slot
                 init_arch_objs_H_globals_frame init_global_pde_relation image_image
                 init_globals_frame_neq_global_pd init_global_pt_cuts init_arch_objs_H_pt_slot
                 init_global_pte_relation init_global_pt_neq
           simp del: obj_relation_cuts.simps global_pd_def)

lemma init_arch_objs_H_type[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> (\<exists>ako. ko = KOArch ako) \<or> ko = KOUserData"
  by (auto simp: init_arch_objs_H_def split: if_split_asm)

lemma init_arch_tcb_relation[Arch_assms]:
  "arch_tcb_relation init_arch_tcb init_arch_tcb_H"
  by (simp add: arch_tcb_relation_def init_arch_tcb_H_def atcbContextSet_def init_arch_tcb_def)

lemma init_arch_state_relation[Arch_assms]:
  "(init_arch_state, init_arch_state_H) \<in> arch_state_relation (aobjs_of' init_H_st)"
  by (simp add: arch_state_relation_def init_arch_state_def init_arch_state_H_def
                hw_asid_min_def hwASIDMin_def comp_def)

lemmas Init_R_2_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

interpretation Init_R_2?: Init_R_2 ARM.init_arch_objs_H ARM.init_user_pages_H
                                   ARM.init_arch_tcb_H ARM.init_arch_state_H
proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; (fact ARM.Init_R_2_assms)?)?)
qed

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Init_R_3 locale *)

lemma init_arch_objs_H_valid[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> valid_obj' ko init_H_st"
  using ARMSection_aligned_init_objs_base
  by (auto simp: init_arch_objs_H_def valid_obj'_def init_global_pde_H_def init_pde_to_H_def
                 valid_mapping'_def is_aligned_addrFromPPtr_n init_objs_base_def
           split: if_split_asm)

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

lemma init_global_pd_slot_ucast:
  "y < 2 ^ (pdBits - pdeBits) \<Longrightarrow> init_global_pd + (y << pdeBits) = init_global_pd_slot (ucast y)"
  by (simp add: init_global_pd_slot_def ucast_ucast_mask less_mask_eq pdBits_def)

lemma init_global_pt_slot_ucast:
  "y < 2 ^ (ptBits - pteBits) \<Longrightarrow> init_global_pt + (y << pteBits) = init_global_pt_slot (ucast y)"
  by (simp add: init_global_pt_slot_def ucast_ucast_mask less_mask_eq ptBits_def)

lemmas init_global_pd_slot_ucast_unfolded =
  init_global_pd_slot_ucast[unfolded pdBits_def pdeBits_def, simplified]

lemmas init_global_pt_slot_ucast_unfolded =
  init_global_pt_slot_ucast[unfolded ptBits_def pteBits_def, simplified]

lemma init_global_page_directory_at':
  "page_directory_at' init_global_pd init_H_st"
  using init_ko_wp_at'I[OF init_pspace_H_arch[OF init_arch_objs_H_slot]]
  by (simp add: page_directory_at'_def typ_at'_def init_global_pd_aligned
                init_global_pd_slot_ucast_unfolded)

lemma init_global_page_table_at':
  "page_table_at' init_global_pt init_H_st"
  using init_ko_wp_at'I[OF init_pspace_H_arch[OF init_arch_objs_H_pt_slot]]
  by (simp add: page_table_at'_def typ_at'_def init_global_pt_aligned
                init_global_pt_slot_ucast_unfolded)

lemma init_arch_objs_H_pde:
  "init_arch_objs_H p = Some (KOArch (KOPDE pde)) \<Longrightarrow>
   \<exists>idx. p = init_global_pd_slot idx \<and> pde = init_global_pde_H idx"
  by (auto simp: init_arch_objs_H_def inj_init_global_pd_slot split: if_split_asm)

lemma init_valid_pde_mappings':
  "valid_pde_mappings' init_H_st"
  apply (clarsimp simp: valid_pde_mappings'_def obj_at'_def ksPSpace_init_H_st
                  dest!: init_pspace_H_cases)
  apply (drule init_arch_objs_H_pde)
  apply (clarsimp simp: valid_pde_mapping'_def init_global_pde_H_def init_pde_to_H_def
                  split: if_split_asm)
  apply (auto simp: valid_pde_mapping_offset'_def pd_asid_slot_def init_global_pd_slot_def
                    init_global_pd_def init_objs_base_def pdBits_def pdeBits_def mask_def)
  done

lemma init_arch_state_H_simps[simp]:
  "armKSASIDTable init_arch_state_H = Map.empty"
  "armKSHWASIDTable init_arch_state_H = Map.empty"
  "armKSNextASID init_arch_state_H = hwASIDMin"
  "armKSASIDMap init_arch_state_H = Map.empty"
  "armKSGlobalPD init_arch_state_H = init_global_pd"
  "armKSGlobalPTs init_arch_state_H = [init_global_pt]"
  "armKSKernelVSpace init_arch_state_H = arm_kernel_vspace init_arch_state"
  by (simp_all add: init_arch_state_H_def)

lemma init_valid_arch_state'[Arch_assms]:
  "valid_arch_state' init_H_st"
  by (simp add: valid_arch_state'_def init_global_page_directory_at' init_valid_pde_mappings'
                valid_asid_table'_def valid_global_pts'_def is_inv_def valid_asid_map'_def
                init_global_page_table_at')

lemma init_pspace_canonical'[Arch_assms]:
  "pspace_canonical' init_H_st"
  by simp

lemma init_pspace_in_kernel_mappings'[Arch_assms]:
  "pspace_in_kernel_mappings' init_H_st"
  by simp

lemma init_H_st_global_refs'[Arch_assms]:
  "global_refs' init_H_st \<subseteq> kernel_data_refs"
  apply (rule order_trans[OF _ init_global_refs'_kernel_data_refs])
  apply (prop_tac "page_directory_refs' init_global_pd \<subseteq> mask_range init_global_pd pdBits")
   apply (clarsimp simp: page_directory_refs'_def init_global_pd_slot_ucast_unfolded
                         init_global_pd_slot_range
                   simp del: atLeastAtMost_iff)
  apply (prop_tac "page_table_refs' init_global_pt \<subseteq> mask_range init_global_pt ptBits")
   apply (clarsimp simp: page_table_refs'_def init_global_pt_slot_ucast_unfolded
                         init_global_pt_slot_range
                   simp del: atLeastAtMost_iff)
  apply (insert init_idle_thread_range init_irq_node_slot_range)
  apply (auto simp: global_refs'_def init_global_refs'_def word_size)
  done

lemma init_underlying_memory[Arch_assms]:
  "underlying_memory init_machine_state p = 0"
  by (simp add: init_machine_state_def init_underlying_memory_def)

lemma init_pspace_H_vs_ptr_align:
  "init_pspace_H p = Some ko \<Longrightarrow> vs_ptr_align ko = 0"
  by (drule init_pspace_H_cases)
     (auto simp: vs_ptr_align_def init_arch_objs_H_def init_global_pde_H_def init_pde_to_H_def
           split: if_split_asm)

lemma init_H_st_vs_valid_duplicates'[Arch_assms]:
  "vs_valid_duplicates' (ksPSpace init_H_st)"
  by (clarsimp simp: vs_valid_duplicates'_def ksPSpace_init_H_st init_pspace_H_vs_ptr_align
               split: option.split)

lemma init_ghost_relation[Arch_assms]:
  "ghost_relation_wrapper_2 init_kheap init_user_pages_H init_cnodes_H init_arch_state_H"
  unfolding ghost_relation_wrapper_def ghost_relation_def init_user_pages_H_def init_cnodes_H_def
  by (auto simp: init_kheap_irq_node cteSizeBits_cte_level_bits well_formed_cnode_n_def
                 empty_cnode_def dom_def init_arch_kheap_def init_kheap_globals_frame
           dest!: init_kheap_cases
           split: if_split_asm)

lemmas Init_R_3_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

interpretation Init_R_3?: Init_R_3 ARM.init_arch_objs_H ARM.init_user_pages_H
                                   ARM.init_arch_tcb_H ARM.init_arch_state_H
proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; (fact ARM.Init_R_3_assms)?)?)
qed

section \<open>Further facts about the example state\<close>

(* For use in the C-level example state proofs. *)

context Arch begin arch_global_naming

lemmas init_table_bits = pdBits_def pdeBits_def ptBits_def pteBits_def

(* The slot of the global page directory that maps the kernel window. *)
abbreviation (input) init_kernel_pd_index :: pd_index where
  "init_kernel_pd_index \<equiv> ucast (init_objs_base >> 20)"

lemma init_global_pde_H_kernel:
  "init_global_pde_H init_kernel_pd_index =
   SectionPDE (addrFromPPtr init_objs_base) False 0 False False False VMKernelOnly"
  by (simp add: init_global_pde_H_def init_pde_to_H_def vmrights_map_def)

lemma init_global_pde_H_invalid:
  "idx \<noteq> init_kernel_pd_index \<Longrightarrow> init_global_pde_H idx = InvalidPDE"
  by (simp add: init_global_pde_H_def init_pde_to_H_def)

lemma init_arch_objs_H_cases:
  "init_arch_objs_H p = Some ko \<Longrightarrow>
   (\<exists>idx. p = init_global_pd_slot idx \<and> ko = KOArch (KOPDE (init_global_pde_H idx))) \<or>
   (\<exists>idx. p = init_global_pt_slot idx \<and> ko = KOArch (KOPTE InvalidPTE)) \<or>
   p = init_globals_frame \<and> ko = KOUserData"
  by (auto simp: init_arch_objs_H_def inj_init_global_pd_slot split: if_split_asm)

lemma init_pspace_H_obj_cases:
  "init_pspace_H p = Some ko \<Longrightarrow>
   ko = KOCTE makeObject \<or> ko = KOTCB init_idle_tcb_H \<or> (\<exists>pde. ko = KOArch (KOPDE pde)) \<or>
   ko = KOArch (KOPTE InvalidPTE) \<or> ko = KOUserData"
  by (auto dest!: init_pspace_H_cases init_arch_objs_H_cases)

lemma init_pspace_H_arch_iff:
  "(init_pspace_H p = Some (KOArch ako)) = (init_arch_objs_H p = Some (KOArch ako))"
  by (auto dest!: init_pspace_H_cases simp: init_pspace_H_arch)

lemma init_global_pd_slots:
  "range init_global_pd_slot =
   (\<lambda>k. init_global_pd + of_nat k * 2 ^ pdeBits) ` {k. k < 2 ^ (pdBits - pdeBits)}"
  apply (rule set_eqI, rule iffI; clarsimp simp: init_global_pd_slot_def shiftl_t2n mult.commute)
   apply (rename_tac idx)
   apply (rule_tac x="unat idx" in image_eqI; simp add: ucast_nat_def)
   apply (simp add: init_table_bits unat_lt2p[where 'a=pd_index_len, simplified])
  apply (rename_tac k)
  apply (rule_tac x="of_nat k" in range_eqI)
  apply (simp add: ucast_of_nat_small init_table_bits)
  done

lemma init_global_pt_slots:
  "range init_global_pt_slot =
   (\<lambda>k. init_global_pt + of_nat k * 2 ^ pteBits) ` {k. k < 2 ^ (ptBits - pteBits)}"
  apply (rule set_eqI, rule iffI; clarsimp simp: init_global_pt_slot_def shiftl_t2n mult.commute)
   apply (rename_tac idx)
   apply (rule_tac x="unat idx" in image_eqI; simp add: ucast_nat_def)
   apply (simp add: init_table_bits unat_lt2p[where 'a=pt_index_len, simplified])
  apply (rename_tac k)
  apply (rule_tac x="of_nat k" in range_eqI)
  apply (simp add: ucast_of_nat_small init_table_bits)
  done

lemma init_global_pd_slot_aligned:
  assumes k: "k < 2 ^ (pdBits - pdeBits)"
  assumes al: "is_aligned (init_global_pd + of_nat k * 2 ^ pdeBits) pdBits"
  shows "k = 0"
proof -
  have less: "(of_nat k :: machine_word) * 2 ^ pdeBits < 2 ^ pdBits"
    using k
    by (simp add: init_table_bits word_less_nat_alt unat_word_ariths unat_of_nat)
  from is_aligned_add_helper[OF init_global_pd_aligned less] al
  have "(of_nat k :: machine_word) * 2 ^ pdeBits = 0"
    by (simp add: is_aligned_mask)
  then show ?thesis
    using k
    by (auto dest!: arg_cong[where f=unat] simp: init_table_bits unat_word_ariths unat_of_nat)
qed

lemma init_global_pt_slot_aligned:
  assumes k: "k < 2 ^ (ptBits - pteBits)"
  assumes al: "is_aligned (init_global_pt + of_nat k * 2 ^ pteBits) ptBits"
  shows "k = 0"
proof -
  have less: "(of_nat k :: machine_word) * 2 ^ pteBits < 2 ^ ptBits"
    using k
    by (simp add: init_table_bits word_less_nat_alt unat_word_ariths unat_of_nat)
  from is_aligned_add_helper[OF init_global_pt_aligned less] al
  have "(of_nat k :: machine_word) * 2 ^ pteBits = 0"
    by (simp add: is_aligned_mask)
  then show ?thesis
    using k
    by (auto dest!: arg_cong[where f=unat] simp: init_table_bits unat_word_ariths unat_of_nat)
qed

lemma init_global_pd_slot_cover:
  assumes p_base: "p && ~~ mask pdBits = init_global_pd"
  assumes p_al: "is_aligned p pdeBits"
  shows "p \<in> (\<lambda>k. init_global_pd + of_nat k * 2 ^ pdeBits) ` {k. k < 2 ^ (pdBits - pdeBits)}"
proof -
  have "p = init_global_pd + (p && mask pdBits)"
    using word_plus_and_or_coroll2[of p "mask pdBits"] p_base
    by (simp add: add.commute)
  moreover
  have "p && mask pdBits = of_nat (unat (p && mask pdBits >> pdeBits)) * 2 ^ pdeBits"
    using p_al
    by (simp add: shiftl_t2n[symmetric, simplified mult.commute] is_aligned_andI1
                  shiftr_shiftl1)
  moreover
  have "unat (p && mask pdBits >> pdeBits) < 2 ^ (pdBits - pdeBits)"
    apply (rule unat_less_helper)
    apply (simp add: shiftr_over_and_dist mask_def init_table_bits
                     order_le_less_trans[OF word_and_le1])
    done
  ultimately
  show ?thesis
    by force
qed

lemma init_global_pt_slot_cover:
  assumes p_base: "p && ~~ mask ptBits = init_global_pt"
  assumes p_al: "is_aligned p pteBits"
  shows "p \<in> (\<lambda>k. init_global_pt + of_nat k * 2 ^ pteBits) ` {k. k < 2 ^ (ptBits - pteBits)}"
proof -
  have "p = init_global_pt + (p && mask ptBits)"
    using word_plus_and_or_coroll2[of p "mask ptBits"] p_base
    by (simp add: add.commute)
  moreover
  have "p && mask ptBits = of_nat (unat (p && mask ptBits >> pteBits)) * 2 ^ pteBits"
    using p_al
    by (simp add: shiftl_t2n[symmetric, simplified mult.commute] is_aligned_andI1
                  shiftr_shiftl1)
  moreover
  have "unat (p && mask ptBits >> pteBits) < 2 ^ (ptBits - pteBits)"
    apply (rule unat_less_helper)
    apply (simp add: shiftr_over_and_dist mask_def init_table_bits
                     order_le_less_trans[OF word_and_le1])
    done
  ultimately
  show ?thesis
    by force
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

lemma init_globals_frame_aligned:
  "is_aligned init_globals_frame pageBits"
  using init_kheap_aligned[OF init_kheap_globals_frame]
  by (simp add: pageBits_def)

lemma init_global_pd_neq_0:
  "init_global_pd \<noteq> 0"
  using init_arch_objs_H_slot[of 0, THEN init_pspace_H_arch, THEN init_pspace_H_neq_0]
  by (simp add: init_global_pd_slot_def)

lemma init_global_pt_neq_0:
  "init_global_pt \<noteq> 0"
  using init_arch_objs_H_pt_slot[of 0, THEN init_pspace_H_arch, THEN init_pspace_H_neq_0]
  by (simp add: init_global_pt_slot_def)

lemma init_globals_frame_neq_0:
  "init_globals_frame \<noteq> 0"
  by (rule init_pspace_H_neq_0[OF init_pspace_H_arch[OF init_arch_objs_H_globals_frame]])

lemma init_kernel_section_aligned:
  "is_aligned (addrFromPPtr init_objs_base) (pageBitsForSize ARMSection)"
  using ARMSection_vmsz_aligned_init_objs_base
  by (simp add: vmsz_aligned_def)

end (* Arch *)

end
