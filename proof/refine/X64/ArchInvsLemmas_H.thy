(*
 * Copyright 2023, Proofcraft Pty Ltd
 * Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

theory ArchInvsLemmas_H
imports
  Invariants_H
begin

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Invariants_H_pspaceI locale *)

(* FIXME arch-split: word_size is available outside of Arch due to Word_Setup, but to provide
   more guard rails during arch-split we are hiding the Haskell constant definition outside of
   Arch. To be evaluated as arch-split proceeds, since it can always be made generic again. *)
schematic_goal wordBits_def': "wordBits = numeral ?n" (* arch-specific consequence *)
  by (simp add: wordBits_def word_size)

lemmas wordRadix_def' = wordRadix_def[simplified]

lemma wordSizeCase_simp[simp]: "wordSizeCase a b = b"
  by (simp add: wordSizeCase_def wordBits_def word_size)

lemmas objBits_defs = tcbBlockSizeBits_def epSizeBits_def ntfnSizeBits_def cteSizeBits_def
lemmas untypedBits_defs = minUntypedSizeBits_def maxUntypedSizeBits_def
lemmas objBits_simps = objBits_def objBitsKO_def word_size_def archObjSize_def
lemmas objBits_simps' = objBits_simps objBits_defs

lemma valid_cap'_pspaceI[Arch_assms]:
  "s \<turnstile>' cap \<Longrightarrow> ksPSpace s = ksPSpace s' \<Longrightarrow> s' \<turnstile>' cap"
  unfolding valid_cap'_def
  by (cases cap)
     (force intro: obj_at'_pspaceI[rotated]
                  cte_wp_at'_pspaceI valid_untyped'_pspaceI
                  typ_at'_pspaceI[rotated]
            simp: vspace_table_at'_defs valid_arch_cap'_def
           split: arch_capability.split zombie_type.split option.splits)+

lemma valid_obj'_pspaceI[Arch_assms]:
  "valid_obj' obj s \<Longrightarrow> ksPSpace s = ksPSpace s' \<Longrightarrow> valid_obj' obj s'"
  unfolding valid_obj'_def
  by (cases obj)
     (auto simp: valid_ep'_def valid_ntfn'_def valid_tcb'_def valid_cte'_def
                 valid_tcb_state'_def valid_bound_tcb'_def
                 valid_bound_ntfn'_def valid_arch_tcb'_def
           split: Structures_H.endpoint.splits Structures_H.notification.splits
                  Structures_H.thread_state.splits ntfn.splits option.splits
           intro: obj_at'_pspaceI valid_cap'_pspaceI)

lemma tcb_space_clear[Arch_assms]:
  "\<lbrakk> tcb_cte_cases (y - x) = Some (getF, setF);
     is_aligned x tcbBlockSizeBits; ps_clear x tcbBlockSizeBits s;
     ksPSpace s x = Some (KOTCB tcb); ksPSpace s y = Some v;
     \<lbrakk> x = y; getF = tcbCTable; setF = tcbCTable_update \<rbrakk> \<Longrightarrow> P
    \<rbrakk> \<Longrightarrow> P"
  apply (cases "x = y")
   apply simp
  apply (clarsimp simp: ps_clear_def mask_def add_diff_eq)
  apply (drule_tac a=y in equals0D)
  apply (simp add: domI)
  apply (subgoal_tac "\<exists>z. y = x + z \<and> z < 2 ^ tcbBlockSizeBits")
   apply (elim exE conjE)
   apply (frule(1) is_aligned_no_wrap'[rotated, rotated])
   apply (simp add: word_bits_conv objBits_defs)
   apply (erule notE, subst field_simps, rule word_plus_mono_right)
    apply (drule word_le_minus_one_leq,simp,erule is_aligned_no_wrap')
   apply (simp add: word_bits_conv)
  apply (simp add: objBits_defs)
  apply (rule_tac x="y - x" in exI)
  apply (simp add: tcb_cte_cases_def cteSizeBits_def split: if_split_asm)
  done

lemma range_cover_canonical_address[Arch_assms]:
  "\<lbrakk> range_cover ptr sz us n ; p < n ;
     canonical_address (ptr && ~~ mask sz) ; sz \<le> maxUntypedSizeBits \<rbrakk>
   \<Longrightarrow> canonical_address (ptr + of_nat p * 2 ^ us)"
  apply (subst word_plus_and_or_coroll2[symmetric, where w = "mask sz"])
  apply (subst add.commute)
  apply (subst add.assoc)
  apply (rule canonical_address_add[where n=sz] ; simp add: untypedBits_defs is_aligned_neg_mask)
  apply (drule (1) range_cover.range_cover_compare)
  apply (clarsimp simp: word_less_nat_alt)
  apply unat_arith
  done

lemma pspace_in_kernel_mappings'_pspaceI[Arch_assms]:
  "pspace_in_kernel_mappings' s \<Longrightarrow> ksPSpace s = ksPSpace s' \<Longrightarrow> pspace_in_kernel_mappings' s'"
  unfolding pspace_in_kernel_mappings'_def
  by simp

lemmas Invariants_H_pspaceI_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

global_interpretation Invariants_H_pspaceI?: Invariants_H_pspaceI
  proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; (fact X64.Invariants_H_pspaceI_assms)?)?)
  qed

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Invariants_H_cte_ats locale *)

(* FIXME arch-split: for proofs which require exact offsets lining up instead of cteSizeBits *)
(* 0 case already covered by tcb_cte_cases_simps' *)
lemma raw_tcb_cte_cases_simps:
  "tcb_cte_cases 32 = Some (tcbVTable, tcbVTable_update)"
  "tcb_cte_cases 64 = Some (tcbReply, tcbReply_update)"
  "tcb_cte_cases 96 = Some (tcbCaller, tcbCaller_update)"
  "tcb_cte_cases 128 = Some (tcbIPCBufferFrame, tcbIPCBufferFrame_update)"
  by (simp add: tcb_cte_cases_def cteSizeBits_def)+

lemma cte_wp_at_cases'[Arch_assms]:
  shows "cte_wp_at' P p s =
  ((\<exists>cte. ksPSpace s p = Some (KOCTE cte) \<and> is_aligned p cte_level_bits
             \<and> P cte \<and> ps_clear p cteSizeBits s) \<or>
   (\<exists>n tcb getF setF. ksPSpace s (p - n) = Some (KOTCB tcb) \<and> is_aligned (p - n) tcbBlockSizeBits
             \<and> tcb_cte_cases n = Some (getF, setF) \<and> P (getF tcb) \<and> ps_clear (p - n) tcbBlockSizeBits s))"
  (is "?LHS = ?RHS")
  supply raw_tcb_cte_cases_simps[simp]
  apply (rule iffI)
   apply (clarsimp simp: cte_wp_at'_def split_def
                         getObject_def bind_def simpler_gets_def
                         assert_opt_def return_def fail_def
                  split: option.splits
                    del: disjCI)
   apply (clarsimp simp: loadObject_cte typeError_def alignError_def
                         fail_def return_def objBits_simps'
                         is_aligned_mask[symmetric] alignCheck_def
                         tcbVTableSlot_def field_simps tcbCTableSlot_def
                         tcbReplySlot_def tcbCallerSlot_def
                         tcbIPCBufferSlot_def
                         lookupAround2_char1
                         cte_level_bits_def Ball_def
                         unless_def when_def bind_def
                  split: kernel_object.splits if_split_asm option.splits
                    del: disjCI)
        apply (subst(asm) in_magnitude_check3, simp+,
               simp split: if_split_asm, (rule disjI2)?, intro exI, rule conjI,
               erule rsubst[where P="\<lambda>x. ksPSpace s x = v" for s v],
               fastforce simp add: field_simps, simp)+
   apply (subst(asm) in_magnitude_check3, simp+)
   apply (simp split: if_split_asm
                add: )
  apply (simp add: cte_wp_at'_def getObject_def split_def
                   bind_def simpler_gets_def return_def
                   assert_opt_def fail_def objBits_defs
            split: option.splits)
  apply (elim disjE conjE exE)
   apply (erule(1) ps_clear_lookupAround2)
     apply simp
    apply (simp add: field_simps)
    apply (erule is_aligned_no_wrap')
     apply (simp add: cte_level_bits_def word_bits_conv)
    apply (simp add: cte_level_bits_def)
   apply (simp add: loadObject_cte unless_def alignCheck_def
                    is_aligned_mask[symmetric] objBits_simps'
                    cte_level_bits_def magnitudeCheck_def
                    return_def fail_def)
   apply (clarsimp simp: bind_def return_def when_def fail_def
                  split: option.splits)
   apply simp
  apply (erule(1) ps_clear_lookupAround2)
    prefer 3
    apply (simp add: loadObject_cte unless_def alignCheck_def
                     is_aligned_mask[symmetric] objBits_simps'
                     cte_level_bits_def magnitudeCheck_def
                     return_def fail_def tcbCTableSlot_def tcbVTableSlot_def
                     tcbIPCBufferSlot_def tcbReplySlot_def tcbCallerSlot_def
              split: option.split_asm)
     apply (clarsimp simp: bind_def tcb_cte_cases_def cteSizeBits_def split: if_split_asm)
    apply (clarsimp simp: bind_def tcb_cte_cases_def iffD2[OF linorder_not_less]
                          return_def cteSizeBits_def
                   split: if_split_asm)
   apply (subgoal_tac "p - n \<le> (p - n) + n", simp)
   apply (erule is_aligned_no_wrap')
    apply (simp add: word_bits_conv)
   apply (simp add: tcb_cte_cases_def cteSizeBits_def split: if_split_asm)
  apply (subgoal_tac "(p - n) + n \<le> (p - n) + 0x7FF")
   apply (simp add: field_simps)
  apply (rule word_plus_mono_right)
   apply (simp add: tcb_cte_cases_def cteSizeBits_def split: if_split_asm)
  apply (erule is_aligned_no_wrap')
  apply simp
  done

lemma cte_wp_atE'[consumes 1, case_names CTE TCB]:
  assumes cte: "cte_wp_at' P ptr s"
  and   r1: "\<And>cte.
    \<lbrakk> ksPSpace s ptr = Some (KOCTE cte); ps_clear ptr cte_level_bits s;
      is_aligned ptr cte_level_bits; P cte \<rbrakk> \<Longrightarrow> R"
  and   r2: "\<And> tcb ptr' getF setF.
  \<lbrakk> ksPSpace s ptr' = Some (KOTCB tcb); ps_clear ptr' tcbBlockSizeBits s; is_aligned ptr' tcbBlockSizeBits;
     tcb_cte_cases (ptr - ptr') = Some (getF, setF); P (getF tcb) \<rbrakk> \<Longrightarrow> R"
  shows "R"
  by (rule disjE [OF iffD1 [OF cte_wp_at_cases' cte]]) (auto intro: r1 r2 simp: cte_level_bits_def objBits_defs)

lemma cte_wp_at_cteI':
  assumes "ksPSpace s ptr = Some (KOCTE cte)"
  assumes "is_aligned ptr cte_level_bits"
  assumes "ps_clear ptr cte_level_bits s"
  assumes "P cte"
  shows "cte_wp_at' P ptr s"
  using assms by (simp add: cte_wp_at_cases' cte_level_bits_def objBits_defs)

lemma cte_at_typ'[Arch_assms]:
  "cte_at' c = (\<lambda>s. typ_at' CTET c s \<or> (\<exists>n. typ_at' TCBT (c - n) s \<and> n \<in> dom tcb_cte_cases))"
proof -
  have P: "\<And>ko. (koTypeOf ko = CTET) = (\<exists>cte. ko = KOCTE cte)"
          "\<And>ko. (koTypeOf ko = TCBT) = (\<exists>tcb. ko = KOTCB tcb)"
    by (case_tac ko, simp_all)+
  have Q: "\<And>P f. (\<exists>x. (\<exists>y. x = f y) \<and> P x) = (\<exists>y. P (f y))"
    by fastforce
  show ?thesis
    by (fastforce simp: cte_wp_at_cases' obj_at'_real_def typ_at'_def
                        ko_wp_at'_def objBits_simps' P Q conj_comms cte_level_bits_def)
qed

(* interface lemma *)
lemma tcb_at_cte_at':
  "tcb_at' t s \<Longrightarrow> cte_at' t s"
  apply (clarsimp simp add: cte_wp_at_cases' obj_at'_def projectKO_def
                       del: disjCI)
  apply (case_tac ko)
   apply (simp_all add: projectKO_opt_tcb fail_def)
  apply (rule exI[where x=0])
  apply (clarsimp simp add: return_def objBits_simps)
  done

lemmas Invariants_H_cte_ats_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

global_interpretation Invariants_H_cte_ats?: Invariants_H_cte_ats
  proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; fact X64.Invariants_H_cte_ats_assms)?)
  qed


(* arch-specific consequences of kernel_state field update identities *)

context Arch_pspace_update_eq'
begin

lemma pspace_in_kernel_mappings_update' [iff]:
  "pspace_in_kernel_mappings' (f s) = pspace_in_kernel_mappings' s"
  by (simp add: pspace pspace_in_kernel_mappings'_def)

lemma valid_asid_table_update' [iff]:
  "valid_asid_table' t (f s) = valid_asid_table' t s"
  by (simp add: valid_asid_table'_def)

lemma page_table_at_update' [iff]:
  "page_table_at' p (f s) = page_table_at' p s"
  by (simp add: page_table_at'_def)

lemma page_directory_at_update' [iff]:
  "page_directory_at' p (f s) = page_directory_at' p s"
  by (simp add: page_directory_at'_def)

lemma pd_pointer_table_at_update' [iff]:
  "pd_pointer_table_at' p (f s) = pd_pointer_table_at' p s"
  by (simp add: pd_pointer_table_at'_def)

lemma page_map_l4_at_update' [iff]:
  "page_map_l4_at' p (f s) = page_map_l4_at' p s"
  by (simp add: page_map_l4_at'_def)

lemma valid_global_pts_update' [iff]:
  "valid_global_pts' pts (f s) = valid_global_pts' pts s"
  by (simp add: valid_global_pts'_def)

lemma valid_global_pds_update' [iff]:
  "valid_global_pds' pds (f s) = valid_global_pds' pds s"
  by (simp add: valid_global_pds'_def)

lemma valid_global_pdpts_update' [iff]:
  "valid_global_pdpts' pdpts (f s) = valid_global_pdpts' pdpts s"
  by (simp add: valid_global_pdpts'_def)

lemma valid_arch_tcb_update'[iff]:
  "valid_arch_tcb' atcb (f s) = valid_arch_tcb' atcb s"
  unfolding valid_arch_tcb'_def
  by simp

end

context Arch_p_arch_idle_update_eq'
begin

lemma valid_arch_state_update'[iff]:
  "valid_arch_state' (f s) = valid_arch_state' s"
  by (simp add: valid_arch_state'_def arch cong: option.case_cong)

end

context Arch begin arch_global_naming

lemma mask_wordRadix_less_wordBits:
  assumes sz: "wordRadix \<le> size w"
  shows "unat ((w::'a::len word) && mask wordRadix) < wordBits"
  using word_unat_mask_lt[where m=wordRadix and w=w] assms
  by (simp add: wordRadix_def wordBits_def')

lemma priority_mask_wordRadix_size:
  "unat ((w::priority) && mask wordRadix) < wordBits"
  by (rule mask_wordRadix_less_wordBits, simp add: wordRadix_def word_size)

lemma canonical_address_neq_mask:
  "\<lbrakk> canonical_address ptr ; sz \<le> maxUntypedSizeBits \<rbrakk>
   \<Longrightarrow> canonical_address (ptr && ~~ mask sz)"
  by (simp add: canonical_address_sign_extended untypedBits_defs sign_extended_neq_mask)

lemma in_kernel_mappings_add:
  assumes "is_aligned p n"
  assumes "f < 2 ^ n"
  assumes "p \<in> kernel_mappings"
  shows "p + f \<in> kernel_mappings"
  using assms
  unfolding kernel_mappings_def pptr_base_def X64.pptrBase_def
  using is_aligned_no_wrap' word_le_plus_either by blast

lemma range_cover_in_kernel_mappings:
  "\<lbrakk> range_cover ptr sz us n ; p < n ;
     (ptr && ~~ mask sz) \<in> kernel_mappings ; sz \<le> maxUntypedSizeBits \<rbrakk>
   \<Longrightarrow> (ptr + of_nat p * 2 ^ us) \<in> kernel_mappings"
  apply (subst word_plus_and_or_coroll2[symmetric, where w = "mask sz"])
  apply (subst add.commute)
  apply (subst add.assoc)
  apply (rule in_kernel_mappings_add[where n=sz] ; simp add: untypedBits_defs is_aligned_neg_mask)
  apply (drule (1) range_cover.range_cover_compare)
  apply (clarsimp simp: word_less_nat_alt)
  apply unat_arith
  done

lemma in_kernel_mappings_neq_mask:
  "\<lbrakk> (ptr :: machine_word) \<in> kernel_mappings ; sz \<le> 39 \<rbrakk>
   \<Longrightarrow> ptr && ~~ mask sz \<in> kernel_mappings"
  apply (clarsimp simp: kernel_mappings_def untypedBits_defs pptr_base_def
                        X64.pptrBase_def)
  by (word_bitwise, clarsimp simp: neg_mask_test_bit word_size)

lemma invs_pspace_in_kernel_mappings'[elim!]:
  "invs' s \<Longrightarrow> pspace_in_kernel_mappings' s"
  by (fastforce del: invs_valid_pspace' dest!: invs_valid_pspace' simp: valid_pspace'_def)

lemma valid_pspace_in_kernel_mappings'[elim!]:
  "valid_pspace' s \<Longrightarrow> pspace_in_kernel_mappings' s"
  by (clarsimp simp: valid_pspace'_def)

lemma invs_valid_ioapic[elim!]:
  "invs' s \<Longrightarrow> valid_ioapic s"
  by (simp add: invs'_def valid_state'_def valid_arch_state'_def)

(* sanity check that ioapicIRQLines fits into x64KSIOAPICnIRQs without truncating *)
lemma ioapicIRQLines_fits_x64KSIOAPICnIRQs:
  "ioapicIRQLines \<le> mask (size (x64KSIOAPICnIRQs (ksArchState s) ioapic))"
  by (simp add: ioapicIRQLines_def word_size mask_def)

lemma page_directory_pde_atI':
  "\<lbrakk> page_directory_at' p s; x < 2 ^ ptTranslationBits \<rbrakk> \<Longrightarrow> pde_at' (p + (x << word_size_bits)) s"
  by (simp add: page_directory_at'_def pageBits_def)

lemma page_table_pte_atI':
  "\<lbrakk> page_table_at' p s; x < 2^ptTranslationBits \<rbrakk> \<Longrightarrow> pte_at' (p + (x << word_size_bits)) s"
  by (simp add: page_table_at'_def pageBits_def ptBits_def)

lemma pd_pointer_table_pdpte_atI':
  "\<lbrakk> pd_pointer_table_at' p s; x < 2^ptTranslationBits \<rbrakk> \<Longrightarrow> pdpte_at' (p + (x << word_size_bits)) s"
  by (simp add: pd_pointer_table_at'_def pageBits_def)

lemma page_map_l4_pml4e_atI':
  "\<lbrakk> page_map_l4_at' p s; x < 2^ptTranslationBits \<rbrakk> \<Longrightarrow> pml4e_at' (p + (x << word_size_bits)) s"
  by (simp add: page_map_l4_at'_def pageBits_def)

lemma tcb_hyp_refs_of'_simps[simp]:
  "tcb_hyp_refs' atcb = {}"
  by (auto simp: tcb_hyp_refs'_def)

lemma refs_of_a'_simps[simp]:
  "refs_of_a' ako = {}"
 by simp

lemma hyp_refs_of_hyp_live':
  "hyp_refs_of' ko \<noteq> {} \<Longrightarrow> hyp_live' ko"
  by (cases ko, simp_all)

(* interface lemma *)
lemma hyp_refs_of_live':
  "hyp_refs_of' ko \<noteq> {} \<Longrightarrow> live' ko"
  by (cases ko, simp_all add: live'_def hyp_refs_of_hyp_live')

lemma is_physical_cases:
 "(capClass cap = PhysicalClass) =
  (case cap of NullCap                         \<Rightarrow> False
             | DomainCap                       \<Rightarrow> False
             | IRQControlCap                   \<Rightarrow> False
             | IRQHandlerCap irq               \<Rightarrow> False
             | ReplyCap r m cr                 \<Rightarrow> False
             | ArchObjectCap ASIDControlCap    \<Rightarrow> False
             | ArchObjectCap (IOPortCap _ _)   \<Rightarrow> False
             | ArchObjectCap IOPortControlCap  \<Rightarrow> False
             | _                               \<Rightarrow> True)"
  by (simp split: capability.splits arch_capability.splits zombie_type.splits)

clear_named_theorems Arch_assms (* accumulate assumptions for Invariants_H_typ_at_lifts locale *)

lemma page_directory_at'_typ_at_lift_strong:
  "(\<And>p. f \<lbrace>\<lambda>s. P (typ_at' (ArchT PDET) p s)\<rbrace>) \<Longrightarrow> f \<lbrace>\<lambda>s. P (page_directory_at' p s)\<rbrace>"
  unfolding page_directory_at'_def
  apply (rule bool_to_bool_cases[where f=P]; clarsimp)
  apply (wpsimp wp: hoare_vcg_const_Ball_lift hoare_vcg_imp_lift
                    hoare_vcg_all_lift hoare_vcg_ex_lift
         | assumption)+
  done

lemma page_table_at'_typ_at_lift_strong:
  "(\<And>p. f \<lbrace>\<lambda>s. P (typ_at' (ArchT PTET) p s)\<rbrace>) \<Longrightarrow> f \<lbrace>\<lambda>s. P (page_table_at' p s)\<rbrace>"
  unfolding page_table_at'_def
  apply (rule bool_to_bool_cases[where f=P]; clarsimp)
  apply (wpsimp wp: hoare_vcg_const_Ball_lift hoare_vcg_imp_lift
                    hoare_vcg_all_lift hoare_vcg_ex_lift
         | assumption)+
  done

lemma pd_pointer_table_at'_typ_at_lift_strong:
  "(\<And>p. f \<lbrace>\<lambda>s. P (typ_at' (ArchT PDPTET) p s)\<rbrace>) \<Longrightarrow> f \<lbrace>\<lambda>s. P (pd_pointer_table_at' p s)\<rbrace>"
  unfolding pd_pointer_table_at'_def
  apply (rule bool_to_bool_cases[where f=P]; clarsimp)
  apply (wpsimp wp: hoare_vcg_const_Ball_lift hoare_vcg_imp_lift
                    hoare_vcg_all_lift hoare_vcg_ex_lift
         | assumption)+
  done

lemma page_map_l4_at'_typ_at_lift_strong:
  "(\<And>p. f \<lbrace>\<lambda>s. P (typ_at' (ArchT PML4ET) p s)\<rbrace>) \<Longrightarrow> f \<lbrace>\<lambda>s. P (page_map_l4_at' p s)\<rbrace>"
  unfolding page_map_l4_at'_def
  apply (rule bool_to_bool_cases[where f=P]; clarsimp)
  apply (wpsimp wp: hoare_vcg_const_Ball_lift hoare_vcg_imp_lift
                    hoare_vcg_all_lift hoare_vcg_ex_lift
         | assumption)+
  done

lemma asid_pool_at'_typ_at_lift_strong:
  "(\<And>T p. f \<lbrace>\<lambda>s. P (typ_at' T p s)\<rbrace>) \<Longrightarrow> f \<lbrace>\<lambda>s. P (asid_pool_at' p s)\<rbrace>"
  by assumption

lemma valid_arch_tcb'_typ_at_lift_strong[Arch_assms]:
  "(\<And>T p. f \<lbrace>\<lambda>s. P (typ_at' T p s)\<rbrace>) \<Longrightarrow> f \<lbrace>\<lambda>s. P (valid_arch_tcb' arch_tcb s)\<rbrace>"
  unfolding valid_arch_tcb'_def
  apply (rule bool_to_bool_cases[where f=P]; clarsimp)
  apply (wpsimp wp: hoare_vcg_imp_lift hoare_vcg_all_lift hoare_vcg_ex_lift
         | assumption)+
  done

lemma valid_arch_cap'_typ_at_lift[Arch_assms]:
  assumes P: "\<And>P T p. f \<lbrace>\<lambda>s. P (typ_at' T p s)\<rbrace>"
  shows      "f \<lbrace>\<lambda>s. valid_arch_cap' cap s\<rbrace>"
  apply (case_tac cap,
         simp_all add: P[where P=id, simplified] All_less_Ball
            split del: if_split)
    apply (wp hoare_vcg_const_Ball_lift P
              page_directory_at'_typ_at_lift_strong page_table_at'_typ_at_lift_strong
              pd_pointer_table_at'_typ_at_lift_strong page_map_l4_at'_typ_at_lift_strong)+
  done

lemmas Invariants_H_typ_at_lifts_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

global_interpretation Invariants_H_typ_at_lifts?: Invariants_H_typ_at_lifts
proof goal_cases
  case 1 show ?case by (intro_locales; unfold_locales; (fact X64.Invariants_H_typ_at_lifts_assms)?)
qed

context Arch begin arch_global_naming

lemmas typ_at_lifts_strong =
  gen_typ_at_lifts_strong
  page_directory_at'_typ_at_lift_strong
  page_table_at'_typ_at_lift_strong
  pd_pointer_table_at'_typ_at_lift_strong
  page_map_l4_at'_typ_at_lift_strong
  asid_pool_at'_typ_at_lift_strong

context begin

\<comment>\<open> See the comment above @{ML weaken_typ_at_lifts_thms} for an explanation of what
    this @{command ML_goal} is for. Here we are constructing the combined list of
    both generic and arch-specific typ_at_lifts lemmas.\<close>
ML \<open>
local
  val strong_thms = subtract Thm.eq_thm gen_strong_thms @{thms typ_at_lifts_strong[no_vars]};
in
  val typ_at_lifts_internal_goals = weaken_typ_at_lifts_thms strong_thms
end
\<close>

private ML_goal typ_at_lifts_strong_internal:
  \<open>typ_at_lifts_internal_goals\<close>
  by (auto simp: typ_at_lifts_strong)

lemmas typ_at_lifts = gen_typ_at_lifts typ_at_lifts_strong_internal

end

end (* Arch *)

locale typ_at_props' = Arch +
  fixes f :: "_ kernel"
  assumes typ': "f \<lbrace>\<lambda>s. P (typ_at' T p' s)\<rbrace>"
begin

lemmas typ_ats[wp] = typ_at_lifts[REPEAT [OF typ']]

context begin
(* We want to enforce that typ_ats only contains lemmas that have no
   assumptions. The following thm statement should fail if this is not true. *)
private lemmas check_valid_internal = iffD1[OF refl, where P="valid p g q" for p g q]
thm typ_ats[atomized, THEN check_valid_internal]
end

end (* typ_at_props' *)

context Arch begin arch_global_naming

(* FIXME arch-split: X64: this probably needs more to be useful *)
lemmas bit_simps' = asidHighBits_def asid_low_bits_def
                    asid_high_bits_def bit_simps

lemma objBitsT_simps:
  "objBitsT EndpointT = epSizeBits"
  "objBitsT NotificationT = ntfnSizeBits"
  "objBitsT CTET = cteSizeBits"
  "objBitsT TCBT = tcbBlockSizeBits"
  "objBitsT UserDataT = pageBits"
  "objBitsT UserDataDeviceT = pageBits"
  "objBitsT KernelDataT = pageBits"
  "objBitsT (ArchT PDET) = word_size_bits"
  "objBitsT (ArchT PTET) = word_size_bits"
  "objBitsT (ArchT PDPTET) = word_size_bits"
  "objBitsT (ArchT PML4ET) = word_size_bits"
  "objBitsT (ArchT ASIDPoolT) = pageBits"
  unfolding objBitsT_def makeObjectT_def archMakeObjectT_def
  by (simp add: makeObject_simps objBits_simps bit_simps')+

(* interface lemma - exports only generic equations from objBitsT_simps *)
lemmas gen_objBitsT_simps = objBitsT_simps(1-7)

(* interface lemma *)
lemma objBitsT_koTypeOf:
  "(objBitsT (koTypeOf ko)) = objBitsKO ko"
  apply (cases ko; simp add: objBits_simps objBitsT_simps)
  apply (rename_tac arch_kernel_object)
  apply (case_tac arch_kernel_object; simp add: archObjSize_def objBitsT_simps bit_simps')
  done

lemma ptrFromPAddr_pml4_shift_neq_0:
  "p \<le> mask pml4_shift_bits \<Longrightarrow> ptrFromPAddr p \<noteq> 0"
  by (clarsimp simp: ptrFromPAddr_def pptrBase_def add_eq_0_iff2 bit_simps mask_def)

lemma table_refs'_mask_range:
  "is_aligned p table_size \<Longrightarrow> table_refs' p \<subseteq> mask_range p table_size"
  apply (clarsimp simp: table_refs'_def)
  apply (rename_tac y)
  apply (prop_tac "y << word_size_bits \<le> mask table_size")
   apply (rule le_mask_shiftl_le_mask[where n=ptTranslationBits])
    apply (simp add: table_size_def)
   apply (simp add: mask_2pm1 word_le_minus_one_leq)
  apply (auto intro: word_plus_mono_right word_plus_mono_right2 dest: is_aligned_no_overflow_mask)
  done

end

end
