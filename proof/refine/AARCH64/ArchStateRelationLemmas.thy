(*
 * Copyright 2023, Proofcraft Pty Ltd
 * Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(*
   Arch-specific lemmas related to the refinement relation between abstract and concrete states
*)

theory ArchStateRelationLemmas
imports StateRelation
begin

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for StateRelation_R locale *)

lemma obj_relation_cuts_def2:
  "obj_relation_cuts ko x =
   (case ko of CNode sz cs \<Rightarrow> if well_formed_cnode_n sz cs
                              then {(cte_map (x, y), cte_relation y) | y. y \<in> dom cs}
                              else {(x, \<bottom>\<bottom>)}
             | Structures_A.SchedContext sc n \<Rightarrow>
                 if valid_sched_context_size n then {(x, sc_relation_cut)} else {(x, \<bottom>\<bottom>)}
             | Structures_A.Reply reply \<Rightarrow> {(x, reply_relation_cut)}
             | TCB tcb \<Rightarrow> {(x, tcb_relation_cut)}
             | Structures_A.Endpoint endpoint \<Rightarrow> {(x, ep_relation_cut)}
             | Structures_A.Notification notification \<Rightarrow> {(x, ntfn_relation_cut)}
             | ArchObj (PageTable pt) \<Rightarrow> (\<lambda>y. (x + (y << pteBits), pte_relation y)) `
                                         {0..mask (ptTranslationBits (pt_type pt))}
             | ArchObj (DataPage dev sz) \<Rightarrow>
                 {(x + (n << pageBits),  \<lambda>_ obj. obj =(if dev then KOUserDataDevice else KOUserData))
                  | n . n < 2 ^ (pageBitsForSize sz - pageBits) }
             | ArchObj _ \<Rightarrow> {(x, other_aobj_relation)})"
  by (simp split: Structures_A.kernel_object.split
                  AARCH64_A.arch_kernel_obj.split)

lemma obj_relation_cuts_def3:
  "obj_relation_cuts ko x =
   (case a_type ko of
      ACapTable n \<Rightarrow> {(cte_map (x, y), cte_relation y) | y. length y = n}
    | ASchedContext n \<Rightarrow>
        if valid_sched_context_size n then {(x, sc_relation_cut)} else {(x, \<bottom>\<bottom>)}
    | AReply \<Rightarrow> {(x, reply_relation_cut)}
    | ATCB \<Rightarrow> {(x, tcb_relation_cut)}
    | AEndpoint \<Rightarrow> {(x, ep_relation_cut)}
    | ANTFN \<Rightarrow> {(x, ntfn_relation_cut)}
    | AArch (APageTable pt_t) \<Rightarrow> (\<lambda>y. (x + (y << pteBits), pte_relation y)) `
                                      {0..mask (ptTranslationBits pt_t)}
    | AArch (AUserData sz) \<Rightarrow> {(x + (n << pageBits), \<lambda>_ obj. obj = KOUserData)
                               | n . n < 2 ^ (pageBitsForSize sz - pageBits) }
    | AArch (ADeviceData sz) \<Rightarrow> {(x + (n << pageBits), \<lambda>_ obj. obj = KOUserDataDevice )
                                 | n . n < 2 ^ (pageBitsForSize sz - pageBits) }
    | AArch _ \<Rightarrow> {(x, other_aobj_relation)}
    | AGarbage _ \<Rightarrow> {(x, \<bottom>\<bottom>)})"
  by (simp add: obj_relation_cuts_def2 a_type_def well_formed_cnode_n_def length_set_helper
           split: Structures_A.kernel_object.split AARCH64_A.arch_kernel_obj.split)

(* FIXME arch-split: split off generic? *)
lemma obj_relation_cutsE:
  "\<lbrakk> (y, P) \<in> obj_relation_cuts ko x; P ko ko';
     \<And>sz cs z cap cte. \<lbrakk> ko = CNode sz cs; well_formed_cnode_n sz cs; y = cte_map (x, z);
                         ko' = KOCTE cte; cs z = Some cap; cap_relation cap (cteCap cte) \<rbrakk>
              \<Longrightarrow> R;
     \<And>sc n sc'. \<lbrakk> y = x; ko = Structures_A.SchedContext sc n; valid_sched_context_size n;
                      ko' = KOSchedContext sc'; sc_relation sc n sc' \<rbrakk>
              \<Longrightarrow> R;
     \<And>reply reply'. \<lbrakk> y = x; ko = Structures_A.Reply reply;
                      ko' = KOReply reply'; reply_relation reply reply' \<rbrakk>
              \<Longrightarrow> R;
     \<And>tcb tcb'. \<lbrakk> y = x; ko = TCB tcb; ko' = KOTCB tcb'; tcb_relation tcb tcb' \<rbrakk>
              \<Longrightarrow> R;
     \<And>ep ep'. \<lbrakk> y = x; ko = Structures_A.Endpoint ep; ko' = KOEndpoint ep'; ep_relation ep ep' \<rbrakk>
              \<Longrightarrow> R;
     \<And>ntfn ntfn'. \<lbrakk> y = x; ko = Structures_A.Notification ntfn; ko' = KONotification ntfn';
                    ntfn_relation ntfn ntfn' \<rbrakk>
              \<Longrightarrow> R;
     \<And>pt z pte'. \<lbrakk> ko = ArchObj (PageTable pt); y = x + (z << pteBits);
                   z \<le> mask (ptTranslationBits (pt_type pt)); ko' = KOArch (KOPTE pte');
                   pte_relation' (pt_apply pt z) pte' \<rbrakk>
              \<Longrightarrow> R;
     \<And>sz dev n. \<lbrakk> ko = ArchObj (DataPage dev sz);
                  ko' = (if dev then KOUserDataDevice else KOUserData);
                  y = x + (n << pageBits); n < 2 ^ (pageBitsForSize sz - pageBits) \<rbrakk> \<Longrightarrow> R;
     \<And>ako. \<lbrakk> ko = ArchObj ako; y = x; other_aobj_relation ko ko'; is_other_obj_relation_type (a_type ko) \<rbrakk> \<Longrightarrow> R
   \<rbrakk> \<Longrightarrow> R"
  by (force simp: obj_relation_cuts_def2 is_other_obj_relation_type_def a_type_def
                  tcb_relation_cut_def ep_relation_cut_def ntfn_relation_cut_def
                  cte_relation_def pte_relation_def
            split: Structures_A.kernel_object.splits kernel_object.splits if_splits
                   AARCH64_A.arch_kernel_obj.splits)

lemma is_other_obj_relation_type_gen[simp, Arch_assms]:
  "\<And>n. \<not> is_other_obj_relation_type (ACapTable n)"
  "\<And>n. \<not> is_other_obj_relation_type (ASchedContext n)"
  "\<not> is_other_obj_relation_type AReply"
  "\<not> is_other_obj_relation_type ATCB"
  "\<not> is_other_obj_relation_type AEndpoint"
  "\<not> is_other_obj_relation_type ANTFN"
  "\<And>n. \<not> is_other_obj_relation_type (AGarbage n)"
  by (auto simp: is_other_obj_relation_type_def)

lemma is_other_obj_relation_type_PageTable:
  "\<not> is_other_obj_relation_type (AArch (APageTable pt_t))"
  unfolding is_other_obj_relation_type_def by simp

lemma is_other_obj_relation_type_UserData:
  "\<not> is_other_obj_relation_type (AArch (AUserData sz))"
  unfolding is_other_obj_relation_type_def by simp

lemma is_other_obj_relation_type_DeviceData:
  "\<not> is_other_obj_relation_type (AArch (ADeviceData sz))"
  unfolding is_other_obj_relation_type_def by simp

lemma obj_relation_cuts_trivial[Arch_assms]:
  "ptr \<in> fst ` obj_relation_cuts ty ptr"
  apply (case_tac ty)
      apply (rename_tac sz cs)
      apply (clarsimp simp:image_def cte_map_def well_formed_cnode_n_def)
      apply (rule_tac x = "replicate sz False" in exI)
      apply clarsimp+
  apply (rename_tac arch_kernel_obj)
  apply (case_tac arch_kernel_obj; simp add: image_def pageBits_def)
   apply (rule exI, rule_tac x=0 in bexI, simp, simp)
  apply (rule_tac x=0 in exI, simp)
  apply (rule p2_gt_0[THEN iffD2])
  apply (rename_tac vmpage_size)
  apply (case_tac vmpage_size; clarsimp simp:pageBitsForSize_def bit_simps)
  done

lemma cap_relation_case':
  "cap_relation cap cap' = (case cap of
                              cap.ArchObjectCap arch_cap.ASIDControlCap \<Rightarrow> cap_relation cap cap'
                            | _ \<Rightarrow> cap_relation cap cap')"
  by (simp split: cap.split arch_cap.split)

schematic_goal cap_relation_case:
  "cap_relation cap cap' = ?P"
  apply (subst cap_relation_case')
  apply (clarsimp cong: cap.case_cong arch_cap.case_cong)
  apply (rule refl)
  done

lemmas cap_relation_split =
  eq_trans_helper[where P=P, OF cap_relation_case cap.split[where P=P]] for P
lemmas cap_relation_split_asm =
  eq_trans_helper[where P=P, OF cap_relation_case cap.split_asm[where P=P]] for P

lemma ghost_relation_typ_at:
  "ghost_relation (kheap s) ups cns pt_types \<equiv>
     (\<forall>a sz. data_at sz a s = (ups a = Some sz)) \<and>
     (\<forall>a n. typ_at (ACapTable n) a s = (cns a = Some n)) \<and>
     (\<forall>a pt_t. pt_at pt_t a s = (pt_types a = Some pt_t))"
  apply (rule eq_reflection)
  apply (clarsimp simp: ghost_relation_def typ_at_eq_kheap_obj data_at_def)
  by (intro conjI impI iffI allI; force)

(* interface lemma, but can't be interfaced in locale due to free type variable (return type of f) *)
lemma ghost_relation_wrapper_lift:
  assumes aos: "\<And>P. f \<lbrace>\<lambda>s. P (aobjs_of s) \<rbrace>"
  assumes cns: "\<And>P. f \<lbrace>\<lambda>s. P (cns_of_heap (kheap s))\<rbrace>"
  shows "f \<lbrace>\<lambda>s. P (ghost_relation_wrapper s s')\<rbrace>"
  apply (simp add: ghost_relation_def flip: aobjs_of_Some cns_of_heap_Some)
  apply (rule hoare_lift_Pf2[OF _ aos])
  apply (rule hoare_lift_Pf2[OF _ cns])
  apply (rule hoare_lift_Pf2[OF _ aos])
  apply wpsimp
  done

(* interface lemma, but can't be interfaced in locale due to free type variable (return type of f) *)
lemma ghost_relation_wrapper_lift':
  assumes ksa: "\<And>P. f \<lbrace>\<lambda>s. P (ksArchState s) \<rbrace>"
  assumes gsp: "\<And>P. f \<lbrace>\<lambda>s. P (gsUserPages s) \<rbrace>"
  assumes gsc: "\<And>P. f \<lbrace>\<lambda>s. P (gsCNodes s) \<rbrace>"
  shows "f \<lbrace>\<lambda>s'. P (ghost_relation_wrapper s s')\<rbrace>"
  apply (simp add: ghost_relation_def)
  apply (rule hoare_lift_Pf2[OF _ ksa])
  apply (rule hoare_lift_Pf2[OF _ gsc])
  apply (rule hoare_lift_Pf2[OF _ gsp])
  apply wp
  done

lemma ghost_relation_wrapper_genD[Arch_assms]:
  "ghost_relation_wrapper s s'
   \<Longrightarrow> ups_of_heap (kheap s) = gsUserPages s' \<and> cns_of_heap (kheap s) = gsCNodes s'"
  by (simp add: ghost_relation_of_heap)

(* FIXME arch-split: extension of gen_isCap_defs *)
lemmas isCap_defs =
  gen_isCap_defs
  isFrameCap_def isPageTableCap_def
  isASIDControlCap_def isASIDPoolCap_def
  isDomainCap_def isArchFrameCap_def isVCPUCap_def
  isSGISignalCap_def isSMCCap_def

lemma is_other_obj_relation_type:
  "is_other_obj_relation_type (a_type ko)
   \<Longrightarrow> obj_relation_cuts ko x = {(x, other_aobj_relation)}"
  by (clarsimp simp add: obj_relation_cuts_def3 is_other_obj_relation_type_def
               split: a_type.splits aa_type.splits)

lemma a_type_eq_is_ArchObj:
  "a_type ko = a_type ko' \<Longrightarrow> is_ArchObj ko = is_ArchObj ko'"
  by (simp add: a_type_def split: Structures_A.kernel_object.splits if_splits)

(* other_aobj_relation is False for non-arch objs, just as other_obj_relation is for arch objs *)
lemma other_aobj_relation_ArchObj_nonarch[simp]:
  "\<And>ako ko. other_aobj_relation (ArchObj ako) (KOEndpoint ko) = False"
  "\<And>ako ko. other_aobj_relation (ArchObj ako) (KONotification ko) = False"
  "\<And>ako. other_aobj_relation (ArchObj ako) (KOKernelData) = False"
  "\<And>ako. other_aobj_relation (ArchObj ako) (KOUserData) = False"
  "\<And>ako. other_aobj_relation (ArchObj ako) (KOUserDataDevice) = False"
  "\<And>ako ko. other_aobj_relation (ArchObj ako) (KOTCB ko) = False"
  "\<And>ako ko. other_aobj_relation (ArchObj ako) (KOCTE ko) = False"
  by (simp_all add: other_aobj_relation_def split: arch_kernel_obj.splits)

lemma other_aobj_relation_aobj:
  "other_aobj_relation ko ko' \<Longrightarrow> is_ArchObj ko"
  unfolding other_aobj_relation_def is_ArchObj_def
  by (clarsimp split: Structures_A.kernel_object.splits)

lemma msgLabelBits_msg_label_bits[Arch_assms]:
  "msgLabelBits = msg_label_bits"
  by (simp add: msgLabelBits_def)

lemma msgInfoRegister_msg_info_register[Arch_assms]:
  "msgInfoRegister = msg_info_register"
  by (simp add: msg_info_register_def msgInfoRegister_def)

lemma virqType_eq[simp]:
  "virqType = virq_type"
  unfolding virqType_def virq_type_def virq_type_shift_def virqTypeShift_def
  by simp

lemma pspace_relation_None[Arch_assms]:
  "\<lbrakk>pspace_relation p p'; p' ptr = None \<rbrakk> \<Longrightarrow> p ptr = None"
  apply (rule not_Some_eq[THEN iffD1, OF allI, OF notI])
  apply (drule(1) pspace_relation_absD)
   apply (case_tac y; clarsimp simp: cte_map_def of_bl_def well_formed_cnode_n_def split: if_splits)
   subgoal for n
    apply (drule spec[of _ ptr])
    apply (drule spec)
    apply clarsimp
    apply (drule spec[of _ "replicate n False"])
    apply (drule mp[OF _ refl])
     apply (drule mp)
    subgoal premises by (induct n; simp)
    apply clarsimp
    done
  subgoal for x
    apply (cases x; clarsimp)
    apply (fastforce dest: bspec[where x=0] intro: first_in_uptoD)
   apply (drule spec[of _ ptr])
   apply (drule spec)
   apply clarsimp
   apply (drule mp[OF _ refl])
   apply (drule spec[of _ 0])
   subgoal for _ sz by (cases sz; simp add: ptTranslationBits_def)
   done
  done

lemmas StateRelation_R_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

global_interpretation StateRelation_R?: StateRelation_R
proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; fact AARCH64.StateRelation_R_assms)?)
qed

(* requalify interface lemmas which can't be locale assumptions due to free type variable *)
arch_requalify_facts
  ghost_relation_wrapper_lift
  ghost_relation_wrapper_lift'

end
