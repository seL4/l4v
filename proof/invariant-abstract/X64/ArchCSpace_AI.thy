(*
 * Copyright 2014, General Dynamics C4 Systems
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(*
X64-specific CSpace invariants
*)

theory ArchCSpace_AI
imports CSpace_AI
begin

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for CSpace_AI locale *)

lemma cte_at_length_limit:
  "\<lbrakk> cte_at p s; valid_objs s \<rbrakk> \<Longrightarrow> length (snd p) < word_bits - cte_level_bits"
  apply (simp add: cte_at_cases)
  apply (erule disjE)
   apply clarsimp
   apply (erule(1) valid_objsE)
   apply (clarsimp simp: valid_obj_def well_formed_cnode_n_def valid_cs_def valid_cs_size_def
                         length_set_helper)
   apply (drule arg_cong[where f="\<lambda>S. snd p \<in> S"])
   apply (simp add: domI)
  apply (clarsimp simp add: tcb_cap_cases_length word_bits_conv cte_level_bits_def)
  done

(* FIXME: move? *)
lemma getActiveIRQ_wp [Arch_assms]:
  "irq_state_independent_A P \<Longrightarrow>
   valid P (do_machine_op (getActiveIRQ in_kernel)) (\<lambda>_. P)"
  apply (simp add: getActiveIRQ_def do_machine_op_def split_def exec_gets
                   select_f_select[simplified liftM_def]
                   select_modify_comm gets_machine_state_modify)
  apply wp
  apply (clarsimp simp: irq_state_independent_A_def in_monad return_def split: if_splits)
  done

lemma weak_derived_valid_cap [Arch_assms]:
  "\<lbrakk> s \<turnstile> c; wellformed_cap c'; weak_derived c' c\<rbrakk> \<Longrightarrow> s \<turnstile> c'"
  apply (case_tac "c = c'", simp)
  apply (clarsimp simp: weak_derived_def)
  apply (clarsimp simp: copy_of_def split: if_split_asm)
  apply (auto simp: is_cap_simps same_object_as_def wellformed_cap_simps
                    valid_cap_def cap_aligned_def bits_of_def
                    aobj_ref_cases Let_def cap_asid_def
             split: cap.splits arch_cap.splits option.splits)
  done

lemma copy_obj_refs [Arch_assms]:
  "copy_of cap cap' \<Longrightarrow> obj_refs cap' = obj_refs cap"
  apply (cases cap)
  apply (auto simp: copy_of_def same_object_as_def is_cap_simps
                    aobj_ref_cases
             split: if_split_asm cap.splits arch_cap.splits)
  done

lemma weak_derived_cap_class[simp, Arch_assms]:
  "weak_derived cap src_cap \<Longrightarrow> cap_class cap = cap_class src_cap"
  apply (simp add:weak_derived_def)
  apply (auto simp:copy_of_def same_object_as_def is_cap_simps cap_asid_base_def
    split:if_splits cap.splits arch_cap.splits)
  done

lemma weak_derived_obj_refs [Arch_assms]:
  "weak_derived dcap cap \<Longrightarrow> obj_refs dcap = obj_refs cap"
  apply (cases dcap)
  by (clarsimp simp: is_cap_simps weak_derived_def copy_of_def
                             same_object_as_def aobj_ref_cases
                 split: if_split_asm cap.splits
      | auto split: arch_cap.splits)+

lemma weak_derived_obj_ref_of [Arch_assms]:
  "weak_derived dcap cap \<Longrightarrow> obj_ref_of dcap = obj_ref_of cap"
  apply (cases dcap)
  by (clarsimp simp: is_cap_simps weak_derived_def copy_of_def
                             same_object_as_def aobj_ref_cases
                 split: if_split_asm cap.splits
      | auto split: arch_cap.splits)+

lemma set_free_index_invs [Arch_assms]:
  "\<lbrace>\<lambda>s. (free_index_of cap \<le> idx \<and> is_untyped_cap cap \<and> idx \<le> 2^cap_bits cap) \<and>
        invs s \<and> cte_wp_at ((=) cap ) cref s\<rbrace>
   set_cap (free_index_update (\<lambda>_. idx) cap) cref
   \<lbrace>\<lambda>rv s'. invs s'\<rbrace>"
  apply (rule hoare_grab_asm)+
  apply (simp add:invs_def valid_state_def)
  apply (rule hoare_pre)
  apply (wp set_free_index_valid_pspace[where cap = cap] set_free_index_valid_mdb
            set_cap_idle update_cap_ifunsafe set_cap_no_new_ioports_arch_valid_arch_state)
  apply (simp add:valid_irq_node_def)
  apply wps
  apply (wp hoare_vcg_all_lift set_cap_irq_handlers set_cap.valid_vspace_obj set_cap_valid_arch_caps
            set_cap.valid_global_objs set_cap_irq_handlers cap_table_at_lift_valid set_cap_typ_at
            set_cap_cap_refs_respects_device_region_spec[where ptr = cref])
  apply (clarsimp simp:cte_wp_at_caps_of_state)
  apply (rule conjI,simp add:valid_pspace_def)
  apply (rule conjI,clarsimp simp:is_cap_simps)
  apply (rule conjI,rule ext,clarsimp simp: is_cap_simps)
  apply (clarsimp simp:is_cap_simps appropriate_cte_cap_def)
  apply (intro conjI)
       apply (clarsimp split:cap.splits)
      apply (drule(1) if_unsafe_then_capD[OF caps_of_state_cteD])
       apply clarsimp
      apply (simp add:ex_cte_cap_wp_to_def appropriate_cte_cap_def)
     apply (clarsimp dest!:valid_global_refsD2 simp:cap_range_def)
    apply (simp add:valid_irq_node_def)
   apply clarsimp
   apply (clarsimp simp:valid_irq_node_def)
   apply (clarsimp simp:no_cap_to_obj_with_diff_ref_def cte_wp_at_caps_of_state vs_cap_ref_def)
   apply (case_tac capa)
    apply (simp_all add:table_cap_ref_def)
    apply (rename_tac arch_cap)
    apply (case_tac arch_cap)
    apply simp_all
  apply (clarsimp simp:cap_refs_in_kernel_window_def
              valid_refs_def simp del:split_paired_All)
  apply (drule_tac x = cref in spec)
  apply (clarsimp simp:cte_wp_at_caps_of_state)
  apply (drule_tac x = ref in orthD2[rotated])
   apply (simp add: cap_range_def)+
  done

lemma unique_table_refs_upd_eqD:
  "\<lbrakk>ms a = Some b; obj_refs b = obj_refs b'; table_cap_ref b = table_cap_ref b'\<rbrakk>
   \<Longrightarrow> unique_table_refs (ms (a \<mapsto> b')) = unique_table_refs ms"
  unfolding unique_table_refs_def
  (* match up p and p' on both sides of equality *)
  apply (rule all_cong[where Q=\<top>, simplified])
  apply (rule all_cong[where Q=\<top>, simplified])
  by auto

lemma set_untyped_cap_as_full_valid_arch_caps [Arch_assms]:
  "\<lbrace>valid_arch_caps and cte_wp_at ((=) src_cap) src\<rbrace>
   set_untyped_cap_as_full src_cap cap src
   \<lbrace>\<lambda>ya. valid_arch_caps\<rbrace>"
  apply (clarsimp simp:valid_arch_caps_def set_untyped_cap_as_full_def)
  apply (intro conjI impI)
    apply (wp set_cap_valid_vs_lookup set_cap_valid_table_caps)
    apply (clarsimp simp del:fun_upd_apply simp:cte_wp_at_caps_of_state)
    apply (subst unique_table_refs_upd_eqD)
         apply ((simp add: is_cap_simps table_cap_ref_def)+)
      apply clarsimp
    apply (subst unique_table_caps_upd_eqD)
      apply simp+
    apply (clarsimp simp:is_cap_simps cte_wp_at_caps_of_state)+
  apply wp
  apply clarsimp
  done

lemma set_untyped_cap_as_full[wp, Arch_assms]:
  "\<lbrace>\<lambda>s. no_cap_to_obj_with_diff_ref a b s \<and> cte_wp_at ((=) src_cap) src s\<rbrace>
   set_untyped_cap_as_full src_cap cap src
   \<lbrace>\<lambda>rv s. no_cap_to_obj_with_diff_ref a b s\<rbrace>"
  apply (clarsimp simp:no_cap_to_obj_with_diff_ref_def)
  apply (wp hoare_vcg_ball_lift set_untyped_cap_as_full_cte_wp_at_neg)
  apply (clarsimp simp:cte_wp_at_caps_of_state)
  apply (drule_tac x=src in bspec, simp)
  apply (erule_tac x=src_cap in allE)
  apply (auto simp: table_cap_ref_def masked_as_full_def
             split: Structures_A.cap.splits arch_cap.splits option.splits
                    vmpage_size.splits)
  done

lemma is_derived_is_cap:
  "is_derived m p cap cap' \<Longrightarrow>
    (is_pg_cap cap = is_pg_cap cap')
  \<and> (is_pt_cap cap = is_pt_cap cap')
  \<and> (is_pd_cap cap = is_pd_cap cap')
  \<and> (is_ep_cap cap = is_ep_cap cap')
  \<and> (is_ntfn_cap cap = is_ntfn_cap cap')
  \<and> (is_cnode_cap cap = is_cnode_cap cap')
  \<and> (is_thread_cap cap = is_thread_cap cap')
  \<and> (is_zombie cap = is_zombie cap')
  \<and> (is_arch_cap cap = is_arch_cap cap')
  \<and> (cap_is_device cap = cap_is_device cap')"
  apply (clarsimp simp: is_derived_def is_derived_arch_def split: if_split_asm)
  apply (clarsimp simp: cap_master_cap_def is_cap_simps
    split: cap.splits arch_cap.splits)+
  done

(* FIXME: move to CSpace_I near lemma vs_lookup1_tcb_update *)
lemma vs_lookup_pages1_tcb_update:
  "kheap s p = Some (TCB t) \<Longrightarrow>
   vs_lookup_pages1 (s\<lparr>kheap := (kheap s)(p \<mapsto> TCB t')\<rparr>) = vs_lookup_pages1 s"
  by (clarsimp simp: vs_lookup_pages1_def obj_at_def vs_refs_pages_def
             intro!: set_eqI)

(* FIXME: move to CSpace_I near lemma vs_lookup_tcb_update *)
lemma vs_lookup_pages_tcb_update:
  "kheap s p = Some (TCB t) \<Longrightarrow>
   vs_lookup_pages (s\<lparr>kheap := (kheap s)(p \<mapsto> TCB t')\<rparr>) = vs_lookup_pages s"
  by (clarsimp simp add: vs_lookup_pages_def vs_lookup_pages1_tcb_update)

(* FIXME: move to CSpace_I near lemma vs_lookup1_cnode_update *)
lemma vs_lookup_pages1_cnode_update:
  "kheap s p = Some (CNode n cs) \<Longrightarrow>
   vs_lookup_pages1 (s\<lparr>kheap := (kheap s)(p \<mapsto> CNode m cs')\<rparr>) =
   vs_lookup_pages1 s"
  by (clarsimp simp: vs_lookup_pages1_def obj_at_def vs_refs_pages_def
             intro!: set_eqI)

(* FIXME: move to CSpace_I near lemma vs_lookup_cnode_update *)
lemma vs_lookup_pages_cnode_update:
  "kheap s p = Some (CNode n cs) \<Longrightarrow>
   vs_lookup_pages (s\<lparr>kheap := (kheap s)(p \<mapsto> CNode n cs')\<rparr>) = vs_lookup_pages s"
  by (clarsimp simp: vs_lookup_pages_def
              dest!: vs_lookup_pages1_cnode_update[where m=n and cs'=cs'])

lemma set_untyped_cap_as_full_not_reachable_pg_cap[wp]:
  "\<lbrace>\<lambda>s. \<not> reachable_pg_cap cap' s\<rbrace>
   set_untyped_cap_as_full src_cap cap src
   \<lbrace>\<lambda>rv s. \<not> reachable_pg_cap cap' s\<rbrace>"
  apply (clarsimp simp: set_untyped_cap_as_full_def set_cap_def split_def
                        set_object_def)
  apply (wp get_object_wp | wpc)+
  apply (clarsimp simp: obj_at_def simp del: fun_upd_apply)
  apply (auto simp: obj_at_def reachable_pg_cap_def is_cap_simps
                    vs_lookup_pages_cnode_update vs_lookup_pages_tcb_update)
  done

lemma table_cap_ref_eq_rewrite:
  "\<lbrakk>cap_master_cap cap = cap_master_cap capa; is_pg_cap cap \<or> vs_cap_ref cap = vs_cap_ref capa\<rbrakk>
   \<Longrightarrow> table_cap_ref cap = table_cap_ref capa"
  apply (frule cap_master_cap_pg_cap)
  apply (case_tac "is_pg_cap cap")
    apply (clarsimp simp:is_cap_simps table_cap_ref_def vs_cap_ref_to_table_cap_ref cap_master_cap_pg_cap)+
  done

lemma is_derived_cap_asid_issues:
  "is_derived m p cap cap'
      \<Longrightarrow> (is_vspace_table_cap cap \<longrightarrow> cap_asid cap \<noteq> None)
             \<and> (is_pg_cap cap \<or> (vs_cap_ref cap = vs_cap_ref cap'))"
   unfolding is_derived_def
   apply (cases "is_derived_arch cap cap'")
    apply (erule is_derived_cap_arch_asid_issues)
    apply (clarsimp split: if_split_asm)+
   done

lemma is_derived_is_same_vspace_table_type:
  "is_derived m p cap cap' \<Longrightarrow>
    is_pt_cap cap = is_pt_cap cap' \<and> is_pd_cap cap = is_pd_cap cap' \<and>
    is_pdpt_cap cap = is_pdpt_cap cap' \<and> is_pml4_cap cap = is_pml4_cap cap'"
  apply (clarsimp simp: is_derived_def split: if_split_asm)
  apply (clarsimp simp: cap_master_cap_def is_vspace_table_cap_defs
                 split: cap.splits arch_cap.splits)+
  done

lemma cap_insert_valid_arch_caps [Arch_assms]:
  "\<lbrace>valid_arch_caps and (\<lambda>s. cte_wp_at (is_derived (cdt s) src cap) src s)\<rbrace>
     cap_insert cap src dest
   \<lbrace>\<lambda>rv. valid_arch_caps\<rbrace>"
  apply (simp add: cap_insert_def)
  apply (rule hoare_pre)
   apply (wp set_cap_valid_arch_caps get_cap_wp set_untyped_cap_as_full_valid_arch_caps
               | simp split del: if_split)+
      apply (wp hoare_vcg_all_lift hoare_vcg_imp_lift set_untyped_cap_as_full_cte_wp_at_neg
                set_untyped_cap_as_full_is_final_cap'_neg set_untyped_cap_as_full_cte_wp_at hoare_vcg_ball_lift
                hoare_vcg_ex_lift hoare_vcg_disj_lift | wps)+
       apply (wp set_untyped_cap_as_full_obj_at_impossible,
             (wp hoare_vcg_all_lift hoare_vcg_imp_lift set_untyped_cap_as_full_cte_wp_at_neg
                 set_untyped_cap_as_full_is_final_cap'_neg hoare_vcg_ball_lift
                 hoare_vcg_ex_lift | wps)+)
       apply (wp set_untyped_cap_as_full_obj_at_impossible,
             (wp hoare_vcg_all_lift hoare_vcg_imp_lift set_untyped_cap_as_full_cte_wp_at_neg
                 set_untyped_cap_as_full_is_final_cap'_neg hoare_vcg_ball_lift
                 hoare_vcg_ex_lift | wps)+)
       apply (wp set_untyped_cap_as_full_obj_at_impossible,
             (wp hoare_vcg_all_lift hoare_vcg_imp_lift set_untyped_cap_as_full_cte_wp_at_neg
                 set_untyped_cap_as_full_is_final_cap'_neg hoare_vcg_ball_lift
                 hoare_vcg_ex_lift | wps)+)
       apply (wp set_untyped_cap_as_full_obj_at_impossible,
             (wp hoare_vcg_all_lift hoare_vcg_imp_lift set_untyped_cap_as_full_cte_wp_at_neg
                 set_untyped_cap_as_full_is_final_cap'_neg hoare_vcg_ball_lift
                 hoare_vcg_ex_lift | wps)+)
        apply (rule hoare_strengthen_post)
         prefer 2
         apply (erule iffD2[OF caps_of_state_cteD'])
        apply (wp set_untyped_cap_as_full_cte_wp_at hoare_vcg_all_lift hoare_vcg_imp_lift
                  set_untyped_cap_as_full_cte_wp_at_neg hoare_vcg_ex_lift | clarsimp)+
        apply (rule hoare_strengthen_post)
         prefer 2
         apply (erule iffD2[OF caps_of_state_cteD'])
        apply (wp set_untyped_cap_as_full_cte_wp_at hoare_vcg_all_lift hoare_vcg_imp_lift
                  set_untyped_cap_as_full_cte_wp_at_neg hoare_vcg_ex_lift | clarsimp)+
        apply (rule hoare_strengthen_post)
         prefer 2
         apply (erule iffD2[OF caps_of_state_cteD'])
        apply (wp set_untyped_cap_as_full_cte_wp_at hoare_vcg_all_lift hoare_vcg_imp_lift
                  set_untyped_cap_as_full_cte_wp_at_neg hoare_vcg_ex_lift | clarsimp)+
       apply (rule hoare_strengthen_post)
        prefer 2
        apply (erule iffD2[OF caps_of_state_cteD'])
       apply (wp set_untyped_cap_as_full_cte_wp_at hoare_vcg_all_lift hoare_vcg_imp_lift
                  set_untyped_cap_as_full_cte_wp_at_neg hoare_vcg_ex_lift | clarsimp)+
     apply (wp get_cap_wp)+
  apply (intro conjI allI impI disj_subst; clarsimp)
           defer
           apply (clarsimp simp:valid_arch_caps_def cte_wp_at_caps_of_state)
           apply (drule(1) unique_table_refs_no_cap_asidD)
           apply (frule is_derived_obj_refs)
           apply (frule is_derived_cap_asid_issues)
           apply (frule is_derived_is_cap)
           apply (clarsimp simp: no_cap_to_obj_with_diff_ref_def Ball_def
                            del: disjCI dest!: derived_cap_master_cap_eq)
           apply (drule table_cap_ref_eq_rewrite; solves \<open>clarsimp\<close>)
          apply (clarsimp simp:empty_table_caps_of valid_arch_caps_def)
          apply (frule(1) valid_table_capsD; clarsimp simp: cte_wp_at_caps_of_state)
            apply (clarsimp simp: is_derived_is_same_vspace_table_type)
           apply (frule is_derived_cap_asid_issues)
           apply (clarsimp simp:is_cap_simps)
          apply (frule is_derived_obj_refs)
          apply (drule_tac x = x in bspec; fastforce)
         apply (clarsimp simp:empty_table_caps_of valid_arch_caps_def)
         apply (frule(1) valid_table_capsD; clarsimp simp: cte_wp_at_caps_of_state)
           apply (clarsimp simp: is_derived_is_same_vspace_table_type)
          apply (frule is_derived_cap_asid_issues)
          apply (clarsimp simp:is_cap_simps)
         apply (frule is_derived_obj_refs)
         apply (drule_tac x = x in bspec; fastforce)
        apply (clarsimp simp:empty_table_caps_of valid_arch_caps_def)
        apply (frule(1) valid_table_capsD; clarsimp simp: cte_wp_at_caps_of_state)
          apply (clarsimp simp: is_derived_is_same_vspace_table_type)
         apply (frule is_derived_cap_asid_issues)
         apply (clarsimp simp:is_cap_simps)
        apply (frule is_derived_obj_refs)
        apply (drule_tac x = x in bspec; fastforce)
       apply (clarsimp simp:empty_table_caps_of valid_arch_caps_def)
       apply (frule(1) valid_table_capsD; clarsimp simp: cte_wp_at_caps_of_state)
         apply (clarsimp simp: is_derived_is_same_vspace_table_type)
        apply (frule is_derived_cap_asid_issues)
        apply (clarsimp simp:is_cap_simps)
       apply (frule is_derived_obj_refs)
       apply (drule_tac x = x in bspec; fastforce)
      apply (clarsimp simp:is_cap_simps cte_wp_at_caps_of_state)
      apply (frule is_derived_is_same_vspace_table_type)
      apply (frule is_derived_obj_refs)
      apply (frule is_derived_cap_asid_issues)
      apply (clarsimp simp: is_cap_simps valid_arch_caps_def cap_master_cap_def
                            is_derived_def is_derived_arch_def)
      apply (drule_tac ptr = src and ptr' = "(x,xa)" in unique_table_capsD)
           apply (simp add:is_cap_simps)+
     apply (clarsimp simp:is_cap_simps cte_wp_at_caps_of_state)
     apply (frule is_derived_is_same_vspace_table_type)
     apply (frule is_derived_obj_refs)
     apply (frule is_derived_cap_asid_issues)
     apply (clarsimp simp: is_cap_simps valid_arch_caps_def cap_master_cap_def
                           is_derived_def is_derived_arch_def)
     apply (drule_tac ptr = src and ptr' = "(x,xa)" in unique_table_capsD)
          apply (simp add:is_cap_simps)+
    apply (clarsimp simp:is_cap_simps cte_wp_at_caps_of_state)
    apply (frule is_derived_is_same_vspace_table_type)
    apply (frule is_derived_obj_refs)
    apply (frule is_derived_cap_asid_issues)
    apply (clarsimp simp: is_cap_simps valid_arch_caps_def cap_master_cap_def
                          is_derived_def is_derived_arch_def)
    apply (drule_tac ptr = src and ptr' = "(x,xa)" in unique_table_capsD)
         apply (simp add:is_cap_simps)+
   apply (clarsimp simp:is_cap_simps cte_wp_at_caps_of_state)
   apply (frule is_derived_is_same_vspace_table_type)
   apply (frule is_derived_obj_refs)
   apply (frule is_derived_cap_asid_issues)
   apply (clarsimp simp: is_cap_simps valid_arch_caps_def cap_master_cap_def
                         is_derived_def is_derived_arch_def)
   apply (drule_tac ptr = src and ptr' = "(x,xa)" in unique_table_capsD)
        apply (simp add:is_cap_simps)+

  apply (auto simp:cte_wp_at_caps_of_state)
  done

crunch update_cdt
  for valid_ioports[wp]: "valid_ioports"

lemma set_untyped_cap_as_full_ioports:
  "\<lbrace>valid_ioports and (\<lambda>s. cte_wp_at ((=) src_cap) src s)\<rbrace>
     set_untyped_cap_as_full src_cap cap src
   \<lbrace>\<lambda>rv. valid_ioports\<rbrace>"
  apply (simp add: set_untyped_cap_as_full_def split del: if_splits)
  apply (wpsimp wp: set_cap_ioports_no_new_ioports)
  by (auto simp: cte_wp_at_caps_of_state cap_ioports_def is_cap_simps)

lemma cap_ioports_masked_as_full[simp]:
  "cap_ioports (masked_as_full c c') = cap_ioports c"
  by (clarsimp simp: masked_as_full_def cap_ioports_def split: cap.splits)

lemmas cap_ioports_simps[simp] = cap_ioports_def[split_simps cap.split arch_cap.split]

lemma set_untyped_cap_as_full_gross_ioports:
   "\<lbrace>\<lambda>s. cte_wp_at (\<lambda>cap'. safe_ioport_insert cap cap' s) dest s\<rbrace>
            set_untyped_cap_as_full src_cap cap src
    \<lbrace>\<lambda>rv s. cte_wp_at (\<lambda>cap'. safe_ioport_insert cap cap' s) dest s\<rbrace>"
  apply (case_tac cap; simp add: set_untyped_cap_as_full_def safe_ioport_insert_def)
  by (wpsimp)

lemma valid_ioports_issuedD:
  "\<lbrakk>valid_ioports s; caps_of_state s src = Some cap\<rbrakk>
       \<Longrightarrow> cap_ioports cap \<subseteq> issued_ioports (arch_state s)"
  by (auto simp: valid_ioports_def all_ioports_issued_def)

lemma cap_insert_derived_ioports:
  "\<lbrace>valid_ioports and (\<lambda>s. cte_wp_at (is_derived (cdt s) src cap) src s)\<rbrace>
     cap_insert cap src dest
   \<lbrace>\<lambda>rv. valid_ioports\<rbrace>"
  apply (simp add: cap_insert_def)
  apply (wp get_cap_wp set_cap_ioports_safe set_untyped_cap_as_full_ioports
            set_untyped_cap_as_full_gross_ioports
         | wpc | simp split del: if_splits)+
  apply (rule impI, erule exE, rule impI)
  apply (clarsimp simp: cte_wp_at_caps_of_state is_derived_def is_derived_arch_def
                        cap_master_cap_def is_cap_simps safe_ioport_insert_def
                 split: cap.splits arch_cap.splits if_split_asm)
  apply (rule conjI)
   apply clarsimp
   apply (drule_tac cap'=cap'' and cap=cap in valid_ioportsD, simp+)
  apply (drule_tac cap=cap in valid_ioports_issuedD, simp+)
  done

lemma is_derived_not_ioport_control:
  "is_derived (cdt s) src cap cap' \<Longrightarrow> cap \<noteq> ArchObjectCap IOPortControlCap"
  by (clarsimp simp add: is_derived_def is_derived_arch_def split: if_splits)

lemma cap_insert_derived_ioport_control:
  "\<lbrace>ioport_control_unique and (\<lambda>s. cte_wp_at (is_derived (cdt s) src cap) src s)\<rbrace>
     cap_insert cap src dest
   \<lbrace>\<lambda>rv. ioport_control_unique\<rbrace>"
  unfolding cap_insert_def set_untyped_cap_as_full_def
  apply (wpsimp wp: get_cap_wp)
  apply (auto dest!: is_derived_not_ioport_control
              simp: cte_wp_at_caps_of_state ioport_control_unique_def is_cap_simps)
  done

lemma cap_insert_derived_valid_arch_state[Arch_assms]:
  "\<lbrace>valid_arch_state and (\<lambda>s. cte_wp_at (is_derived (cdt s) src cap) src s)\<rbrace>
   cap_insert cap src dest
   \<lbrace>\<lambda>rv. valid_arch_state \<rbrace>"
  by (wp valid_arch_state_lift_ioports_aobj_at cap_insert_aobj_at cap_insert_derived_ioports
         cap_insert_derived_ioport_control)+
     (simp add: cap_insert_aobj_at valid_arch_state_def)

lemma cap_insert_simple_ioports:
  "\<lbrace>valid_ioports and (\<lambda>s. cte_wp_at (\<lambda>cap'. safe_ioport_insert cap cap' s) dest s) and
        K (is_simple_cap cap \<and> \<not>is_ap_cap cap)\<rbrace>
   cap_insert cap src dest
   \<lbrace>\<lambda>rv. valid_ioports\<rbrace>"
  apply (simp add: cap_insert_def)
  apply (wp get_cap_wp set_cap_ioports_safe set_untyped_cap_as_full_ioports
            set_untyped_cap_as_full_gross_ioports
         | wpc | simp split del: if_splits)+
  done

lemma cap_insert_simple_ioport_control:
  "\<lbrace>ioport_control_unique and K (is_simple_cap cap)\<rbrace>
   cap_insert cap src dest
   \<lbrace>\<lambda>rv. ioport_control_unique\<rbrace>"
  unfolding cap_insert_def set_untyped_cap_as_full_def
  by (wpsimp wp: get_cap_wp)
     (auto simp: cte_wp_at_caps_of_state is_simple_cap_def ioport_control_unique_def)

lemma cap_insert_simple_valid_arch_state:
  "\<lbrace>valid_arch_state and (\<lambda>s. cte_wp_at (\<lambda>cap'. safe_ioport_insert cap cap' s) dest s) and
    K (is_simple_cap cap \<and> \<not>is_ap_cap cap)\<rbrace>
   cap_insert cap src dest
   \<lbrace>\<lambda>rv. valid_arch_state\<rbrace>"
  by (wp valid_arch_state_lift_ioports_aobj_at cap_insert_aobj_at cap_insert_simple_ioports
         cap_insert_simple_ioport_control)+
     (simp add: valid_arch_state_def)

end


global_interpretation cap_insert_crunches?: cap_insert_crunches .


context Arch begin arch_global_naming

lemma cap_insert_cap_refs_in_kernel_window[wp, Arch_assms]:
  "\<lbrace>cap_refs_in_kernel_window
          and cte_wp_at (\<lambda>c. cap_range cap \<subseteq> cap_range c) src\<rbrace>
     cap_insert cap src dest
   \<lbrace>\<lambda>rv. cap_refs_in_kernel_window\<rbrace>"
  apply (simp add: cap_insert_def set_untyped_cap_as_full_def)
  apply (wp get_cap_wp | simp split del: if_split)+
  apply (clarsimp simp: cte_wp_at_caps_of_state is_derived_def)
  apply (frule(1) cap_refs_in_kernel_windowD[where ptr=src])
  apply auto
  done


lemma mask_cap_valid[simp, Arch_assms]:
  "s \<turnstile> c \<Longrightarrow> s \<turnstile> mask_cap R c"
  apply (cases c, simp_all add: valid_cap_def mask_cap_def
                             cap_rights_update_def
                             cap_aligned_def
                             acap_rights_update_def split:bool.splits)
  using valid_validate_vm_rights[simplified valid_vm_rights_def]
  apply (rename_tac arch_cap)
  by (case_tac arch_cap, simp_all)

lemma mask_cap_objrefs[simp, Arch_assms]:
  "obj_refs (mask_cap rs cap) = obj_refs cap"
  by (cases cap, simp_all add: mask_cap_def cap_rights_update_def
                               acap_rights_update_def
                        split: arch_cap.split bool.splits)


lemma mask_cap_zobjrefs[simp, Arch_assms]:
  "zobj_refs (mask_cap rs cap) = zobj_refs cap"
  by (cases cap, simp_all add: mask_cap_def cap_rights_update_def
                               acap_rights_update_def
                        split: arch_cap.split bool.splits)


lemma derive_cap_valid_cap [Arch_assms]:
  "\<lbrace>valid_cap cap\<rbrace> derive_cap slot cap \<lbrace>valid_cap\<rbrace>,-"
  apply (simp add: derive_cap_def)
  apply (rule hoare_pre)
   apply (wpc, (wp arch_derive_cap_valid_cap | simp)+)
  apply auto
  done


lemma valid_cap_update_rights[simp, Arch_assms]:
  "valid_cap cap s \<Longrightarrow> valid_cap (cap_rights_update cr cap) s"
  apply (case_tac cap,
         simp_all add: cap_rights_update_def valid_cap_def cap_aligned_def
                       acap_rights_update_def split:bool.splits)
  using valid_validate_vm_rights[simplified valid_vm_rights_def]
  apply (rename_tac arch_cap)
  apply (case_tac arch_cap, simp_all)
  done


lemma update_cap_data_validI [Arch_assms]:
  "s \<turnstile> cap \<Longrightarrow> s \<turnstile> update_cap_data p d cap"
  apply (cases cap)
  apply (simp_all add: is_cap_defs update_cap_data_def Let_def split_def)
     apply (simp add: valid_cap_def cap_aligned_def)
    apply (simp add: valid_cap_def cap_aligned_def)
   apply (simp add: the_cnode_cap_def valid_cap_def cap_aligned_def word_bits_def)
  apply (rename_tac arch_cap)
  apply (case_tac arch_cap;
         clarsimp simp: is_cap_defs arch_update_cap_data_def Let_def valid_cap_def cap_aligned_def)
  done


lemma tcb_cnode_index_def2 [Arch_assms]:
  "tcb_cnode_index n = nat_to_cref 3 n"
  apply (simp add: tcb_cnode_index_def nat_to_cref_def)
  apply (rule nth_equalityI)
   apply (simp add: word_bits_def)
  apply (fastforce simp: to_bl_nth word_size word_bits_def)
  done


lemma ex_nonz_tcb_cte_caps [Arch_assms]:
  "\<lbrakk>ex_nonz_cap_to t s; tcb_at t s; valid_objs s; ref \<in> dom tcb_cap_cases\<rbrakk>
   \<Longrightarrow> ex_cte_cap_wp_to (appropriate_cte_cap cp) (t, ref) s"
  apply (clarsimp simp: ex_nonz_cap_to_def ex_cte_cap_wp_to_def
                        cte_wp_at_caps_of_state)
  apply (subgoal_tac "s \<turnstile> cap")
   apply (rule_tac x=a in exI, rule_tac x=ba in exI)
   apply (clarsimp simp: valid_cap_def obj_at_def
                         is_obj_defs dom_def
                         appropriate_cte_cap_def
                  split: cap.splits arch_cap.split_asm if_splits)
  apply (clarsimp simp: caps_of_state_valid_cap)
  done


lemma no_cap_to_obj_with_diff_ref_triv:
  "\<lbrakk> valid_objs s; valid_cap cap s;
     \<not> is_pt_cap cap; \<not> is_pd_cap cap; \<not> is_pdpt_cap cap; \<not> is_pml4_cap cap;
     table_cap_ref cap = None \<rbrakk>
      \<Longrightarrow> no_cap_to_obj_with_diff_ref cap S s"
  apply (clarsimp simp add: no_cap_to_obj_with_diff_ref_def)
  apply (drule(1) cte_wp_at_valid_objs_valid_cap)
  apply (clarsimp simp: table_cap_ref_def valid_cap_def
                        obj_at_def is_ep is_ntfn is_tcb is_cap_table
                        a_type_def is_cap_simps
                 split: cap.split_asm arch_cap.split_asm
                        if_split_asm option.split_asm)
  done


lemma setup_reply_master_arch_caps[wp, Arch_assms]:
  "\<lbrace>valid_arch_caps and tcb_at t and valid_objs and pspace_aligned\<rbrace>
     setup_reply_master t
   \<lbrace>\<lambda>rv. valid_arch_caps\<rbrace>"
  apply (simp add: setup_reply_master_def)
  apply (wp set_cap_valid_arch_caps get_cap_wp)
  apply (clarsimp simp: cte_wp_at_caps_of_state is_vspace_table_cap_defs vs_cap_ref_def)
  apply (rule no_cap_to_obj_with_diff_ref_triv,
         simp_all add: is_cap_simps table_cap_ref_def)
  apply (simp add: valid_cap_def cap_aligned_def word_bits_def)
  apply (clarsimp simp: obj_at_def is_tcb dest!: pspace_alignedD)
  done


lemma setup_reply_master_cap_refs_in_kernel_window[wp, Arch_assms]:
  "\<lbrace>cap_refs_in_kernel_window and tcb_at t and pspace_in_kernel_window\<rbrace>
      setup_reply_master t
   \<lbrace>\<lambda>rv. cap_refs_in_kernel_window\<rbrace>"
  apply (simp add: setup_reply_master_def)
  apply (wp get_cap_wp)
  apply (clarsimp simp: pspace_in_kernel_window_def obj_at_def
                        cap_range_def)
  done


(* FIXME: prove same_region_as_def2 instead or change def *)
lemma same_region_as_Untyped2 [Arch_assms]:
  "\<lbrakk> is_untyped_cap pcap; same_region_as pcap cap \<rbrakk> \<Longrightarrow>
  (is_physical cap \<and> cap_range cap \<noteq> {} \<and> cap_range cap \<subseteq> cap_range pcap)"
  by (fastforce simp: is_cap_simps cap_range_def is_physical_def arch_is_physical_def
               split: cap.splits arch_cap.splits)

lemma same_region_as_cap_class [Arch_assms]:
  shows "same_region_as a b \<Longrightarrow> cap_class a = cap_class b"
  apply (case_tac a)
             apply (fastforce simp: cap_range_def arch_is_physical_def is_cap_simps
                                    is_physical_def is_irq_control_descendant_def
                              split: cap.splits arch_cap.splits)+
  apply (clarsimp split: cap.splits)
  apply (rename_tac arch_cap arch_capa)
  apply (case_tac arch_cap; case_tac arch_capa; clarsimp)
  done

lemma cap_insert_simple_arch_caps_no_ap:
  "\<lbrace>valid_arch_caps and (\<lambda>s. cte_wp_at (safe_parent_for (cdt s) src cap) src s)
             and no_cap_to_obj_with_diff_ref cap {dest} and K (is_simple_cap cap \<and> \<not>is_ap_cap cap)\<rbrace>
     cap_insert cap src dest
   \<lbrace>\<lambda>rv. valid_arch_caps\<rbrace>"
  apply (simp add: cap_insert_def)
  apply (wp set_cap_valid_arch_caps set_untyped_cap_as_full_valid_arch_caps get_cap_wp
    | simp split del: if_split)+
  apply (wp hoare_vcg_all_lift hoare_vcg_conj_lift hoare_vcg_imp_lift hoare_vcg_ball_lift hoare_vcg_disj_lift
    set_untyped_cap_as_full_cte_wp_at_neg set_untyped_cap_as_full_is_final_cap'_neg
    set_untyped_cap_as_full_empty_table_at hoare_vcg_ex_lift
    set_untyped_cap_as_full_caps_of_state_diff[where dest=dest]
    | wps)+
  apply (wp get_cap_wp)+
  apply (clarsimp simp: cte_wp_at_caps_of_state)
  by (auto simp: is_simple_cap_def[simplified is_simple_cap_arch_def] is_cap_simps)

lemma setup_reply_master_ioports[wp]:
  "\<lbrace>valid_ioports\<rbrace> setup_reply_master c \<lbrace>\<lambda>rv. valid_ioports\<rbrace>"
  apply (wpsimp simp: setup_reply_master_def wp: set_cap_ioports_no_new_ioports get_cap_wp)
  by (clarsimp simp: cte_wp_at_caps_of_state)

lemma setup_reply_master_arch_ioport_control[wp]:
  "setup_reply_master t \<lbrace>ioport_control_unique\<rbrace>"
  unfolding setup_reply_master_def
  by (wpsimp wp: get_cap_wp simp: ioport_control_unique_def)

lemma setup_reply_master_arch[Arch_assms]:
  "setup_reply_master t \<lbrace> valid_arch_state \<rbrace>"
  by (wp valid_arch_state_lift_ioports_typ_at setup_reply_master_ioports)+
     (auto simp: valid_arch_state_def)

lemmas CSpace_AI_assms = Arch_assms (* extract accumulated assumptions *)

end


global_interpretation CSpace_AI?: CSpace_AI
  proof goal_cases
  case 1 show ?case by (unfold_locales; (fact X64.CSpace_AI_assms)?)
  qed


context Arch begin arch_global_naming

lemma cap_insert_simple_invs:
  "\<lbrace>invs and valid_cap cap and tcb_cap_valid cap dest and
    ex_cte_cap_wp_to (appropriate_cte_cap cap) dest and
    cte_wp_at (\<lambda>c. is_untyped_cap c \<longrightarrow> usable_untyped_range c = {}) src and
    cte_wp_at (\<lambda>c. c = cap.NullCap) dest and
    no_cap_to_obj_with_diff_ref cap {dest} and
    (\<lambda>s. cte_wp_at (safe_parent_for (cdt s) src cap) src s) and
    K (is_simple_cap cap \<and> \<not>is_ap_cap cap) and (\<lambda>s. \<forall>irq \<in> cap_irqs cap. irq_issued irq s)
    and (\<lambda>s. cte_wp_at (\<lambda>c. safe_ioport_insert cap c s) dest s)\<rbrace>
  cap_insert cap src dest \<lbrace>\<lambda>rv. invs\<rbrace>"
  supply cap_insert_derived_valid_arch_state[wp del]
  apply (simp add: invs_def valid_state_def valid_pspace_def)
  apply (rule hoare_pre)
   apply (wp cap_insert_simple_mdb cap_insert_iflive
             cap_insert_zombies cap_insert_ifunsafe cap_insert_simple_valid_arch_state
             cap_insert_valid_global_refs cap_insert_idle
             valid_irq_node_typ cap_insert_simple_arch_caps_no_ap)
  apply (clarsimp simp: is_simple_cap_def cte_wp_at_caps_of_state)
  apply (frule safe_parent_cap_range)
  apply simp
  apply (rule conjI)
   prefer 2
   apply (clarsimp simp: is_cap_simps safe_parent_for_def)
  apply (clarsimp simp: cte_wp_at_caps_of_state)
  apply (drule_tac p="(a,b)" in caps_of_state_valid_cap, fastforce)
  apply (clarsimp dest!: is_cap_simps [THEN iffD1])
  apply (auto simp add: valid_cap_def [where c="cap.Zombie a b x" for a b x]
              dest: obj_ref_is_tcb obj_ref_is_cap_table split: option.splits)
  done

lemmas is_derived_def = is_derived_def[simplified is_derived_arch_def]
lemma set_cap_kernel_window_simple:
  "\<lbrace>\<lambda>s. cap_refs_in_kernel_window s
      \<and> cte_wp_at (\<lambda>cap'. cap_range cap' = cap_range cap) ptr s\<rbrace>
     set_cap cap ptr
   \<lbrace>\<lambda>rv. cap_refs_in_kernel_window\<rbrace>"
  apply (wp X64.set_cap_cap_refs_in_kernel_window)
  apply (clarsimp simp: cte_wp_at_caps_of_state
                        X64.cap_refs_in_kernel_windowD)
  done

crunch arch_post_cap_deletion
  for pred_tcb_at[wp]: "pred_tcb_at proj P t"
  and valid_objs[wp]: valid_objs
  and cte_wp_at[wp]: "\<lambda>s. P (cte_wp_at P' p s)"
  and caps_of_state[wp]: "\<lambda>s. P (caps_of_state s)"
  and irq_node[wp]: "\<lambda>s. P (interrupt_irq_node s)"
  and cur_thread[wp]:  "\<lambda>s. P (cur_thread s)"
  and state_refs_of[wp]: "\<lambda>s. P (state_refs_of s)"
  and mdb_inv[wp]: "\<lambda>s. P (cdt s)"
  and valid_list[wp]: valid_list

lemma valid_vspace_objs_io_ports_update_inv[iff]:
    "valid_vspace_objs (s\<lparr>arch_state := x64_allocated_io_ports_update f (arch_state s)\<rparr>) = valid_vspace_objs s"
  by (clarsimp simp: valid_vspace_objs_def vs_lookup_def vs_lookup1_def)

lemma valid_vs_lookup_io_ports_update_inv[iff]:
    "valid_vs_lookup (s\<lparr>arch_state := x64_allocated_io_ports_update f (arch_state s)\<rparr>) = valid_vs_lookup s"
  by (clarsimp simp: valid_vs_lookup_def vs_lookup_pages_def vs_lookup_pages1_def)

lemma valid_table_caps_io_ports_update_inv[iff]:
    "valid_table_caps (s\<lparr>arch_state := x64_allocated_io_ports_update f (arch_state s)\<rparr>) = valid_table_caps s"
  by (clarsimp simp: valid_table_caps_def second_level_tables_def )

definition
  "clearable_ioport_range cap cs \<equiv> (\<forall>cap' \<in> ran cs. cap_ioports cap \<inter> cap_ioports cap' = {})"

lemma set_ioport_mask_invs:
  "\<lbrace>invs and (\<lambda>s. \<not>b \<longrightarrow> clearable_ioport_range (ArchObjectCap (IOPortCap f l)) (caps_of_state s))\<rbrace>
     set_ioport_mask f l b
   \<lbrace>\<lambda>rv. invs\<rbrace>"
  apply (clarsimp simp: set_ioport_mask_def)
  apply wpsimp
  apply (clarsimp simp: invs_def valid_state_def valid_global_refs_def global_refs_def valid_arch_state_def
                        valid_irq_node_def valid_irq_states_def valid_machine_state_def valid_arch_caps_def
                         valid_global_objs_def valid_asid_map_def valid_kernel_mappings_def
                        second_level_tables_def global_table_refs_def)
  apply (rule conjI)
   apply (clarsimp simp: valid_ioports_def all_ioports_issued_def)
   apply (drule_tac x=cap in bspec, assumption)
   apply (clarsimp simp: subset_eq issued_ioports_def clearable_ioport_range_def)
   apply (case_tac b; simp)
   apply (erule ranE)
   apply (drule_tac x=cap in bspec, fastforce simp: ran_def)
   apply fastforce
  apply (clarsimp simp: valid_cur_fpu_defs)
  done

definition
  "arch_post_cap_delete_pre \<equiv> clearable_ioport_range"

lemma arch_post_cap_deletion_invs:
  "\<lbrace>invs and (\<lambda>s. arch_post_cap_delete_pre (ArchObjectCap c) (caps_of_state s))\<rbrace> arch_post_cap_deletion c \<lbrace>\<lambda>rv. invs\<rbrace>"
  by (wpsimp simp: arch_post_cap_deletion_def free_ioport_range_def arch_post_cap_delete_pre_def
               wp: set_ioport_mask_invs)

lemma set_cap_valid_arch_caps_simple:
  "\<lbrace>\<lambda>s. valid_arch_caps s
      \<and> valid_objs s
      \<and> cte_wp_at (Not o is_arch_cap) ptr s
      \<and> (obj_refs cap \<noteq> {} \<longrightarrow> s \<turnstile> cap)
      \<and> \<not> (is_arch_cap cap)\<rbrace>
     set_cap cap ptr
   \<lbrace>\<lambda>rv. valid_arch_caps\<rbrace>"
  supply vs_cap_ref_arch_def[simp del] table_cap_ref_arch_def[simp del]
  apply (wp X64.set_cap_valid_arch_caps)
  apply (clarsimp simp: cte_wp_at_caps_of_state)
  apply (frule(1) caps_of_state_valid_cap)
  apply (rename_tac cap')
  apply (subgoal_tac "\<forall>x \<in> {cap, cap'}. \<not> X64.is_pt_cap x \<and> \<not> X64.is_pd_cap x \<and> \<not> X64.is_pdpt_cap x \<and> \<not> X64.is_pml4_cap x")
   apply simp
   apply (rule conjI)
    apply (clarsimp simp: X64.vs_cap_ref_def Invariants_AI.is_cap_simps)
   apply (erule impCE)
    apply (clarsimp simp: no_cap_to_obj_with_diff_ref_def
                          cte_wp_at_caps_of_state
                          X64.obj_ref_none_no_asid)
   apply (rule X64.no_cap_to_obj_with_diff_ref_triv, simp_all)
   apply (rule ccontr, clarsimp simp: X64.table_cap_ref_def Invariants_AI.is_cap_simps )
  apply (auto simp: X64.is_cap_simps)
  done

end

end
