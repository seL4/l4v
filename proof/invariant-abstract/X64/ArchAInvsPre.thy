(*
 * Copyright 2014, General Dynamics C4 Systems
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

theory ArchAInvsPre
imports AInvsPre
begin

context Arch begin arch_global_naming

definition
  "kernel_mappings \<equiv> {x. x \<ge> pptr_base}"

lemma kernel_mappings_slots_eq:
  "canonical_address p \<Longrightarrow> p \<in> kernel_mappings \<longleftrightarrow> ucast (p >> pml4_shift_bits) \<in> kernel_mapping_slots"
  apply (simp add: kernel_mappings_def kernel_mapping_slots_def word_le_nat_alt
                   get_pml4_index_def ucast_mask_drop)
  apply (fold word_le_nat_alt)
  apply (rule iffI)
   apply (simp add: bit_simps pptr_base_def pptrBase_def)
   apply (word_bitwise, simp)
  apply (simp add: pptr_base_def pptrBase_def bit_simps canonical_address_range mask_def)
  apply word_bitwise
  apply simp
  done

lemma ucast_ucast_mask9: "(ucast (x && mask 9) :: 9 word) = ucast x"
  by (rule ucast_mask_drop, simp)

lemma get_arch_obj_Some_eq:
  "(get_arch_obj ko_opt = Some ao) = (ko_opt = Some (ArchObj ao))"
  by (simp add: get_arch_obj_def split: option.splits kernel_object.splits)

lemma global_table_refs_kheapD:
  "\<lbrakk> r \<in> global_table_refs (arch_state s) tables; kheap s r = Some ko;
     pspace_in_kernel_window s; pspace_aligned s \<rbrakk>
   \<Longrightarrow> r \<in> set tables"
  apply (frule (1) pspace_alignedD)
  apply (drule is_aligned_no_overflow)
  apply (fastforce simp: global_table_refs_def pspace_in_kernel_window_def)
  done

lemma valid_global_objs_ptD:
  "\<lbrakk> valid_global_objs s; p \<in> set (x64_global_pts (arch_state s));
     kheap s p = Some (ArchObj (PageTable pt)); pt x = pte \<rbrakk>
   \<Longrightarrow> kernel_only_pte pte"
  unfolding valid_global_objs_def
  by (fastforce simp: obj_at_def)

lemma valid_global_objs_pdD:
  "\<lbrakk> valid_global_objs s; p \<in> set (x64_global_pds (arch_state s));
     kheap s p = Some (ArchObj (PageDirectory pd)); pd x = pde \<rbrakk>
   \<Longrightarrow> kernel_only_pde pde \<and>
       (\<forall>r. pde_ref pde = Some r \<longrightarrow>
            r \<in> global_table_refs (arch_state s) (x64_global_pts (arch_state s)))"
  unfolding valid_global_objs_def
  by (fastforce simp: obj_at_def)

lemma valid_global_objs_pdptD:
  "\<lbrakk> valid_global_objs s; p \<in> set (second_level_tables (arch_state s));
     kheap s p = Some (ArchObj (PDPointerTable pdpt)); pdpt x = pdpte \<rbrakk>
   \<Longrightarrow> kernel_only_pdpte pdpte \<and>
       (\<forall>r. pdpte_ref pdpte = Some r \<longrightarrow>
            r \<in> global_table_refs (arch_state s) (x64_global_pds (arch_state s)))"
  unfolding valid_global_objs_def
  by (fastforce simp: obj_at_def)

lemma get_pt_info_global:
  "\<lbrakk> get_pt_info (\<lambda>obj. get_arch_obj (kheap s obj)) pt_ref p = Some (b, a, attr, r);
     pt_ref \<in> global_table_refs (arch_state s) (x64_global_pts (arch_state s));
     valid_global_objs s; pspace_in_kernel_window s; pspace_aligned s \<rbrakk>
   \<Longrightarrow> (\<exists>sz. pageBitsForSize sz = a) \<and> r = {}"
  apply (clarsimp simp: get_pt_info_def get_pt_entry_def get_arch_obj_Some_eq
                 split: option.splits arch_kernel_obj.splits pte.splits)
  apply (frule (3) global_table_refs_kheapD)
  apply (fastforce dest: valid_global_objs_ptD intro: exI[of _ X64SmallPage])
  done

lemma get_pd_info_global:
  "\<lbrakk> get_pd_info (\<lambda>obj. get_arch_obj (kheap s obj)) pd_ref p = Some (b, a, attr, r);
     pd_ref \<in> global_table_refs (arch_state s) (x64_global_pds (arch_state s));
     valid_global_objs s; pspace_in_kernel_window s; pspace_aligned s \<rbrakk>
   \<Longrightarrow> (\<exists>sz. pageBitsForSize sz = a) \<and> r = {}"
  apply (clarsimp simp: get_pd_info_def get_pd_entry_def get_arch_obj_Some_eq
                 split: option.splits arch_kernel_obj.splits pde.splits)
   apply (frule (3) global_table_refs_kheapD)
   apply (frule (3) valid_global_objs_pdD)
   apply (clarsimp simp: pde_ref_def)
   apply (erule (4) get_pt_info_global)
  apply (frule (3) global_table_refs_kheapD)
  apply (fastforce dest: valid_global_objs_pdD intro: exI[of _ X64LargePage])
  done

lemma get_pdpt_info_global:
  "\<lbrakk> get_pdpt_info (\<lambda>obj. get_arch_obj (kheap s obj)) pdpt_ref p = Some (b, a, attr, r);
     pdpt_ref \<in> global_table_refs (arch_state s) (second_level_tables (arch_state s));
     valid_global_objs s; pspace_in_kernel_window s; pspace_aligned s \<rbrakk>
   \<Longrightarrow> (\<exists>sz. pageBitsForSize sz = a) \<and> r = {}"
  apply (clarsimp simp: get_pdpt_info_def get_pdpt_entry_def get_arch_obj_Some_eq
                 split: option.splits arch_kernel_obj.splits pdpte.splits)
   apply (frule (3) global_table_refs_kheapD)
   apply (frule (3) valid_global_objs_pdptD)
   apply (clarsimp simp: pdpte_ref_def)
   apply (erule (4) get_pd_info_global)
  apply (frule (3) global_table_refs_kheapD)
  apply (fastforce dest: valid_global_objs_pdptD intro: exI[of _ X64HugePage])
  done

lemma some_get_page_info_kmapsD:
  "\<lbrakk>get_page_info (\<lambda>obj. get_arch_obj (kheap s obj)) pd_ref p = Some (b, a, attr, r);
    p \<in> kernel_mappings; canonical_address p; valid_global_objs s; valid_arch_state s;
    pspace_in_kernel_window s; pspace_aligned s; equal_kernel_mappings s\<rbrakk>
   \<Longrightarrow> (\<exists>sz. pageBitsForSize sz = a) \<and> r = {}"
  apply (clarsimp simp: get_page_info_def get_pml4_entry_def get_arch_obj_Some_eq
                        kernel_mappings_slots_eq bit_simps ucast_ucast_mask9
                 split: option.splits arch_kernel_obj.splits pml4e.splits)
  apply (frule (4) kernel_mapping_slots_empty_pml4eI)
  apply (clarsimp simp: pml4e_ref_def)
  apply (erule (4) get_pdpt_info_global)
  done

lemma get_page_info_gpd_kmaps:
  "\<lbrakk>valid_global_objs s; valid_arch_state s; canonical_address p;
    get_page_info (\<lambda>obj. get_arch_obj (kheap s obj))
                  (x64_global_pml4 (arch_state s)) p = Some (b, a, attr, r)\<rbrakk>
   \<Longrightarrow> p \<in> kernel_mappings"
  apply (clarsimp simp: valid_global_objs_def valid_arch_state_def
                        obj_at_def valid_ao_at_def
                        empty_table_def kernel_mappings_slots_eq)
  apply (rule ccontr)
  apply (drule_tac x="ucast (p >> pml4_shift_bits)" in spec)
  apply (clarsimp simp: get_page_info_def get_pml4_entry_def get_arch_obj_def
                        bit_simps ucast_ucast_mask9
                 split: option.splits pml4e.splits arch_kernel_obj.splits)
  done

lemma get_vspace_of_thread_reachable:
  "get_vspace_of_thread (kheap s) (arch_state s) t \<noteq> x64_global_pml4 (arch_state s)
   \<Longrightarrow> (\<exists>\<rhd> get_vspace_of_thread (kheap s) (arch_state s) t) s"
  by (auto simp: get_vspace_of_thread_vs_lookup
          split: Structures_A.kernel_object.splits if_split_asm option.splits
                 cap.splits arch_cap.splits)

lemma is_aligned_ptrFromPAddrD:
"\<lbrakk>is_aligned (ptrFromPAddr b) a; a \<le> 30\<rbrakk> \<Longrightarrow> is_aligned b a"
  apply (clarsimp simp:ptrFromPAddr_def pptrBase_def)
  apply (erule is_aligned_addD2)
  apply (rule is_aligned_weaken[where x = 30])
   apply (simp add:is_aligned_def)
  apply simp
  done

lemma some_get_page_info_umapsD:
  "\<lbrakk>get_page_info (\<lambda>obj. get_arch_obj (kheap s obj)) pml4_ref p = Some (b, a, attr, r);
    (\<exists>\<rhd> pml4_ref) s; p \<notin> kernel_mappings; valid_vspace_objs s; pspace_aligned s;
    canonical_address p;
    valid_asid_table (x64_asid_table (arch_state s)) s; valid_objs s\<rbrakk>
   \<Longrightarrow> \<exists>sz. pageBitsForSize sz = a \<and> is_aligned b a \<and> data_at sz (ptrFromPAddr b) s"
  apply (clarsimp simp: get_page_info_def get_pdpt_info_def get_pd_info_def get_pt_info_def
                        get_pml4_entry_def get_pdpt_entry_def get_pd_entry_def get_pt_entry_def
                        get_arch_obj_def valid_asid_table_def bit_simps
                        kernel_mappings_slots_eq
                 split: option.splits kernel_object.splits arch_kernel_obj.splits
                        pml4e.splits pdpte.splits pde.splits pte.splits)
    apply (all \<open>drule (2) vs_lookup_step_alt[OF _ _ vs_refs_pml4I],
                simp add: ucast_ucast_mask9, fastforce\<close>)
    prefer 3 subgoal
      by (rule exI[where x=X64HugePage];
          frule (3) valid_vspace_objs_entryD;
          fastforce simp: bit_simps dest: data_at_aligned is_aligned_ptrFromPAddrD)
   apply (all \<open>drule (2) vs_lookup_step_alt[OF _ _ vs_refs_pdptI], fastforce\<close>)
   prefer 2 subgoal
     by (rule exI[where x=X64LargePage];
         frule (3) valid_vspace_objs_entryD;
         fastforce simp: bit_simps dest: data_at_aligned is_aligned_ptrFromPAddrD)
  apply (drule (2) vs_lookup_step_alt[OF _ _ vs_refs_pdI], fastforce)
  by (rule exI[where x=X64SmallPage];
      frule (3) valid_vspace_objs_entryD;
      fastforce simp: bit_simps dest: data_at_aligned is_aligned_ptrFromPAddrD)

lemma user_mem_dom_cong:
  "kheap s = kheap s' \<Longrightarrow> dom (user_mem s) = dom (user_mem s')"
  by (simp add: user_mem_def in_user_frame_def dom_def obj_at_def)

lemma device_mem_dom_cong:
  "kheap s = kheap s' \<Longrightarrow> dom (device_mem s) = dom (device_mem s')"
  by (simp add: device_mem_def in_device_frame_def dom_def obj_at_def)

lemma device_frame_in_device_region:
  "\<lbrakk>in_device_frame p s; pspace_respects_device_region s\<rbrakk>
  \<Longrightarrow> device_state (machine_state s) p \<noteq> None"
  by (auto simp add: pspace_respects_device_region_def dom_def device_mem_def)

clear_named_theorems Arch_assms (* accumulate assumptions for AInvsPre locale *)

lemma ptable_rights_imp_frame[Arch_assms]:
  assumes "valid_state s"
  shows "ptable_rights t s x \<noteq> {} \<Longrightarrow>
         ptable_lift t s x = Some (addrFromPPtr y) \<Longrightarrow>
         in_user_frame y s \<or> in_device_frame y s"
  apply (rule ccontr, frule ptable_lift_Some_canonical_addressD)
  using assms
  apply (clarsimp simp: ptable_lift_def ptable_rights_def
                        in_user_frame_def in_device_frame_def
                 split: option.splits)
  apply (case_tac "x \<in> kernel_mappings")
   apply (frule (2) some_get_page_info_kmapsD; fastforce simp: valid_state_def valid_pspace_def)
  apply (frule some_get_page_info_umapsD)
        apply (rule get_vspace_of_thread_reachable)
        apply clarsimp
        apply (frule get_page_info_gpd_kmaps[rotated 2])
           apply (simp_all add: valid_state_def valid_pspace_def
                                valid_arch_state_def)
    apply (clarsimp simp: data_at_def)+
  apply (drule_tac x=sz in spec)+
  apply (rename_tac p_addr attr rghts sz)
  apply (frule is_aligned_add_helper[OF _ and_mask_less', THEN conjunct2, of _ _ x])
   apply (simp only: pbfs_less_wb'[simplified word_bits_def])
  apply (clarsimp simp: data_at_def ptrFromPAddr_def addrFromPPtr_def field_simps)
  apply (subgoal_tac "p_addr + (pptrBase + (x && mask (pageBitsForSize sz)))
                        && ~~ mask (pageBitsForSize sz) = p_addr + pptrBase")
   apply simp
  apply (subst add.assoc[symmetric])
  apply (subst is_aligned_add_helper)
    apply (erule aligned_add_aligned)
     apply (case_tac sz; simp add: is_aligned_def pptrBase_def bit_simps)
    apply simp
   apply (rule and_mask_less')
   apply (case_tac sz; simp add: bit_simps)
  apply simp
  done

lemmas AInvsPre_assms = Arch_assms (* extract accumulated assumptions *)

end

interpretation AInvsPre?: AInvsPre
  proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; fact X64.AInvsPre_assms)?)
  qed

end
