(*
 * Copyright 2022, Proofcraft Pty Ltd
 * Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

theory ArchBits_AI
imports Invariants_AI
begin

context Arch begin arch_global_naming

(* arch-specific interpretations of update locales: *)

sublocale p_asid_table_kernel_vspace_update:
  Arch_p_asid_table_update_eq "\<lambda>s. s\<lparr>arch_state := arm_kernel_vspace_update f (arch_state s)\<rparr>"
  by (unfold_locales) auto

sublocale p_asid_table_vmid_table_update:
  Arch_p_asid_table_update_eq "\<lambda>s. s\<lparr>arch_state := arm_vmid_table_update f (arch_state s)\<rparr>"
  by (unfold_locales) auto

sublocale p_asid_table_asid_map_update:
  Arch_p_asid_table_update_eq "\<lambda>s. s\<lparr>arch_state := arm_asid_map_update f (arch_state s)\<rparr>"
  by (unfold_locales) auto

sublocale p_asid_table_next_vmid_update:
  Arch_p_asid_table_update_eq "\<lambda>s. s\<lparr>arch_state := arm_next_vmid_update f (arch_state s)\<rparr>"
  by (unfold_locales) auto

sublocale p_asid_table_us_global_vspace_update:
  Arch_p_asid_table_update_eq "\<lambda>s. s\<lparr>arch_state := arm_us_global_vspace_update f (arch_state s)\<rparr>"
  by (unfold_locales) auto

sublocale p_asid_table_current_vcpu_update:
  Arch_p_asid_table_update_eq "\<lambda>s. s\<lparr>arch_state := arm_current_vcpu_update f (arch_state s)\<rparr>"
  by (unfold_locales) auto

sublocale p_asid_table_current_fpu_update:
  Arch_p_asid_table_update_eq "\<lambda>s. s\<lparr>arch_state := arm_current_fpu_owner_update f (arch_state s)\<rparr>"
  by (unfold_locales) auto


lemma invs_unique_table_caps[elim!]:
  "invs s \<Longrightarrow> unique_table_caps s"
  by (clarsimp simp: invs_def valid_state_def valid_arch_caps_def)

lemma invs_unique_refs[elim!]:
  "invs s \<Longrightarrow> unique_table_refs s"
  by (simp add: invs_def valid_state_def valid_arch_caps_def)

lemma invs_valid_table_caps[elim!]:
  "invs s \<Longrightarrow> valid_table_caps s"
  by (clarsimp simp: invs_def valid_state_def valid_arch_caps_def)

lemma invs_valid_vs_lookup[elim!]:
  "invs s \<Longrightarrow> valid_vs_lookup s "
  by (clarsimp simp: invs_def valid_state_def valid_arch_caps_def)

lemma invs_vmid_inv[elim!]:
  "invs s \<Longrightarrow> vmid_inv s"
  by (auto simp: invs_def valid_state_def valid_arch_state_def)

lemma invs_valid_vmid_table[elim!]:
  "invs s \<Longrightarrow> valid_vmid_table s"
  by (auto simp: invs_def valid_state_def valid_arch_state_def)

lemma invs_valid_next_vmid[elim!]:
  "invs s \<Longrightarrow> valid_next_vmid s"
  by (simp add: invs_def valid_state_def valid_arch_state_def)

lemma invs_valid_global_arch_objs[elim!]:
  "invs s \<Longrightarrow> valid_global_arch_objs s"
  by (clarsimp simp: invs_def valid_state_def valid_arch_state_def)

lemma global_refs_typ_at:
  "\<lbrakk> p \<in> global_refs s; valid_idle s; valid_irq_node s; valid_global_arch_objs s \<rbrakk> \<Longrightarrow>
   typ_at ATCB p s \<or> typ_at (ASchedContext 0) p s \<or> typ_at (ACapTable 0) p s \<or>
   typ_at (AArch (APageTable VSRootPT_T)) p s"
  by (auto simp: global_refs_def valid_idle_def valid_irq_node_def valid_global_arch_objs_def
                 pred_tcb_at_def cap_table_at_typ obj_at_def a_type_def
                 valid_sched_context_size_def min_sched_context_bits_def untyped_max_bits_def)

lemma data_at_not_global_refs:
  "\<lbrakk> data_at sz p s; valid_idle s; valid_irq_node s; valid_global_arch_objs s \<rbrakk> \<Longrightarrow>
   p \<notin> global_refs s"
  by (fastforce dest: global_refs_typ_at simp: data_at_def obj_at_def)

lemma data_at_kernel_window_range:
  "\<lbrakk> data_at sz p s; invs s \<rbrakk> \<Longrightarrow> p \<in> kernel_window_range"
  by (frule data_at_not_global_refs;
      fastforce simp: invs_def valid_state_def valid_pspace_def valid_arch_state_def
                      data_at_def obj_at_def
                elim: pspace_in_kw_bounded)

lemma pbfs_atleast_pageBits:
  "pageBits \<le> pageBitsForSize sz"
  by (cases sz) (auto simp: pageBits_def)

lemmas valid_cap_def = valid_cap_def[simplified valid_arch_cap_def]

lemmas valid_cap_simps =
  valid_cap_def[split_simps cap.split arch_cap.split, simplified wellformed_mapdata_def]

definition is_ap_cap :: "cap \<Rightarrow> bool" where
  "is_ap_cap cap \<equiv> arch_cap_fun_lift is_ASIDPoolCap False cap"

lemmas is_ap_cap_simps[simp] =
  is_ap_cap_def[unfolded arch_cap_fun_lift_def, split_simps cap.split arch_cap.split]

lemma is_ap_cap_eq:
  "is_ap_cap cap = (\<exists>p m. cap = ArchObjectCap (ASIDPoolCap p m))"
  by (auto simp: is_ap_cap_def is_ASIDPoolCap_def)

definition is_frame_cap :: "cap \<Rightarrow> bool" where
  "is_frame_cap cap \<equiv> arch_cap_fun_lift is_FrameCap False cap"

lemmas is_frame_cap_simps[simp] =
  is_frame_cap_def[unfolded arch_cap_fun_lift_def, split_simps cap.split arch_cap.split]

lemma is_frame_cap_eq:
  "is_frame_cap cap = (\<exists>p R sz dev m. cap = ArchObjectCap (FrameCap p R sz dev m))"
  by (auto simp: is_frame_cap_def is_FrameCap_def)

definition is_vcpu_cap :: "cap \<Rightarrow> bool" where
  "is_vcpu_cap cap \<equiv> arch_cap_fun_lift is_VCPUCap False cap"

lemmas is_vcpu_cap_simps[simp] =
  is_vcpu_cap_def[unfolded arch_cap_fun_lift_def, split_simps cap.split arch_cap.split]

lemma is_vcpu_cap_eq:
  "is_vcpu_cap cap = (\<exists>ref. cap = ArchObjectCap (VCPUCap ref))"
  by (auto simp: is_vcpu_cap_def is_VCPUCap_def)

lemmas is_arch_cap_simps =
  is_pt_cap_eq is_ap_cap_eq is_frame_cap_eq is_vcpu_cap_eq is_SGISignalCap_def is_SMCCap_def

lemmas is_cap_simps = is_cap_simps is_ArchObjectCap_def is_arch_cap_simps

end

end
