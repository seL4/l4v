(*
 * Copyright 2014, General Dynamics C4 Systems
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(* Kernel init interface for the refinement proofs. Kernel initialisation is currently not modelled,
   but the example states init_A_st and init_H_st are used to show that the interface specifications
   are not empty. *)

theory KernelInit_R
imports
  IncKernelInit
  ArchInit_R
begin

lemma init_refinement:
  "Init_H \<subseteq> lift_state_relation state_relation `` Init_A"
  by (simp add: Init_H_def)

(* Only relevant on architectures with page table duplicates (32-bit Arm). On other architectures,
   vs_valid_duplicates' is trivially True. *)
lemma ckernel_init_valid_duplicates':
  "\<forall>((tc, s), x) \<in> Init_H. vs_valid_duplicates' (ksPSpace s)"
  by (auto simp: Init_H_def)

lemma ckernel_init_invs:
  "\<forall>((tc, s), x) \<in> Init_H. invs' s"
  by (auto simp: Init_H_def)

lemma Init_H_Init_A:
  "((tc, s'), x) \<in> Init_H \<Longrightarrow> \<exists>s. (s, s') \<in> state_relation \<and> ((tc, s), x) \<in> Init_A"
  using init_refinement
  by (fastforce simp: lift_state_relation_def)

lemma ckernel_init_sch_norm:
  "((tc, s), x) \<in> Init_H \<Longrightarrow> ksSchedulerAction s = ResumeCurrentThread"
  by (fastforce dest: Init_H_Init_A simp: Init_A_def state_relation_def)

lemma ckernel_init_domain_time:
  "((tc, s), x) \<in> Init_H \<Longrightarrow> ksDomainTime s \<noteq> 0"
  by (fastforce dest: Init_H_Init_A simp: Init_A_def state_relation_def)

lemma ckernel_init_mode:
  "((tc, s'), m, e) \<in> Init_H \<Longrightarrow>
   e = None \<and> (m = UserMode \<and> ct_running' s' \<or> m = IdleMode \<and> ct_idle' s')"
  apply (drule Init_H_Init_A)
  apply (clarsimp simp: Init_A_def)
  apply (frule invs_psp_aligned, frule invs_distinct)
  apply (auto intro: ct_running_cross ct_idle_cross)
  done

(* Init_H is not empty. *)
lemma init_H_st_Init_H:
  "((tc, init_H_st), IdleMode, None) \<in> Init_H"
  unfolding Init_H_def
  apply (simp add: init_H_st_invs' init_H_st_vs_valid_duplicates')
  apply (rule ImageI[OF _ init_A_st_Init_A])
  apply (simp add: in_lift_state_relation_eq init_H_st_state_relation)
  done

end
