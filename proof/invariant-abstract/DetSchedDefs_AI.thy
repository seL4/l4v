(*
 * Copyright 2014, General Dynamics C4 Systems
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(* Definitions of the scheduler invariants for the deterministic abstract specification. They are
   separated out because they are needed in ADT_AI. *)

theory DetSchedDefs_AI
imports ArchSchedule_AI
begin

(* FIXME: move to Lib *)
\<comment> \<open>Useful for dealing with heap projections\<close>

definition case_map :: "'c \<Rightarrow> ('b \<Rightarrow> 'c) \<Rightarrow> ('a \<rightharpoonup> 'b) \<Rightarrow> 'a \<Rightarrow> 'c" where
  "case_map N P m x \<equiv> case_option N P (m x)"

abbreviation "pred_map \<equiv> case_map False"

\<comment> \<open>We use a separate constant for object equality assertions,
    to get nicer simplification rules.\<close>
definition pred_map_eq :: "'b \<Rightarrow> ('a \<rightharpoonup> 'b) \<Rightarrow> 'a \<Rightarrow> bool" where
  "pred_map_eq x \<equiv> pred_map ((=) x)"

definition map_project :: "('c \<Rightarrow> 'b) \<Rightarrow> ('a \<rightharpoonup> 'c) \<Rightarrow> 'a \<rightharpoonup> 'b" where
  "map_project f m x \<equiv> map_option f (m x)"

definition map_join :: "('a \<rightharpoonup> 'b option) \<Rightarrow> 'a \<rightharpoonup> 'b" where
  "map_join m = m |> id"

abbreviation pred_map' :: "('b \<Rightarrow> bool) \<Rightarrow> ('a \<rightharpoonup> 'b option) \<Rightarrow> 'a \<Rightarrow> bool" where
  "pred_map' P hp \<equiv> pred_map P (map_join hp)"

\<comment> \<open>Chained references between two heaps\<close>
abbreviation pred_map2 ::
  "('obj \<Rightarrow> bool) \<Rightarrow> ('ref \<rightharpoonup> 'chain) \<Rightarrow> ('chain \<rightharpoonup> 'obj) \<Rightarrow> 'ref \<Rightarrow> bool"
  where
  "pred_map2 P hp hp' \<equiv> pred_map P (hp |> hp')"

abbreviation pred_map2' ::
  "('obj \<Rightarrow> bool) \<Rightarrow> ('ref \<rightharpoonup> 'chain option) \<Rightarrow> ('chain \<Rightarrow> 'obj option) \<Rightarrow> 'ref \<Rightarrow> bool"
  where
  "pred_map2' P hp \<equiv> pred_map2 P (map_join hp)"

\<comment> \<open>Project tcb thread state field\<close>

definition tcb_sts_of_tcbs :: "('obj_ref \<rightharpoonup> tcb) \<Rightarrow> 'obj_ref \<rightharpoonup> thread_state" where
  "tcb_sts_of_tcbs \<equiv> map_project tcb_state"

abbreviation "tcb_sts_of_kh kh \<equiv> tcb_sts_of_tcbs (tcbs_of_kh kh)"
abbreviation "tcb_sts_of s \<equiv> tcb_sts_of_kh (kheap s)"

\<comment> \<open>Project tcb scheduling context pointer field\<close>

definition tcb_scps_of_tcbs :: "('obj_ref \<rightharpoonup> tcb) \<Rightarrow> 'obj_ref \<rightharpoonup> obj_ref option" where
  "tcb_scps_of_tcbs \<equiv> map_project tcb_sched_context"

abbreviation "tcb_scps_of_kh kh \<equiv> tcb_scps_of_tcbs (tcbs_of_kh kh)"
abbreviation "tcb_scps_of s \<equiv> tcb_scps_of_kh (kheap s)"

\<comment> \<open>Project tcb fault field\<close>

definition tcb_faults_of_tcbs :: "('obj_ref \<rightharpoonup> tcb) \<Rightarrow> 'obj_ref \<rightharpoonup> fault option" where
  "tcb_faults_of_tcbs \<equiv> map_project tcb_fault"

abbreviation "tcb_faults_of_kh kh \<equiv> tcb_faults_of_tcbs (tcbs_of_kh kh)"
abbreviation "tcb_faults_of s \<equiv> tcb_faults_of_kh (kheap s)"

\<comment> \<open>These records originally made up the "extended kheap" used in the
    deterministic version of the specification but they are now part of tcb objects
    in the main kheap. We project them together, since they are typically used together.\<close>

record etcb =
  etcb_priority :: priority
  \<comment> \<open>etcb_time_slice :: nat FIXME: time_slice was part of the ekheap but isn't used in valid_sched, do we want it here?\<close>
  etcb_domain :: domain

definition etcb_of :: "tcb \<Rightarrow> etcb" where
  "etcb_of t = \<lparr> etcb_priority = tcb_priority t, etcb_domain = tcb_domain t \<rparr>"

definition etcbs_of_tcbs :: "('obj_ref \<rightharpoonup> tcb) \<Rightarrow> 'obj_ref \<rightharpoonup> etcb" where
  "etcbs_of_tcbs \<equiv> map_project etcb_of"

abbreviation "etcbs_of_kh kh \<equiv> etcbs_of_tcbs (tcbs_of_kh kh)"
abbreviation "etcbs_of s \<equiv> etcbs_of_kh (kheap s)"

\<comment> \<open>For compatibility with old proofs: etcb_at is trivially preserved by object deletion\<close>

definition etcb_at' where
  "etcb_at' P etcbs ref \<equiv> pred_map \<top> etcbs ref \<longrightarrow> pred_map P etcbs ref"

abbreviation "etcb_at P ref s \<equiv> etcb_at' P (etcbs_of s) ref"

abbreviation prios_of :: "'z state \<Rightarrow> obj_ref \<rightharpoonup> priority" where
  "prios_of s \<equiv> tcbs_of s ||> tcb_priority"

\<comment> \<open>Project various fields relevant to managing scheduling contexts refills.
    We project them together, since they are typically used together.
    Why project at all? This allows us to ignore changes to other fields,
    most notably sc_tcb and sc_replies.\<close>

record sc_refill_cfg =
  scrc_refills :: "refill list"
  scrc_refill_max :: nat
  scrc_period :: ticks
  scrc_budget :: ticks
  scrc_sporadic :: bool

abbreviation
  "scrc_refill_hd scrc \<equiv> hd (scrc_refills scrc)"

definition sc_refill_cfg_of :: "sched_context \<Rightarrow> sc_refill_cfg" where
  "sc_refill_cfg_of sc = \<lparr> scrc_refills = sc_refills sc,
                           scrc_refill_max = sc_refill_max sc,
                           scrc_period = sc_period sc,
                           scrc_budget = sc_budget sc,
                           scrc_sporadic = sc_sporadic sc\<rparr>"

definition sc_refill_cfgs_of_scs :: "('obj_ref \<rightharpoonup> sched_context) \<Rightarrow> 'obj_ref \<rightharpoonup> sc_refill_cfg" where
  "sc_refill_cfgs_of_scs \<equiv> map_project sc_refill_cfg_of"

abbreviation "sc_refill_cfgs_of_kh kh \<equiv> sc_refill_cfgs_of_scs (scs_of_kh kh)"
abbreviation "sc_refill_cfgs_of s \<equiv> sc_refill_cfgs_of_kh (kheap s)"

abbreviation "sc_refill_cfg_sc_at \<equiv> sc_at_ppred sc_refill_cfg_of"
\<comment> \<open>Project sc_tcb field\<close>

definition sc_tcbs_of_scs :: "('obj_ref \<rightharpoonup> sched_context) \<Rightarrow> 'obj_ref \<rightharpoonup> obj_ref option" where
  "sc_tcbs_of_scs \<equiv> map_project sc_tcb"

abbreviation "sc_tcbs_of_kh kh \<equiv> sc_tcbs_of_scs (scs_of_kh kh)"
abbreviation "sc_tcbs_of s \<equiv> sc_tcbs_of_kh (kheap s)"

\<comment> \<open>Project sc_replies field\<close>

abbreviation sc_replies_of :: "'z state \<Rightarrow> obj_ref \<rightharpoonup> obj_ref list" where
  "sc_replies_of s \<equiv> scs_of s ||> sc_replies"

\<comment> \<open>Some weaker consequences of sym_refs that are sometimes easier to push through proofs\<close>

abbreviation heap_ref_eq :: "'a \<Rightarrow> 'b \<Rightarrow> ('b \<rightharpoonup> 'a option) \<Rightarrow> bool" where
  "heap_ref_eq r p heap \<equiv> pred_map_eq (Some r) heap p"

definition heap_refs_retract_at :: "('a \<rightharpoonup> 'b option) \<Rightarrow> ('b \<rightharpoonup> 'a option) \<Rightarrow> 'a \<Rightarrow> bool" where
  "heap_refs_retract_at heap symheap p \<equiv> \<forall>r. heap_ref_eq r p heap \<longrightarrow> heap_ref_eq p r symheap"

definition heap_refs_retract :: "('a \<rightharpoonup> 'b option) \<Rightarrow> ('b \<rightharpoonup> 'a option) \<Rightarrow> bool" where
  "heap_refs_retract heap symheap \<equiv> \<forall>p. heap_refs_retract_at heap symheap p"

definition heap_refs_inv :: "('a \<rightharpoonup> 'b option) \<Rightarrow> ('b \<rightharpoonup> 'a option) \<Rightarrow> bool" where
  "heap_refs_inv heap symheap \<equiv> heap_refs_retract heap symheap \<and> heap_refs_retract symheap heap"

lemmas heap_refs_inv_defs = heap_refs_inv_def heap_refs_retract_def heap_refs_retract_at_def

definition heap_refs_inj_at_ref :: "'a \<Rightarrow> 'b \<Rightarrow> ('a \<rightharpoonup> 'b option) \<Rightarrow> bool" where
  "heap_refs_inj_at_ref p ref heap \<equiv> \<forall>p'. heap_ref_eq ref p' heap \<longrightarrow> p' = p"

definition heap_refs_inj_at :: "'a \<Rightarrow> ('a \<rightharpoonup> 'b option) \<Rightarrow> bool" where
  "heap_refs_inj_at p heap \<equiv> \<forall>ref. heap_ref_eq ref p heap \<longrightarrow> heap_refs_inj_at_ref p ref heap"

definition heap_refs_inj :: "('a \<rightharpoonup> 'b option) \<Rightarrow> bool" where
  "heap_refs_inj heap \<equiv> \<forall>p. heap_refs_inj_at p heap"

lemmas heap_ref_inj_defs = heap_refs_inj_def heap_refs_inj_at_def heap_refs_inj_at_ref_def

\<comment> \<open>Schedulability condition: sc_refill_max must be positive\<close>

abbreviation active_scrc :: "sc_refill_cfg \<Rightarrow> bool" where
  "active_scrc cfg \<equiv> active_sc (scrc_refill_max cfg)"

lemmas active_scrc_def = active_sc_def

abbreviation is_active_sc :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "is_active_sc scp s \<equiv> pred_map active_scrc (sc_refill_cfgs_of s) scp"

\<comment> \<open>Schedulability condition: head of sc_refills must have sufficient budget for usage\<close>

abbreviation refill_sufficient_sc :: "time \<Rightarrow> sc_refill_cfg \<Rightarrow> bool" where
  "refill_sufficient_sc usage cfg \<equiv> refill_sufficient usage (scrc_refill_hd cfg)"

abbreviation is_refill_sufficient :: "time \<Rightarrow> obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "is_refill_sufficient usage scp s \<equiv> pred_map (refill_sufficient_sc usage) (sc_refill_cfgs_of s) scp"

\<comment> \<open>Schedulability condition: head of sc_refills must not be too far in the future\<close>

abbreviation refill_ready_sc :: "time \<Rightarrow> sc_refill_cfg \<Rightarrow> bool" where
  "refill_ready_sc curtime cfg \<equiv> refill_ready curtime (scrc_refill_hd cfg)"

abbreviation is_refill_ready :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "is_refill_ready scp s \<equiv> pred_map (refill_ready_sc (cur_time s)) (sc_refill_cfgs_of s) scp"

definition no_overflow :: "refill list \<Rightarrow> bool" where
  "no_overflow refills \<equiv>
     \<forall>refill \<in> set refills.
       unat (r_time refill) + unat (r_amount refill) \<le> unat (max_word :: time)"

definition ordered_disjoint :: "refill list \<Rightarrow> bool" where
  "ordered_disjoint refills \<equiv>
     \<forall>n < length refills - Suc 0.
       unat (r_time (refills ! n)) + unat (r_amount (refills ! n))
       \<le> unat (r_time (refills ! Suc n))"

definition
  window :: "refill list \<Rightarrow> ticks \<Rightarrow> bool"
where
  "window refills period \<equiv> unat (r_time (last refills)) \<le> unat (r_time (hd refills)) + unat period"

definition rr_valid_refills :: "refill list \<Rightarrow> nat \<Rightarrow> ticks \<Rightarrow> bool" where
  "rr_valid_refills refills refill_max budget \<equiv>
     (refills_sum refills = budget
      \<and> (MIN_BUDGET \<le> r_amount (hd refills))
      \<and> (unat (r_amount (hd refills)) + unat (r_amount (last refills)) \<le> unat max_time)
      \<and> length refills = 2
      \<and> MIN_BUDGET \<le> budget
      \<and> refill_max = MIN_REFILLS
      \<and> budget \<le> MAX_PERIOD)"

definition sp_valid_refills :: "refill list \<Rightarrow> nat \<Rightarrow> ticks \<Rightarrow> ticks \<Rightarrow> bool" where
  "sp_valid_refills refills refill_max period budget \<equiv>
      (refills_sum refills = budget
      \<and> ordered_disjoint refills
      \<and> no_overflow refills
      \<and> window refills period
      \<and> MIN_BUDGET \<le> r_amount (hd refills)
      \<and> 0 < length refills
      \<and> length refills \<le> refill_max
      \<and> MIN_BUDGET \<le> budget
      \<and> budget \<le> period
      \<and> MIN_REFILLS \<le> refill_max
      \<and> period \<le> MAX_PERIOD
      \<and> (\<forall>refill \<in> set refills. 0 < unat (r_amount refill)))"

definition
  round_robin :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool"
where
  "round_robin sc_ptr s \<equiv> pred_map (\<lambda>cfg. scrc_period cfg = 0) (sc_refill_cfgs_of s) sc_ptr"

\<comment>\<open>When the user creates a scheduling context with period = budget, we know that sporadic scheduling is
vastly simplified. As an optimisation we set period=0 and sc_refill_max=MIN_REFILLS and adjust the
code to handle this as a special case.\<close>
definition cfg_valid_refills :: "sc_refill_cfg \<Rightarrow> bool" where
  "cfg_valid_refills cfg \<equiv>
     if (scrc_period cfg = 0) then
       rr_valid_refills (scrc_refills cfg) (scrc_refill_max cfg) (scrc_budget cfg)
     else
       sp_valid_refills (scrc_refills cfg) (scrc_refill_max cfg) (scrc_period cfg) (scrc_budget cfg)"

abbreviation valid_refills_pred :: "(obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "valid_refills_pred \<equiv> pred_map cfg_valid_refills"
abbreviation valid_refills :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "valid_refills scp s \<equiv> valid_refills_pred (sc_refill_cfgs_of s) scp"

abbreviation sc_valid_refills :: "sched_context \<Rightarrow> bool" where
  "sc_valid_refills sc \<equiv> cfg_valid_refills (sc_refill_cfg_of sc)"

lemmas sc_valid_refills_def = cfg_valid_refills_def sp_valid_refills_def
lemmas valid_refills_def = cfg_valid_refills_def sp_valid_refills_def

\<comment> \<open>Predicates about scheduling contexts bound to threads, concerning schedulability\<close>

abbreviation active_sc_tcb_at_pred :: "(obj_ref \<rightharpoonup> obj_ref option) \<Rightarrow> (obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "active_sc_tcb_at_pred \<equiv> pred_map2' active_scrc"
abbreviation active_sc_tcb_at_kh :: "(obj_ref \<rightharpoonup> kernel_object) \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "active_sc_tcb_at_kh kh \<equiv> active_sc_tcb_at_pred (tcb_scps_of_kh kh) (sc_refill_cfgs_of_kh kh)"
abbreviation active_sc_tcb_at :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "active_sc_tcb_at t s \<equiv> active_sc_tcb_at_pred (tcb_scps_of s) (sc_refill_cfgs_of s) t"

abbreviation budget_ready_pred :: "time \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref option) \<Rightarrow> (obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "budget_ready_pred curtime \<equiv> pred_map2' (refill_ready_sc curtime)"
abbreviation budget_ready_kh :: "time \<Rightarrow> (obj_ref \<rightharpoonup> kernel_object) \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "budget_ready_kh curtime kh \<equiv> budget_ready_pred curtime (tcb_scps_of_kh kh) (sc_refill_cfgs_of_kh kh)"
abbreviation budget_ready :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "budget_ready t s \<equiv> budget_ready_pred (cur_time s) (tcb_scps_of s) (sc_refill_cfgs_of s) t"

abbreviation budget_sufficient_pred  :: "(obj_ref \<rightharpoonup> obj_ref option) \<Rightarrow> (obj_ref \<rightharpoonup>sc_refill_cfg) \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "budget_sufficient_pred \<equiv> pred_map2' (refill_sufficient_sc 0)"
abbreviation budget_sufficient_kh :: "(obj_ref \<rightharpoonup> kernel_object) \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "budget_sufficient_kh kh \<equiv> budget_sufficient_pred (tcb_scps_of_kh kh) (sc_refill_cfgs_of_kh kh)"
abbreviation budget_sufficient :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "budget_sufficient t s \<equiv> budget_sufficient_pred (tcb_scps_of s) (sc_refill_cfgs_of s) t"

\<comment> \<open>Threads with scheduling contexts that have been released: all three conditions at once\<close>
abbreviation released_sc :: "time \<Rightarrow> sc_refill_cfg \<Rightarrow> bool" where
  "released_sc curtime sc \<equiv> active_scrc sc \<and> refill_ready_sc curtime sc"
abbreviation released_sc_tcb_at_pred :: "time \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref option) \<Rightarrow> (obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "released_sc_tcb_at_pred curtime \<equiv> pred_map2' (released_sc curtime)"
abbreviation released_sc_tcb_at_kh :: "time \<Rightarrow> (obj_ref \<rightharpoonup> kernel_object) \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "released_sc_tcb_at_kh curtime kh \<equiv> released_sc_tcb_at_pred curtime (tcb_scps_of_kh kh) (sc_refill_cfgs_of_kh kh)"
abbreviation released_sc_tcb_at :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "released_sc_tcb_at t s \<equiv> released_sc_tcb_at_pred (cur_time s) (tcb_scps_of s) (sc_refill_cfgs_of s) t"

abbreviation released_sc_at :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "released_sc_at scptr s \<equiv> pred_map (released_sc (cur_time s)) (sc_refill_cfgs_of s) scptr"

\<comment> \<open>Sometimes, it will be useful to work with a generalisation of all 4 of the preceding predicates\<close>
abbreviation bound_sc_obj_tcb_at_kh :: "(sc_refill_cfg \<Rightarrow> bool) \<Rightarrow> (obj_ref \<rightharpoonup> kernel_object) \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "bound_sc_obj_tcb_at_kh P kh \<equiv> pred_map2' P (tcb_scps_of_kh kh) (sc_refill_cfgs_of_kh kh)"
abbreviation bound_sc_obj_tcb_at :: "(sc_refill_cfg \<Rightarrow> bool) \<Rightarrow> obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "bound_sc_obj_tcb_at P t s \<equiv> pred_map2' P (tcb_scps_of s) (sc_refill_cfgs_of s) t"

\<comment> \<open>Like refill_ready', but using unat addition to avoid the need to reason about overflow.\<close>
definition refill_ready_no_overflow :: "time \<Rightarrow> time \<Rightarrow> refill \<Rightarrow> bool" where
  "refill_ready_no_overflow usage curtime refill \<equiv> unat (r_time refill) + unat usage \<le> unat curtime"

abbreviation refill_ready_no_overflow_sc :: "time \<Rightarrow> time \<Rightarrow> sc_refill_cfg \<Rightarrow> bool" where
  "refill_ready_no_overflow_sc usage curtime cfg \<equiv> refill_ready_no_overflow usage curtime (scrc_refill_hd cfg)"

abbreviation cur_sc_offset_ready :: "time \<Rightarrow> 'z state \<Rightarrow> bool" where
  "cur_sc_offset_ready usage s
     \<equiv> cur_sc s \<noteq> idle_sc_ptr
       \<longrightarrow> pred_map (refill_ready_no_overflow_sc usage (cur_time s)) (sc_refill_cfgs_of s) (cur_sc s)"

lemmas cur_sc_offset_ready_def = refill_ready_no_overflow_def

definition consumed_time_bounded_2 where
  "consumed_time_bounded_2 constime curtime \<equiv> (unat constime \<le> unat curtime)"

abbreviation consumed_time_bounded :: "'z::state_ext state \<Rightarrow> bool" where
  "consumed_time_bounded s \<equiv> consumed_time_bounded_2 (consumed_time s) (cur_time s)"

lemmas consumed_time_bounded_def = consumed_time_bounded_2_def

definition current_time_bounded_2 where
  "current_time_bounded_2 curtime \<equiv>
   unat curtime + time_buffer_const * unat MAX_PERIOD \<le> unat max_time"

abbreviation current_time_bounded :: "'z::state_ext state \<Rightarrow> bool" where
  "current_time_bounded s \<equiv> current_time_bounded_2 (cur_time s)"

lemmas current_time_bounded_def = current_time_bounded_2_def

abbreviation last_machine_time_of :: "'z state \<Rightarrow> time" where
  "last_machine_time_of s \<equiv> last_machine_time (machine_state s)"

abbreviation time_state_of :: "'z state \<Rightarrow> nat" where
  "time_state_of s \<equiv> time_state (machine_state s)"

\<comment> \<open>A predicate over all the components of state that determine scheduler validity.
    Many operations will preserve all of these.\<close>

type_synonym valid_sched_t
  = "time
     \<Rightarrow> domain
     \<Rightarrow> obj_ref
     \<Rightarrow> obj_ref
     \<Rightarrow> (domain \<Rightarrow> priority \<Rightarrow> obj_ref list)
     \<Rightarrow> obj_ref list
     \<Rightarrow> scheduler_action
     \<Rightarrow> (obj_ref \<rightharpoonup> etcb)
     \<Rightarrow> (obj_ref \<rightharpoonup> thread_state)
     \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref option)
     \<Rightarrow> (obj_ref \<rightharpoonup> fault option)
     \<Rightarrow> (obj_ref \<rightharpoonup> sc_refill_cfg)
     \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref list)
     \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref list)
     \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref list)
     \<Rightarrow> (obj_ref \<rightharpoonup> priority)
     \<Rightarrow> bool"

abbreviation valid_sched_pred :: "valid_sched_t \<Rightarrow> 'z::state_ext state \<Rightarrow> bool" where
  "valid_sched_pred P \<equiv>
    \<lambda>s. P (cur_time s) (cur_domain s) (cur_thread s) (idle_thread s)
          (ready_queues s) (release_queue s) (scheduler_action s)
          (etcbs_of s) (tcb_sts_of s) (tcb_scps_of s) (tcb_faults_of s)
          (sc_refill_cfgs_of s) (sc_replies_of s) (ep_queues_of s) (ntfn_queues_of s) (prios_of s)"

type_synonym valid_sched_strong_t
  = "time \<Rightarrow> obj_ref \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref option) \<Rightarrow> time \<Rightarrow> nat \<Rightarrow> (obj_ref \<rightharpoonup> endpoint)
     \<Rightarrow> (obj_ref \<rightharpoonup> notification) \<Rightarrow> valid_sched_t"

\<comment> \<open>Sometimes it's useful to prove preservation of some additional projections,
    even though they are not used in valid_sched.\<close>
abbreviation valid_sched_pred_strong :: "valid_sched_strong_t \<Rightarrow> 'z::state_ext state \<Rightarrow> bool" where
  "valid_sched_pred_strong P
   \<equiv> \<lambda>s. valid_sched_pred (P (consumed_time s) (cur_sc s) (sc_tcbs_of s) (last_machine_time_of s)
                              (time_state_of s) (eps_of s) (ntfns_of s)) s"

\<comment> \<open>Adapter for valid_sched_pred\<close>
abbreviation (input) valid_sched_pred_strengthen :: "valid_sched_t \<Rightarrow> valid_sched_strong_t" where
  "valid_sched_pred_strengthen P _ _ _ _ _ _ _ \<equiv> P"

\<comment> \<open>Misc valid_sched-related predicates\<close>

definition
  valid_idle_etcb_2 :: "(obj_ref \<rightharpoonup> etcb) \<Rightarrow> bool"
where
  "valid_idle_etcb_2 ekh \<equiv> etcb_at' (\<lambda>etcb. etcb_domain etcb = default_domain) ekh idle_thread_ptr"

abbreviation valid_idle_etcb :: "'z state \<Rightarrow> bool" where
  "valid_idle_etcb s \<equiv> valid_idle_etcb_2 (etcbs_of s)"

lemmas valid_idle_etcb_def = valid_idle_etcb_2_def

\<comment> \<open>A weaker consequence of valid_idle that is based on heap projections,
    and is sometimes easier to push through proofs.\<close>
abbreviation idle_thread_is_idle where
  "idle_thread_is_idle s \<equiv> pred_map_eq IdleThreadState (tcb_sts_of s) (idle_thread s)"

definition in_queue_2 where
  "in_queue_2 q t \<equiv> t \<in> set q"

abbreviation in_release_q where
  "in_release_q t s \<equiv> in_queue_2 (release_queue s) t"

definition in_queues_2 where
  "in_queues_2 qs t \<equiv> \<exists>d p. t \<in> set (qs d p)"

abbreviation in_ready_q where
  "in_ready_q t s \<equiv> in_queues_2 (ready_queues s) t"

abbreviation "not_queued_2 qs t \<equiv> \<not> in_queues_2 qs t"

abbreviation not_queued :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "not_queued t s \<equiv> not_queued_2 (ready_queues s) t"

abbreviation etcb_eq' :: "priority \<Rightarrow> domain \<Rightarrow> ('obj_ref \<rightharpoonup> etcb) \<Rightarrow> 'obj_ref \<Rightarrow> bool" where
  "etcb_eq' p d \<equiv> pred_map (\<lambda>t. etcb_priority t = p \<and> etcb_domain t = d)"

abbreviation etcb_eq  :: "priority \<Rightarrow> domain \<Rightarrow> obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "etcb_eq p d t s \<equiv> etcb_eq' p d (etcbs_of s) t"

\<comment> \<open>This version of in_ready_q asserts that the thread is in the correct queue.
    It might be nice to replace in_ready_q with this version.\<close>
definition in_etcb_ready_q_2 where
  "in_etcb_ready_q_2 etcbs qs t \<equiv> \<forall>d p. etcb_eq' p d etcbs t \<longrightarrow> t \<in> set (qs d p)"

abbreviation in_etcb_ready_q where
  "in_etcb_ready_q t s \<equiv> in_etcb_ready_q_2 (etcbs_of s) (ready_queues s) t"

abbreviation not_in_release_q_2 where
  "not_in_release_q_2 q t \<equiv> \<not> in_queue_2 q t"

abbreviation not_in_release_q :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "not_in_release_q t s \<equiv> not_in_release_q_2 (release_queue s) t"

(* FIXME: move *)
definition obind_pair :: "('s \<rightharpoonup> 'a) \<Rightarrow> ('a \<Rightarrow> 's \<rightharpoonup> 'b) \<Rightarrow> 's \<rightharpoonup> 'a \<times> 'b" (infixl "|>|>" 53) where
  "obind_pair f g \<equiv> do { x \<leftarrow> f; map_option (Pair x) \<circ> g x }"

(* FIXME: Move up. Perhaps use more widely, to get rid of pred_map2? *)
definition tcb_sc_refill_cfgs_2 ::
  "(obj_ref \<rightharpoonup> obj_ref option) \<Rightarrow> (obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow> obj_ref \<rightharpoonup> sc_refill_cfg"
  where
  "tcb_sc_refill_cfgs_2 tcb_scps sc_refill_cfgs \<equiv> map_join tcb_scps |> sc_refill_cfgs"

abbreviation "tcb_sc_refill_cfgs_of_kh kh \<equiv> tcb_sc_refill_cfgs_2 (tcb_scps_of_kh kh) (sc_refill_cfgs_of_kh kh)"
abbreviation "tcb_sc_refill_cfgs_of s \<equiv> tcb_sc_refill_cfgs_2 (tcb_scps_of s) (sc_refill_cfgs_of s)"

definition sc_ready_time :: "sc_refill_cfg \<rightharpoonup> time" where
  "sc_ready_time cfg \<equiv>
     (if scrc_refills cfg = [] then None else Some (r_time (hd (scrc_refills cfg))))"

abbreviation sc_ready_times_2 :: "(obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow> obj_ref \<rightharpoonup> time" where
  "sc_ready_times_2 hp \<equiv> hp |> sc_ready_time"

lemmas tcb_ready_times_defs = tcb_sc_refill_cfgs_2_def sc_ready_time_def

(* FIXME: these abbreviations don't fire in the right order when printing *)
abbreviation "sc_ready_times_of_kh kh \<equiv> sc_ready_times_2 (sc_refill_cfgs_of_kh kh)"
abbreviation "sc_ready_times_of s \<equiv> sc_ready_times_of_kh (kheap s)"

abbreviation "tcb_ready_times_of_kh kh \<equiv> sc_ready_times_2 (tcb_sc_refill_cfgs_of_kh kh)"
abbreviation "tcb_ready_times_of s \<equiv> sc_ready_times_2 (tcb_sc_refill_cfgs_of s)"

abbreviation "tcb_ready_time_kh t kh \<equiv> the (tcb_ready_times_of_kh kh t)"
abbreviation "tcb_ready_time t s \<equiv> the (tcb_ready_times_of s t)"

definition valid_ready_queued_thread_2 where
  "valid_ready_queued_thread_2 curtime etcbs tcb_sts tcb_scps sc_refill_cfgs t d p \<equiv>
    pred_map (\<lambda>t. etcb_priority t = p \<and> etcb_domain t = d) etcbs t
    \<and> pred_map runnable tcb_sts t
    \<and> released_sc_tcb_at_pred curtime tcb_scps sc_refill_cfgs t"

type_synonym valid_ready_qs_t
  = "(domain \<Rightarrow> priority \<Rightarrow> obj_ref list)
     \<Rightarrow> time
     \<Rightarrow> (obj_ref \<rightharpoonup> etcb)
     \<Rightarrow> (obj_ref \<rightharpoonup> thread_state)
     \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref option)
     \<Rightarrow> (obj_ref \<rightharpoonup> sc_refill_cfg)
     \<Rightarrow> bool"

definition valid_ready_qs_2 :: valid_ready_qs_t where
  "valid_ready_qs_2 queues curtime etcbs tcb_sts tcb_scps sc_refill_cfgs \<equiv>
    \<forall>d p. (\<forall>t \<in> set (queues d p). valid_ready_queued_thread_2 curtime etcbs tcb_sts tcb_scps
                                                              sc_refill_cfgs t d p)
          \<and> distinct (queues d p)"

abbreviation valid_ready_qs_pred :: "valid_ready_qs_t \<Rightarrow> 'z state \<Rightarrow> bool" where
  "valid_ready_qs_pred P \<equiv>
    \<lambda>s. P (ready_queues s) (cur_time s) (etcbs_of s) (tcb_sts_of s) (tcb_scps_of s) (sc_refill_cfgs_of s)"

abbreviation valid_ready_qs :: "'z state \<Rightarrow> bool" where
  "valid_ready_qs \<equiv> valid_ready_qs_pred valid_ready_qs_2"

lemmas valid_ready_qs_def = valid_ready_qs_2_def valid_ready_queued_thread_2_def

(* using etcb_eq for the sake of compatibility with valid_ready_qs *)
(* it would be better to define directly with tcb, and flip the order of p and d *)
abbreviation
  "ready_qs_etcb_eq s \<equiv> \<forall>tp d p. tp \<in> set (ready_queues s d p) \<longrightarrow> etcb_eq p d tp s"

\<comment> \<open>This predicate is currently used only in refill_update_valid_refills, in particular,
    to show that performing refill_update will not result in overflow.
    The constant 2 is required because refill_update will schedule a refill at most MAX_PERIOD
    from the head r_time, of r_amount at most MAX_PERIOD\<close>
definition bounded_release_time_2 :: "time \<Rightarrow> bool" where
  "bounded_release_time_2 reltime \<equiv>
     unat reltime + 2 * unat MAX_PERIOD \<le> unat max_time"

abbreviation cfg_bounded_release_time :: "sc_refill_cfg \<Rightarrow> bool" where
  "cfg_bounded_release_time cfg \<equiv>
     bounded_release_time_2 (r_time (hd (scrc_refills cfg)))"

abbreviation bounded_release_time :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "bounded_release_time scp s \<equiv>
     pred_map (cfg_bounded_release_time) (sc_refill_cfgs_of s) scp"

lemmas cfg_bounded_release_time_def = bounded_release_time_2_def
lemmas bounded_release_time_def = bounded_release_time_2_def

\<comment> \<open>active_scs_valid\<close>

definition active_scs_valid_2 :: "(obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow> bool" where
  "active_scs_valid_2 sc_refill_cfgs \<equiv>
   (\<forall>scp. pred_map active_scrc sc_refill_cfgs scp
          \<longrightarrow> pred_map cfg_valid_refills sc_refill_cfgs scp
              \<and> pred_map cfg_bounded_release_time sc_refill_cfgs scp)
   \<and> (\<forall>scp. pred_map (\<lambda>cfg. \<not> active_scrc cfg) sc_refill_cfgs scp
            \<longrightarrow> pred_map (\<lambda>cfg. scrc_budget cfg = 0) sc_refill_cfgs scp)
   \<and> (\<forall>scp. pred_map (\<lambda>cfg. scrc_sporadic cfg) sc_refill_cfgs scp
            \<longrightarrow> pred_map (\<lambda>cfg. active_scrc cfg) sc_refill_cfgs scp)"

abbreviation active_scs_valid :: "'z state \<Rightarrow> bool" where
  "active_scs_valid s \<equiv> active_scs_valid_2 (sc_refill_cfgs_of s)"

lemmas active_scs_valid_def = active_scs_valid_2_def

\<comment> \<open>Adapter for valid_sched_pred\<close>
abbreviation (input) valid_sched_valid_ready_qs :: valid_sched_t where
  "valid_sched_valid_ready_qs ctime cdom ct it rq rlq sa etcbs tcb_sts
                              tcb_scps tcb_faults sc_refill_cfgs sc_reps ep_qs ntfn_qs prios \<equiv>
     valid_ready_qs_2 rq ctime etcbs tcb_sts tcb_scps sc_refill_cfgs"

fun opt_ord_rel :: "('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> 'a option \<Rightarrow> 'b option \<Rightarrow> bool" where
    "opt_ord_rel R (Some x) (Some y) = R x y"
  | "opt_ord_rel R x y = (y = None \<longrightarrow> x = None)"

abbreviation opt_ord where "opt_ord \<equiv> opt_ord_rel (\<le>)"

definition sorted_release_q_2  ::
  "(obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow> obj_ref list \<Rightarrow> bool"
  where
  "sorted_release_q_2 tcb_sc_refill_cfgs
   \<equiv> sorted_wrt (img_ord (sc_ready_times_2 tcb_sc_refill_cfgs) opt_ord)"

abbreviation sorted_release_q :: "'z state \<Rightarrow> bool" where
  "sorted_release_q s \<equiv> sorted_release_q_2 (tcb_sc_refill_cfgs_of s) (release_queue s)"

lemmas sorted_release_q_def = sorted_release_q_2_def

definition valid_release_q_except_set_2 ::
  "obj_ref set \<Rightarrow> obj_ref list \<Rightarrow> (obj_ref \<rightharpoonup> thread_state) \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref option) \<Rightarrow> (obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow> bool"
  where
  "valid_release_q_except_set_2 except queue tcb_sts tcb_scps sc_refill_cfgs \<equiv>
    (\<forall>t \<in> set queue - except. pred_map runnable tcb_sts t
                              \<and> active_sc_tcb_at_pred tcb_scps sc_refill_cfgs t)
    \<and> distinct queue
    \<and> sorted_release_q_2 (tcb_sc_refill_cfgs_2 tcb_scps sc_refill_cfgs) queue"

abbreviation (input) valid_release_q_pred ::
  "(obj_ref list \<Rightarrow>
    (obj_ref \<rightharpoonup> thread_state) \<Rightarrow>
    (obj_ref \<rightharpoonup> obj_ref option) \<Rightarrow>
    (obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow>
    bool) \<Rightarrow>
   'z state \<Rightarrow> bool"
  where
  "valid_release_q_pred P \<equiv>
    \<lambda>s. P (release_queue s) (tcb_sts_of s) (tcb_scps_of s) (sc_refill_cfgs_of s)"

abbreviation valid_release_q_except_set :: "obj_ref set \<Rightarrow> 'z state \<Rightarrow> bool" where
  "valid_release_q_except_set except s \<equiv> valid_release_q_except_set_2 except (release_queue s) (tcb_sts_of s) (tcb_scps_of s) (sc_refill_cfgs_of s)"

abbreviation "valid_release_q_except_2 t \<equiv> valid_release_q_except_set_2 {t}"
abbreviation "valid_release_q_except t s \<equiv> valid_release_q_except_2 t (release_queue s) (tcb_sts_of s) (tcb_scps_of s) (sc_refill_cfgs_of s)"
abbreviation "valid_release_q_2 \<equiv> valid_release_q_except_set_2 {}"
abbreviation "valid_release_q s \<equiv> valid_release_q_2 (release_queue s) (tcb_sts_of s) (tcb_scps_of s) (sc_refill_cfgs_of s)"

lemmas valid_release_q_except_set_def = valid_release_q_except_set_2_def
lemmas valid_release_q_except_def = valid_release_q_except_set_2_def
lemmas valid_release_q_def = valid_release_q_except_set_2_def

definition ready_or_release_2 where
  "ready_or_release_2 ready_qs release_q \<equiv> \<forall>t. \<not> (in_queues_2 ready_qs t \<and> in_queue_2 release_q t)"

abbreviation ready_or_release :: "'z state  \<Rightarrow> bool" where
  "ready_or_release s \<equiv> ready_or_release_2 (ready_queues s) (release_queue s)"

\<comment> \<open>Adapter for valid_sched_pred\<close>
abbreviation (input) valid_sched_valid_release_q :: "obj_ref set \<Rightarrow> valid_sched_t" where
  "valid_sched_valid_release_q S ctime cdom ct it rq rlq sa etcbs tcb_sts
                               tcb_scps tcb_faults sc_refill_cfgs sc_reps ep_qs ntfn_ps prios \<equiv>
     valid_release_q_except_set_2 S rlq tcb_sts tcb_scps sc_refill_cfgs"

\<comment> \<open>Set of all threads in all ready queues\<close>
abbreviation ready_queued_threads_2 :: "(domain \<Rightarrow> priority \<Rightarrow> obj_ref list) \<Rightarrow> obj_ref set" where
  "ready_queued_threads_2 queues \<equiv> {t. \<exists>d p. t \<in> set (queues d p)}"

\<comment> \<open>Set of all threads in all ready queues\<close>
abbreviation ready_queued_threads :: "'z state \<Rightarrow> obj_ref set" where
  "ready_queued_threads s \<equiv> ready_queued_threads_2 (ready_queues s)"

abbreviation released_if_bound_sc_tcb_at_2 ::
  "obj_ref \<Rightarrow> time \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref option) \<Rightarrow> (obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow> bool"
  where
  "released_if_bound_sc_tcb_at_2 t curtime tcb_scps sc_refill_cfgs \<equiv>
    pred_map_eq None tcb_scps t \<or> released_sc_tcb_at_pred curtime tcb_scps sc_refill_cfgs t"

abbreviation released_if_bound_sc_tcb_at :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "released_if_bound_sc_tcb_at t s \<equiv> released_if_bound_sc_tcb_at_2 t (cur_time s) (tcb_scps_of s) (sc_refill_cfgs_of s)"

abbreviation active_if_bound_sc_tcb_at_2 ::
  "obj_ref \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref option) \<Rightarrow> (obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow> bool"
  where
  "active_if_bound_sc_tcb_at_2 t tcb_scps sc_refill_cfgs \<equiv>
    pred_map_eq None tcb_scps t \<or> active_sc_tcb_at_pred tcb_scps sc_refill_cfgs t"

abbreviation active_if_bound_sc_tcb_at :: "obj_ref \<Rightarrow> 'z::state_ext state \<Rightarrow> bool" where
  "active_if_bound_sc_tcb_at t s \<equiv> active_if_bound_sc_tcb_at_2 t (tcb_scps_of s) (sc_refill_cfgs_of s)"

type_synonym released_ipc_queues_t
  = "time
     \<Rightarrow> (obj_ref \<rightharpoonup> thread_state)
     \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref option)
     \<Rightarrow> (obj_ref \<rightharpoonup> fault option)
     \<Rightarrow> (obj_ref \<rightharpoonup> sc_refill_cfg)
     \<Rightarrow> bool"

abbreviation is_blocked_on_recv_ntfn :: "thread_state \<Rightarrow> bool" where
  "is_blocked_on_recv_ntfn st \<equiv> is_blocked_on_receive st \<or> is_blocked_on_ntfn st"

abbreviation is_blocked_on_send_recv :: "thread_state \<Rightarrow> bool" where
  "is_blocked_on_send_recv st \<equiv> is_blocked_on_send st \<or> is_blocked_on_receive st"

abbreviation blocked_on_send_tcb_at :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "blocked_on_send_tcb_at t s \<equiv> pred_map is_blocked_on_send (tcb_sts_of s) t"

abbreviation blocked_on_reply_tcb_at :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "blocked_on_reply_tcb_at t s \<equiv> pred_map is_blocked_on_reply (tcb_sts_of s) t"

abbreviation blocked_on_recv_ntfn_tcb_at :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "blocked_on_recv_ntfn_tcb_at t s \<equiv> pred_map is_blocked_on_recv_ntfn (tcb_sts_of s) t"

abbreviation blocked_on_send_recv_tcb_at :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "blocked_on_send_recv_tcb_at t s \<equiv> pred_map is_blocked_on_send_recv (tcb_sts_of s) t"

definition is_timeout_fault_opt :: "fault option \<Rightarrow> bool" where
  "is_timeout_fault_opt \<equiv> case_option False is_timeout_fault"

abbreviation fault_tcb_at' :: "(fault option \<Rightarrow> bool) \<Rightarrow> obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "fault_tcb_at' P t s \<equiv> pred_map P (tcb_faults_of s) t"

abbreviation timeout_faulted_tcb_at :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "timeout_faulted_tcb_at \<equiv> fault_tcb_at' is_timeout_fault_opt"

abbreviation valid_sender_sc_tcb_at_2 ::
  "obj_ref \<Rightarrow> time \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref option) \<Rightarrow> (obj_ref \<rightharpoonup> fault option) \<Rightarrow> (obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow> bool"
  where
  "valid_sender_sc_tcb_at_2 t curtime tcb_scps tcb_faults sc_refill_cfgs \<equiv>
    pred_map is_timeout_fault_opt tcb_faults t \<and> active_sc_tcb_at_pred tcb_scps sc_refill_cfgs t
    \<or> released_if_bound_sc_tcb_at_2 t curtime tcb_scps sc_refill_cfgs"

abbreviation valid_sender_sc_tcb_at :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "valid_sender_sc_tcb_at t s \<equiv> valid_sender_sc_tcb_at_2 t (cur_time s) (tcb_scps_of s) (tcb_faults_of s) (sc_refill_cfgs_of s)"

\<comment> \<open>Sometimes useful for identifying blocked threads that must be released_if_bound_sc_tcb_at\<close>
abbreviation requires_released_if_bound_sc_tcb_at :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "requires_released_if_bound_sc_tcb_at t s
   \<equiv> blocked_on_recv_ntfn_tcb_at t s \<or> blocked_on_send_tcb_at t s \<and> \<not> timeout_faulted_tcb_at t s"

(* FIXME RT: this is no longer a suitable name. *)
definition released_ipc_queued_thread_2 :: "obj_ref \<Rightarrow> released_ipc_queues_t" where
  "released_ipc_queued_thread_2 t curtime tcb_sts tcb_scps tcb_faults sc_refill_cfgs \<equiv>
    (pred_map is_blocked_on_recv_ntfn tcb_sts t \<longrightarrow> released_if_bound_sc_tcb_at_2 t curtime tcb_scps sc_refill_cfgs)
    \<and> (pred_map is_blocked_on_send tcb_sts t \<longrightarrow> valid_sender_sc_tcb_at_2 t curtime tcb_scps tcb_faults sc_refill_cfgs)
    \<and> (pred_map is_blocked_on_reply tcb_sts t \<longrightarrow> active_if_bound_sc_tcb_at_2 t tcb_scps sc_refill_cfgs)"

definition released_ipc_queues_2 ::"released_ipc_queues_t" where
  "released_ipc_queues_2 curtime tcb_sts tcb_scps tcb_faults sc_refill_cfgs \<equiv>
    \<forall>t. released_ipc_queued_thread_2 t curtime tcb_sts tcb_scps tcb_faults sc_refill_cfgs"

abbreviation released_ipc_queues_pred :: "released_ipc_queues_t \<Rightarrow> 'z::state_ext state \<Rightarrow> bool" where
  "released_ipc_queues_pred P \<equiv>
    \<lambda>s. P (cur_time s) (tcb_sts_of s) (tcb_scps_of s) (tcb_faults_of s) (sc_refill_cfgs_of s)"
abbreviation released_ipc_queued_thread :: "obj_ref \<Rightarrow> 'z::state_ext state \<Rightarrow> bool" where
  "released_ipc_queued_thread t \<equiv> released_ipc_queues_pred (released_ipc_queued_thread_2 t)"
abbreviation released_ipc_queues :: "'z::state_ext state \<Rightarrow> bool" where
  "released_ipc_queues \<equiv> released_ipc_queues_pred released_ipc_queues_2"

lemmas released_ipc_queues_defs = released_ipc_queued_thread_2_def released_ipc_queues_2_def

\<comment> \<open>Adapter for valid_sched_pred\<close>
abbreviation (input) valid_sched_ipc_queues :: valid_sched_t where
  "valid_sched_ipc_queues ctime cdom ct it rq rlq sa etcbs sts scps faults scrcs replies
                          ep_qs ntfn_pqs prios
   \<equiv> released_ipc_queues_2 ctime sts scps faults scrcs"

(* FIXME RT: move *)
definition ep_queue_of :: "endpoint \<Rightarrow> obj_ref list option"
where
  "ep_queue_of ep \<equiv> case ep of
                      IdleEP \<Rightarrow> None
                    | SendEP x \<Rightarrow> Some x
                    | RecvEP x \<Rightarrow> Some x"

(* FIXME: makes naming consistent with _2 convention *)
\<comment> \<open>Switches nq and nr allow us to make various claims about presence in queues\<close>
definition valid_blocked_thread where
  "valid_blocked_thread nq nr except queues rlq sa ct tcb_sts tcb_scps sc_refill_cfgs t \<equiv>
   pred_map active tcb_sts t \<longrightarrow> active_sc_tcb_at_pred tcb_scps sc_refill_cfgs t
   \<longrightarrow> t \<in> except \<or> nq (in_queues_2 queues t) \<or> nr (in_queue_2 rlq t) \<or> t = ct \<or> sa = switch_thread t"

abbreviation valid_blocked_thread_kh where
  "valid_blocked_thread_kh nq nr except queues rlq sa ct kh
   \<equiv> valid_blocked_thread nq nr except queues rlq sa ct
                          (tcb_sts_of_kh kh) (tcb_scps_of_kh kh) (sc_refill_cfgs_of_kh kh)"

abbreviation valid_blocked_thread_of ::
  "(bool \<Rightarrow> bool) \<Rightarrow> (bool \<Rightarrow> bool) \<Rightarrow> obj_ref set \<Rightarrow> obj_ref \<Rightarrow> 'z::state_ext state \<Rightarrow> bool"
  where
  "valid_blocked_thread_of nq nr except t s
   \<equiv> valid_blocked_thread nq nr except
                          (ready_queues s) (release_queue s) (scheduler_action s) (cur_thread s)
                          (tcb_sts_of s) (tcb_scps_of s) (sc_refill_cfgs_of s) t"

abbreviation valid_blocked_tcb_at :: "obj_ref \<Rightarrow> 'z::state_ext state \<Rightarrow> bool" where
  "valid_blocked_tcb_at \<equiv> valid_blocked_thread_of id id {}"

definition in_ntfn_q where
  "in_ntfn_q t s \<equiv> \<exists>ptr. ntfn_at_pred (\<lambda>n. t \<in> set (ntfn_queue (ntfn_obj n))) ptr s"

(*** valid_blocked ***)

definition valid_blocked_except_set_2 where
  "valid_blocked_except_set_2 except queues rlq sa ct tcb_sts tcb_scps sc_refill_cfgs \<equiv>
    \<forall>t. valid_blocked_thread id id except queues rlq sa ct tcb_sts tcb_scps sc_refill_cfgs t"

lemmas valid_blocked_defs = valid_blocked_thread_def valid_blocked_except_set_2_def

abbreviation valid_blocked_except_set_kh where
  "valid_blocked_except_set_kh except queues rlq sa ct kh \<equiv>
    valid_blocked_except_set_2 except queues rlq sa ct
                               (tcb_sts_of_kh kh) (tcb_scps_of_kh kh) (sc_refill_cfgs_of_kh kh)"

abbreviation valid_blocked_pred ::
  "((domain \<Rightarrow> priority \<Rightarrow> obj_ref list) \<Rightarrow>
    obj_ref list \<Rightarrow>
    scheduler_action \<Rightarrow>
    obj_ref \<Rightarrow>
    (obj_ref \<rightharpoonup> thread_state) \<Rightarrow>
    (obj_ref \<rightharpoonup> obj_ref option) \<Rightarrow>
    (obj_ref \<rightharpoonup> sc_refill_cfg) \<Rightarrow>
    bool) \<Rightarrow>
   'z::state_ext state \<Rightarrow> bool" where
 "valid_blocked_pred P \<equiv>
    \<lambda>s. P (ready_queues s) (release_queue s) (scheduler_action s) (cur_thread s)
          (tcb_sts_of s) (tcb_scps_of s) (sc_refill_cfgs_of s)"

abbreviation valid_blocked_except_set :: "obj_ref set \<Rightarrow> 'z::state_ext state \<Rightarrow> bool" where
  "valid_blocked_except_set except \<equiv> valid_blocked_pred (valid_blocked_except_set_2 except)"

abbreviation "valid_blocked_except_2 t \<equiv> valid_blocked_except_set_2 {t}"
abbreviation "valid_blocked_except t \<equiv> valid_blocked_pred (valid_blocked_except_2 t)"
abbreviation "valid_blocked_2 \<equiv> valid_blocked_except_set_2 {}"
abbreviation "valid_blocked \<equiv> valid_blocked_pred valid_blocked_2"

\<comment> \<open>Adapter for valid_sched_pred\<close>
abbreviation (input) valid_sched_valid_blocked :: "obj_ref set \<Rightarrow> valid_sched_t" where
  "valid_sched_valid_blocked S ctime cdom ct it rq rlq sa etcbs tcb_sts
                             tcb_scps tcb_faults sc_refill_cfgs sc_reps ep_qs ntfn_ps prios \<equiv>
     valid_blocked_except_set_2 S rq rlq sa ct tcb_sts tcb_scps sc_refill_cfgs"

definition in_cur_domain_2 where
  "in_cur_domain_2 thread cdom ekh \<equiv> etcb_at' (\<lambda>t. etcb_domain t = cdom) ekh thread"

abbreviation in_cur_domain :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "in_cur_domain thread s \<equiv> in_cur_domain_2 thread (cur_domain s) (etcbs_of s)"

lemmas in_cur_domain_def = in_cur_domain_2_def

definition ct_in_cur_domain_2 where
  "ct_in_cur_domain_2 thread thread' sa cdom ekh \<equiv>
     sa = resume_cur_thread \<longrightarrow> thread = thread' \<or> in_cur_domain_2 thread cdom ekh"

abbreviation ct_in_cur_domain where
  "ct_in_cur_domain s \<equiv>
    ct_in_cur_domain_2 (cur_thread s) (idle_thread s) (scheduler_action s) (cur_domain s) (etcbs_of s)"

lemmas ct_in_cur_domain_def = ct_in_cur_domain_2_def

definition is_activatable_2 where
  "is_activatable_2 thread sa tcb_sts \<equiv> sa = resume_cur_thread \<longrightarrow> pred_map activatable tcb_sts thread"

abbreviation is_activatable :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool"  where
  "is_activatable thread s \<equiv> is_activatable_2 thread (scheduler_action s) (tcb_sts_of s)"

lemmas is_activatable_def = is_activatable_2_def

definition weak_valid_sched_action_2 where
  "weak_valid_sched_action_2 except curtime sa release_q tcb_sts tcb_scps sc_refill_cfgs \<equiv>
    \<forall>t. sa = switch_thread t \<and> t \<notin> except
        \<longrightarrow> pred_map runnable tcb_sts t
            \<and> released_sc_tcb_at_pred curtime tcb_scps sc_refill_cfgs t
            \<and> \<not> t \<in> set release_q"

abbreviation weak_valid_sched_action:: "'z state \<Rightarrow> bool" where
  "weak_valid_sched_action s \<equiv>
    weak_valid_sched_action_2 {} (cur_time s) (scheduler_action s) (release_queue s) (tcb_sts_of s)
                                 (tcb_scps_of s) (sc_refill_cfgs_of s)"

lemmas weak_valid_sched_action_def = weak_valid_sched_action_2_def

abbreviation weak_valid_sched_action_except_2 where
  "weak_valid_sched_action_except_2 thread \<equiv> weak_valid_sched_action_2 {thread}"

abbreviation weak_valid_sched_action_except :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
 "weak_valid_sched_action_except t s \<equiv>
    weak_valid_sched_action_2 {t} (cur_time s) (scheduler_action s) (release_queue s) (tcb_sts_of s)
                                  (tcb_scps_of s) (sc_refill_cfgs_of s)"

definition switch_in_cur_domain_2 where
  "switch_in_cur_domain_2 sa ekh cdom \<equiv>
    \<forall>t. sa = switch_thread t \<longrightarrow> in_cur_domain_2 t cdom ekh"

abbreviation switch_in_cur_domain:: "'z state \<Rightarrow> bool" where
  "switch_in_cur_domain s \<equiv> switch_in_cur_domain_2 (scheduler_action s) (etcbs_of s) (cur_domain s)"

lemmas switch_in_cur_domain_def = switch_in_cur_domain_2_def

abbreviation valid_sched_action_extras_2 where
  "valid_sched_action_extras_2 sa ct cdom etcbs tcb_sts \<equiv>
    is_activatable_2 ct sa tcb_sts \<and> switch_in_cur_domain_2 sa etcbs cdom"

abbreviation valid_sched_action_extras where
  "valid_sched_action_extras s
   \<equiv> valid_sched_action_extras_2 (scheduler_action s) (cur_thread s) (cur_domain s)
                                  (etcbs_of s) (tcb_sts_of s)"

definition valid_sched_action_2 where
  "valid_sched_action_2 wk_vsa except curtime sa ct cdom rlq etcbs tcb_sts tcb_scps sc_refill_cfgs \<equiv>
    (wk_vsa \<longrightarrow> weak_valid_sched_action_2 except curtime sa rlq tcb_sts tcb_scps sc_refill_cfgs)
    \<and> valid_sched_action_extras_2 sa ct cdom etcbs tcb_sts"

abbreviation valid_sched_action :: "'z state \<Rightarrow> bool" where
  "valid_sched_action s \<equiv>
    valid_sched_action_2 True {} (cur_time s) (scheduler_action s) (cur_thread s) (cur_domain s) (release_queue s)
                                 (etcbs_of s) (tcb_sts_of s) (tcb_scps_of s) (sc_refill_cfgs_of s)"

lemmas valid_sched_action_def = valid_sched_action_2_def

abbreviation ct_not_queued where
  "ct_not_queued s \<equiv> not_queued (cur_thread s) s"

abbreviation ct_not_in_release_q where
  "ct_not_in_release_q s \<equiv> not_in_release_q (cur_thread s) s"

definition
  "ct_not_in_q_2 queues sa ct \<equiv> sa = resume_cur_thread \<longrightarrow> not_queued_2 queues ct"

abbreviation ct_not_in_q :: "'z state \<Rightarrow> bool" where
  "ct_not_in_q s \<equiv> ct_not_in_q_2 (ready_queues s) (scheduler_action s) (cur_thread s)"

lemmas ct_not_in_q_def = ct_not_in_q_2_def

(* FIXME RT: This is currently the invariant required to show that do_reply_transfer
             can satisfy the preconditions of the scheduler.
             This could likely be strengthened to show that any live scheduling context
             is active. Such knowledge might allow us to safely remove many checks for
             active scheduling contexts in the C kernel. *)
definition active_if_reply_sc_at_2 ::
  "(obj_ref \<Rightarrow> obj_ref list option) \<Rightarrow> (obj_ref \<Rightarrow> sc_refill_cfg option) \<Rightarrow> obj_ref \<Rightarrow> bool"
  where
  "active_if_reply_sc_at_2 sc_reps sc_refill_cfgs scp
   \<equiv> ((\<lambda>rs. rs \<noteq> []) |< sc_reps) scp \<longrightarrow> pred_map active_scrc sc_refill_cfgs scp"

abbreviation non_empty_sc_replies_at :: "obj_ref \<Rightarrow> 'z::state_ext state \<Rightarrow> bool" where
  "non_empty_sc_replies_at scp s \<equiv> ((\<lambda>rs. rs \<noteq> []) |< sc_replies_of s) scp"

abbreviation active_if_reply_sc_at :: "obj_ref \<Rightarrow> 'z::state_ext state \<Rightarrow> bool" where
  "active_if_reply_sc_at scp s \<equiv> active_if_reply_sc_at_2 (sc_replies_of s) (sc_refill_cfgs_of s) scp"

definition active_reply_scs_2 ::
  "(obj_ref \<Rightarrow> obj_ref list option) \<Rightarrow> (obj_ref \<Rightarrow> sc_refill_cfg option) \<Rightarrow> bool"
  where
  "active_reply_scs_2 sc_reps sc_refill_cfgs
   \<equiv> \<forall>scp. active_if_reply_sc_at_2 sc_reps sc_refill_cfgs scp"

abbreviation active_reply_scs :: "'z::state_ext state \<Rightarrow> bool" where
  "active_reply_scs s \<equiv> active_reply_scs_2 (sc_replies_of s) (sc_refill_cfgs_of s)"

lemmas active_if_reply_sc_at_def = active_if_reply_sc_at_2_def
lemmas active_reply_scs_def = active_reply_scs_2_def
lemmas active_reply_scs_defs = active_if_reply_sc_at_def active_reply_scs_def

abbreviation priority_ordered :: "obj_ref list \<Rightarrow> (obj_ref \<rightharpoonup> priority) \<Rightarrow> bool" where
  "priority_ordered ts prios \<equiv> sorted_wrt (img_ord prios (opt_ord_rel (\<ge>))) ts"

definition sorted_ipc_queues_except_set_2 ::
  "obj_ref set \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref list) \<Rightarrow> (obj_ref \<rightharpoonup> obj_ref list) \<Rightarrow> (obj_ref \<rightharpoonup> priority) \<Rightarrow> bool" where
  "sorted_ipc_queues_except_set_2 except ep_qs ntfn_qs prios \<equiv>
   \<forall>ptr. ptr \<notin> except \<longrightarrow>
           (none_top (\<lambda>q. priority_ordered q prios) (ep_qs ptr)
            \<and> none_top (\<lambda>q. priority_ordered q prios) (ntfn_qs ptr))"

abbreviation sorted_ipc_queues_except_set :: "obj_ref set \<Rightarrow> 'z::state_ext state \<Rightarrow> bool" where
  "sorted_ipc_queues_except_set except s \<equiv>
     sorted_ipc_queues_except_set_2 except (ep_queues_of s) (ntfn_queues_of s) (prios_of s)"

abbreviation "sorted_ipc_queues_except_2 t \<equiv> sorted_ipc_queues_except_set_2 {t}"
abbreviation "sorted_ipc_queues_except t s \<equiv> sorted_ipc_queues_except_2 t (ep_queues_of s) (ntfn_queues_of s) (prios_of s)"
abbreviation "sorted_ipc_queues_2 \<equiv> sorted_ipc_queues_except_set_2 {}"
abbreviation "sorted_ipc_queues s \<equiv> sorted_ipc_queues_2 (ep_queues_of s) (ntfn_queues_of s) (prios_of s)"

lemmas sorted_ipc_queues_except_set_def = sorted_ipc_queues_except_set_2_def
lemmas sorted_ipc_queues_except_def = sorted_ipc_queues_except_set_2_def
lemmas sorted_ipc_queues_def = sorted_ipc_queues_except_set_2_def

definition valid_sched_2 where
  "valid_sched_2 wk_vsa vbl riq ctime cdom ct it queues rlq sa etcbs tcb_sts tcb_scps tcb_faults
                 sc_refill_cfgs sc_reps ep_qs ntfn_qs prios \<equiv>
    valid_ready_qs_2 queues ctime etcbs tcb_sts tcb_scps sc_refill_cfgs
    \<and> valid_release_q_2 rlq tcb_sts tcb_scps sc_refill_cfgs
    \<and> ready_or_release_2 queues rlq
    \<and> ct_not_in_q_2 queues sa ct
    \<and> valid_sched_action_2 wk_vsa {} ctime sa ct cdom rlq etcbs tcb_sts tcb_scps sc_refill_cfgs
    \<and> ct_in_cur_domain_2 ct it sa cdom etcbs
    \<and> (vbl \<longrightarrow> valid_blocked_2 queues rlq sa ct tcb_sts tcb_scps sc_refill_cfgs)
    \<and> valid_idle_etcb_2 etcbs
    \<and> (riq \<longrightarrow> released_ipc_queues_2 ctime tcb_sts tcb_scps tcb_faults sc_refill_cfgs)
    \<and> active_reply_scs_2 sc_reps sc_refill_cfgs
    \<and> active_scs_valid_2 sc_refill_cfgs
    \<and> sorted_ipc_queues_2 ep_qs ntfn_qs prios"

abbreviation valid_sched :: "'z::state_ext state \<Rightarrow> bool" where
  "valid_sched \<equiv> valid_sched_pred (valid_sched_2 True True True)"

lemmas valid_sched_def = valid_sched_2_def

abbreviation "valid_sched_except_blocked_2 \<equiv> valid_sched_2 True False True"

abbreviation valid_sched_except_blocked :: "'z::state_ext state \<Rightarrow> bool" where
  "valid_sched_except_blocked \<equiv> valid_sched_pred valid_sched_except_blocked_2"

abbreviation valid_sched_except_blocked_except_wk_sched_action_2 where
  "valid_sched_except_blocked_except_wk_sched_action_2 \<equiv> valid_sched_2 False False True"

abbreviation valid_sched_except_blocked_except_wk_sched_action :: "'z::state_ext state \<Rightarrow> bool" where
  "valid_sched_except_blocked_except_wk_sched_action
   \<equiv> valid_sched_pred valid_sched_except_blocked_except_wk_sched_action_2"

abbreviation "valid_sched_except_blocked_except_released_ipc_qs_2 \<equiv> valid_sched_2 True False False"

abbreviation valid_sched_except_blocked_except_released_ipc_qs :: "'z::state_ext state \<Rightarrow> bool" where
  "valid_sched_except_blocked_except_released_ipc_qs
   \<equiv> valid_sched_pred valid_sched_except_blocked_except_released_ipc_qs_2"

abbreviation einvs :: "det_ext state \<Rightarrow> bool" where
  "einvs \<equiv> invs and valid_list and valid_sched"


definition not_cur_thread_2 :: "obj_ref \<Rightarrow> scheduler_action \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "not_cur_thread_2 thread sa ct \<equiv> sa = resume_cur_thread \<longrightarrow> thread \<noteq> ct"

abbreviation not_cur_thread :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "not_cur_thread thread s \<equiv> not_cur_thread_2 thread (scheduler_action s) (cur_thread s)"

lemmas not_cur_thread_def = not_cur_thread_2_def

definition simple_sched_action_2 :: "scheduler_action \<Rightarrow> bool" where
  "simple_sched_action_2 action \<equiv> (case action of switch_thread t \<Rightarrow> False | _ \<Rightarrow> True)"

abbreviation simple_sched_action :: "'z state \<Rightarrow> bool" where
  "simple_sched_action s \<equiv> simple_sched_action_2 (scheduler_action s)"

lemmas simple_sched_action_def = simple_sched_action_2_def

definition schact_is_rct_2 :: "scheduler_action \<Rightarrow> bool" where
  "schact_is_rct_2 schact \<equiv> schact = resume_cur_thread"

abbreviation schact_is_rct :: "'z state \<Rightarrow> bool" where
  "schact_is_rct s \<equiv> schact_is_rct_2 (scheduler_action s)"

lemmas schact_is_rct_def = schact_is_rct_2_def

definition scheduler_act_not_2 where
"scheduler_act_not_2 sa t \<equiv> sa \<noteq> switch_thread t"


abbreviation scheduler_act_not :: "obj_ref \<Rightarrow> 'z state  \<Rightarrow> bool" where
"scheduler_act_not t s \<equiv> scheduler_act_not_2 (scheduler_action s) t"

abbreviation scheduler_act_sane :: "'z state \<Rightarrow> bool" where
"scheduler_act_sane s \<equiv> scheduler_act_not_2 (scheduler_action s) (cur_thread s)"

lemmas scheduler_act_sane_def = scheduler_act_not_2_def
lemmas scheduler_act_not_def = scheduler_act_not_2_def

(* ct_in_state' *)
abbreviation ct_in_state' :: "_ \<Rightarrow> 'z state \<Rightarrow> bool" where
  "ct_in_state' P s \<equiv> pred_map P (tcb_sts_of s) (cur_thread s)"

(* next_thread *)
definition next_thread where
  "next_thread queues \<equiv> (hd (max_non_empty_queue queues))"

(* sched_context and other thread properties *)
abbreviation sc_with_tcb_prop ::
  "obj_ref \<Rightarrow> (obj_ref \<Rightarrow> 'z state \<Rightarrow> bool) \<Rightarrow> 'z state \<Rightarrow> bool"
  where
  "sc_with_tcb_prop scp P s \<equiv> \<forall>t. heap_ref_eq scp t (tcb_scps_of s) \<longrightarrow> P t s"

abbreviation sc_not_in_release_q :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "sc_not_in_release_q scp s \<equiv> sc_with_tcb_prop scp not_in_release_q s"

abbreviation release_q_not_linked :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "release_q_not_linked scp s \<equiv> \<forall>t\<in>set (release_queue s). pred_map (\<lambda>p. p \<noteq> Some scp) (tcb_scps_of s) t"

abbreviation sc_not_in_ready_q :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "sc_not_in_ready_q scp s \<equiv> sc_with_tcb_prop scp not_queued s"

abbreviation sc_scheduler_act_not :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "sc_scheduler_act_not scp s \<equiv> sc_with_tcb_prop scp scheduler_act_not s"

abbreviation ipc_queued_thread :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "ipc_queued_thread t s \<equiv> pred_map ipc_queued_thread_state (tcb_sts_of s) t"

abbreviation not_ipc_queued_thread :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "not_ipc_queued_thread t s \<equiv> \<not> ipc_queued_thread t s"

abbreviation sc_not_in_ep_q :: "obj_ref \<Rightarrow> 'z state \<Rightarrow> bool" where
  "sc_not_in_ep_q scp s \<equiv> sc_with_tcb_prop scp not_ipc_queued_thread s"

(* This predicate declares that the current thread has a scheduling context that is
    active, ready and sufficient. *)
abbreviation ct_released where
  "ct_released s \<equiv> released_sc_tcb_at (cur_thread s) s"

(*** cur_sc_chargeable ***)

definition cur_sc_chargeable_2 where
  "cur_sc_chargeable_2 cursc curthread tcb_sts tcb_scps \<equiv>
    (\<forall>scp. pred_map_eq (Some scp) tcb_scps (curthread) \<longrightarrow> scp = cursc) \<and>
    (\<forall>tp. pred_map_eq (Some cursc) tcb_scps tp \<longrightarrow> tp = curthread \<or> pred_map inactive tcb_sts tp)"

abbreviation cur_sc_chargeable :: "'z state \<Rightarrow> bool" where
"cur_sc_chargeable s \<equiv> cur_sc_chargeable_2 (cur_sc s) (cur_thread s) (tcb_sts_of s) (tcb_scps_of s) "

lemmas cur_sc_chargeable_def = cur_sc_chargeable_2_def

\<comment> \<open>The current thread and current sc are bound (assuming sym_refs))\<close>

abbreviation cur_sc_tcb_are_bound :: "'z state \<Rightarrow> bool" where
  "cur_sc_tcb_are_bound s \<equiv> heap_ref_eq (cur_sc s) (cur_thread s) (tcb_scps_of s)"

abbreviation ct_not_blocked where
  "ct_not_blocked s \<equiv> ct_in_state (\<lambda>x. \<not>ipc_queued_thread_state x) s"

abbreviation ct_not_blocked_on_ntfn where
  "ct_not_blocked_on_ntfn s \<equiv> ct_in_state (\<lambda>x. \<not> is_blocked_on_ntfn x) s"

abbreviation ct_not_blocked_on_send where
  "ct_not_blocked_on_send s \<equiv> ct_in_state (\<lambda>st. \<not> is_blocked_on_send st) s"

abbreviation ct_not_blocked_on_receive where
  "ct_not_blocked_on_receive s \<equiv> ct_in_state (\<lambda>x. \<not> is_blocked_on_receive x) s"

abbreviation ct_not_blocked_on_reply where
  "ct_not_blocked_on_reply s \<equiv> ct_in_state (\<lambda>st. \<not> is_blocked_on_reply st) s"

\<comment> \<open>The current thread and current sc can only be bound to each other, symmetrically\<close>

definition cur_sc_tcb_only_sym_bound_2 where
  "cur_sc_tcb_only_sym_bound_2 cursc curthread tcb_scps \<equiv>
    (\<forall>scp. pred_map_eq (Some scp) tcb_scps curthread \<longrightarrow> scp = cursc) \<and>
    (\<forall>tp. pred_map_eq (Some cursc) tcb_scps tp \<longrightarrow> tp = curthread)"

abbreviation cur_sc_tcb_only_sym_bound :: "'z state \<Rightarrow> bool" where
  "cur_sc_tcb_only_sym_bound s \<equiv> cur_sc_tcb_only_sym_bound_2 (cur_sc s) (cur_thread s) (tcb_scps_of s)"

lemmas cur_sc_tcb_only_sym_bound_def = cur_sc_tcb_only_sym_bound_2_def

(* valid_refills for tcb_scps_of *)
definition
  "valid_refills_tcb_at tp s \<equiv> \<exists>scp. bound_sc_tcb_at ((=) (Some scp)) tp s \<and> valid_refills scp s"

definition ct_in_q_2 where
  "ct_in_q_2 ct rqs tcb_sts \<equiv>
    pred_map runnable tcb_sts ct \<longrightarrow> in_queues_2 rqs ct"

abbreviation ct_in_q where
  "ct_in_q s \<equiv> ct_in_q_2 (cur_thread s) (ready_queues s) (tcb_sts_of s)"

lemmas ct_in_q_def = ct_in_q_2_def

abbreviation cur_sc_active where
  "cur_sc_active s \<equiv> is_active_sc (cur_sc s) s"

abbreviation sc_bounded_release_time :: "sched_context \<Rightarrow> bool" where
  "sc_bounded_release_time sc \<equiv> cfg_bounded_release_time (sc_refill_cfg_of sc)"

\<comment> \<open>An alternative approach to dealing with the ready times.\<close>

abbreviation tcb_scs_of :: "'z state \<Rightarrow> obj_ref \<rightharpoonup> obj_ref" where
  "tcb_scs_of s \<equiv> tcbs_of s |> tcb_sched_context"

abbreviation sc_refills_of :: "'z state \<Rightarrow> obj_ref \<rightharpoonup> refill list" where
  "sc_refills_of s \<equiv> scs_of s ||> sc_refills"

abbreviation sc_refill_ready_times_of :: "'z state \<Rightarrow> obj_ref \<rightharpoonup> time" where
  "sc_refill_ready_times_of s \<equiv> sc_refills_of s |> hd_opt ||> r_time"

abbreviation tcb_refill_ready_times_of :: "'z state \<Rightarrow> obj_ref \<rightharpoonup> time" where
  "tcb_refill_ready_times_of s \<equiv> tcb_scs_of s |> sc_refill_ready_times_of s"

(* FIXME RT: this naming is inconsistent *)
abbreviation cur_sc_offset_sufficient :: "time \<Rightarrow> 'z state \<Rightarrow> bool"
where
  "cur_sc_offset_sufficient usage s \<equiv>
      cur_sc s \<noteq> idle_sc_ptr \<longrightarrow> is_refill_sufficient usage (cur_sc s) s"


section \<open>Domain list validity\<close>

(* Note: domains in the domain list should also be \<le> maxDomain, but this is not needed right now *)
definition valid_domain_list_2 :: "nat \<Rightarrow> nat \<Rightarrow> (domain \<times> domain_duration) list \<Rightarrow> bool" where
  "valid_domain_list_2 start index dlist \<equiv>
     \<comment> \<open>We need at least two entries in the schedule: One active entry and the reserved domain end
         marker at the end. Technically this is redundant with the last conjunct in this predicate,
         but it is convenient to have it spelled out.\<close>
     1 < length dlist \<and>
     \<comment> \<open>Time can only be 0 in the end marker.\<close>
     (\<forall>(d,time) \<in> set dlist. time = 0 \<longrightarrow> d = 0) \<and>
     start < length dlist \<and>
     \<comment> \<open>The start must always be a non-end-marker so that the schedule can make progress.\<close>
     dlist ! start \<noteq> (0,0) \<and>
     \<comment> \<open>The last entry in the schedule is reserved to always be an end marker.\<close>
     dlist ! (length dlist - 1) = (0,0) \<and>
     \<comment> \<open>The current index never gets to the final end marker.\<close>
     index < length dlist - 1"

abbreviation
  valid_domain_list :: "'z state \<Rightarrow> bool"
where
  "valid_domain_list \<equiv>
     \<lambda>s. valid_domain_list_2 (domain_start_index s) (domain_index s) (domain_list s)"

lemmas valid_domain_list_def = valid_domain_list_2_def

end
