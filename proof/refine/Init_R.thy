(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

theory Init_R
imports
  ArchRetype_R
  AInvs.KernelInit_AI
begin

(* A design-level counterpart to init_A_st. This is not a specification of
   kernel initialisation, but a witness that shows that invs' and the state
   relation are satisfiable. *)

section \<open>Auxiliary lemmas\<close>

(* FIXME: move to Lib *)
lemma ucast_shiftl_le_mask:
  "(ucast (x::'a::len word) :: 'b::len word) << n \<le> mask (LENGTH('a) + n)"
  by (simp add: le_mask_iff)
     word_eqI

(* FIXME: move to Lib *)
lemma is_aligned_add_mask_range:
  "\<lbrakk> is_aligned p n; x \<le> mask n \<rbrakk> \<Longrightarrow> p + x \<in> mask_range p n"
  by (auto intro: word_plus_mono_right word_plus_mono_right2 dest: is_aligned_no_overflow_mask)

(* FIXME: move to Lib *)
lemma map_add_disj_left:
  "\<lbrakk> dom f \<inter> dom g = {}; f x = Some y \<rbrakk> \<Longrightarrow> (f ++ g) x = Some y"
  by (fastforce simp: map_add_def disjoint_iff split: option.splits)

(* FIXME: move to Lib *)
lemma opt_map_empty:
  "Map.empty |> f = Map.empty"
  by (simp add: opt_map_def)

lemma pspace_dom_map_add:
  "dom ps \<inter> dom qs = {} \<Longrightarrow> pspace_dom (ps ++ qs) = pspace_dom ps \<union> pspace_dom qs"
  by (simp add: pspace_dom_def Un_commute map_add_dom_app_simps disjoint_iff
           cong: SUP_cong_simp)

lemma pspace_relation_map_add:
  "\<lbrakk> pspace_relation ps ps'; pspace_relation qs qs'; dom ps \<inter> dom qs = {};
     dom ps' \<inter> dom qs' = {} \<rbrakk>
   \<Longrightarrow> pspace_relation (ps ++ qs) (ps' ++ qs')"
  apply (subst pspace_relation_def)
  apply (simp add: pspace_dom_map_add)
  apply (rule conjI)
   apply (simp add: pspace_relation_def Un_commute)
  apply clarsimp
  apply (rename_tac x y P)
  apply (case_tac "x \<in> dom qs")
   apply (clarsimp simp: map_add_dom_app_simps)
   apply (fastforce dest: pspace_relation_absD[where ab=qs])
  apply (clarsimp simp: map_add_dom_app_simps)
  apply (frule (1) pspace_relation_absD[where ab=ps])
  apply (drule (1) bspec, clarsimp)
  apply (drule (1) map_add_disj_left[where f=ps'], simp)
  done

lemma pspace_relation_mask_range:
  "\<lbrakk> pspace_relation ps ps'; \<And>x ko. ps x = Some ko \<Longrightarrow> is_aligned x (obj_bits ko);
     ps' p = Some ko' \<rbrakk>
   \<Longrightarrow> \<exists>x ko. ps x = Some ko \<and> p \<in> mask_range x (obj_bits ko)"
  apply (rule pspace_dom_relatedE; assumption?)
  apply (frule (1) obj_relation_cuts_range_mask_range, simp)
  apply blast
  done

section \<open>Initial state\<close>

arch_requalify_facts
  caps_of_state_init_A_st_Null

definition init_irq_ctes_H :: "obj_ref \<rightharpoonup> kernel_object" where
  "init_irq_ctes_H \<equiv>
     \<lambda>p. if \<exists>irq::irq. init_irq_node_ptr + (ucast irq << cteSizeBits) = p
         then Some (KOCTE makeObject)
         else None"

definition init_cnodes_H :: "obj_ref \<rightharpoonup> nat" where
  "init_cnodes_H \<equiv>
     \<lambda>p. if \<exists>irq::irq. init_irq_node_ptr + (ucast irq << cteSizeBits) = p then Some 0 else None"

(* The idle thread's scheduling context: the two refills of init_idle_sc, with the rest of the
   refill array empty. *)
definition init_idle_sc_H :: sched_context where
  "init_idle_sc_H \<equiv>
     makeObject\<lparr>scTCB := Some idle_thread_ptr,
                scRefillMax := MIN_REFILLS,
                scRefillTail := 1,
                scRefills := [Refill 0 MAX_PERIOD, Refill MAX_PERIOD 0] @
                             replicate (minRefillLength - MIN_REFILLS) emptyRefill\<rparr>"

locale Init_R =
  fixes init_arch_objs_H :: "obj_ref \<rightharpoonup> kernel_object"
  fixes init_user_pages_H :: "obj_ref \<rightharpoonup> vmpage_size"
  fixes init_arch_tcb_H :: Structures_H.arch_tcb
  fixes init_arch_state_H :: Arch.kernel_state
begin

definition init_idle_tcb_H :: tcb where
  "init_idle_tcb_H \<equiv>
     makeObject\<lparr>tcbState := IdleThreadState,
                tcbArch := init_arch_tcb_H,
                tcbSchedContext := Some idle_sc_ptr\<rparr>"

definition init_pspace_H :: "obj_ref \<rightharpoonup> kernel_object" where
  "init_pspace_H \<equiv>
     init_irq_ctes_H ++
     [idle_thread_ptr \<mapsto> KOTCB init_idle_tcb_H] ++
     [idle_sc_ptr \<mapsto> KOSchedContext init_idle_sc_H] ++
     init_arch_objs_H"

definition init_H_st :: kernel_state where
  "init_H_st \<equiv> \<lparr>
     ksPSpace = init_pspace_H,
     gsUserPages = init_user_pages_H,
     gsCNodes = init_cnodes_H,
     gsUntypedZeroRanges = {},
     gsMaxObjectSize = card (UNIV :: machine_word set),
     ksDomScheduleIdx = 0,
     ksDomScheduleStart = 0,
     ksDomSchedule = (0, maxDomainDuration) # replicate (numDomainSchedules - 1) (0, 0),
     ksCurDomain = 0,
     ksDomainTime = 15,
     ksReadyQueues = const emptyQueue,
     ksReleaseQueue = emptyQueue,
     ksReadyQueuesL1Bitmap = const 0,
     ksReadyQueuesL2Bitmap = const 0,
     ksCurThread = idle_thread_ptr,
     ksIdleThread = idle_thread_ptr,
     ksIdleSC = idle_sc_ptr,
     ksConsumedTime = 0,
     ksCurTime = 0,
     ksCurSc = idle_sc_ptr,
     ksReprogramTimer = False,
     ksSchedulerAction = ResumeCurrentThread,
     ksInterruptState = InterruptState init_irq_node_ptr (\<lambda>_. IRQInactive),
     ksWorkUnitsCompleted = 0,
     ksArchState = init_arch_state_H,
     ksMachineState = init_machine_state\<rparr>"

(* Not a simp rule, because most lemmas directly refer to "ksPSpace s" *)
lemma ksPSpace_init_H_st:
  "ksPSpace init_H_st = init_pspace_H"
  by (simp add: init_H_st_def)

lemma init_H_st_simps[simp]:
  "gsUserPages init_H_st = init_user_pages_H"
  "gsCNodes init_H_st = init_cnodes_H"
  "gsUntypedZeroRanges init_H_st = {}"
  "gsMaxObjectSize init_H_st = card (UNIV :: machine_word set)"
  "ksDomScheduleIdx init_H_st = 0"
  "ksDomScheduleStart init_H_st = 0"
  "ksDomSchedule init_H_st = (0, maxDomainDuration) # replicate (numDomainSchedules - 1) (0, 0)"
  "ksCurDomain init_H_st = 0"
  "ksDomainTime init_H_st = 15"
  "ksReadyQueues init_H_st = const emptyQueue"
  "ksReleaseQueue init_H_st = emptyQueue"
  "ksReadyQueuesL1Bitmap init_H_st = const 0"
  "ksReadyQueuesL2Bitmap init_H_st = const 0"
  "ksCurThread init_H_st = idle_thread_ptr"
  "ksIdleThread init_H_st = idle_thread_ptr"
  "ksIdleSC init_H_st = idle_sc_ptr"
  "ksConsumedTime init_H_st = 0"
  "ksCurTime init_H_st = 0"
  "ksCurSc init_H_st = idle_sc_ptr"
  "ksReprogramTimer init_H_st = False"
  "ksSchedulerAction init_H_st = ResumeCurrentThread"
  "ksInterruptState init_H_st = InterruptState init_irq_node_ptr (\<lambda>_. IRQInactive)"
  "ksWorkUnitsCompleted init_H_st = 0"
  "ksArchState init_H_st = init_arch_state_H"
  "ksMachineState init_H_st = init_machine_state"
  by (simp_all add: init_H_st_def)

end (* Init_R *)

subsection \<open>Heap relation to the @{text init_A_st}\<close>

(* Show that the heap of init_H_st is in pspace_relation to the heap of init_A_st. Do this before
   proving invs', because it lets us cross over facts from invs and avoid reasoning about concrete
   addresses. After this, we can show the full invs', then the full state relation.

   We start with facts about the abstract initial heap that follow from invs and therefore do not
   need reasoning about concrete addresses. These are the ones we will cross over. *)

lemma init_kheap_aligned:
  "init_kheap x = Some ko \<Longrightarrow> is_aligned x (obj_bits ko)"
  using invs_psp_aligned[OF invs_A]
  by (fastforce simp: pspace_aligned_def init_A_st_simps)

lemma init_kheap_distinct:
  "\<lbrakk> init_kheap x = Some ko; init_kheap y = Some ko'; x \<noteq> y \<rbrakk>
   \<Longrightarrow> mask_range x (obj_bits ko) \<inter> mask_range y (obj_bits ko') = {}"
  using invs_distinct[OF invs_A]
  by (simp add: pspace_distinct_def init_A_st_simps mask_2pm1)

lemma init_kheap_irq_node_cap_table:
  "\<exists>cs. init_kheap (init_irq_node_ptr + (ucast (irq::irq) << cte_level_bits)) = Some (CNode 0 cs)"
  using invs_valid_irq_node[OF invs_A]
  by (auto simp: valid_irq_node_def obj_at_def is_cap_table init_A_st_simps)

lemma obj_relation_cuts_empty_cnode_0:
  "obj_relation_cuts (CNode 0 (empty_cnode 0)) x = {(x, cte_relation [])}"
  by (auto simp: well_formed_cnode_n_def empty_cnode_def cte_map_def dom_def split: if_splits)

lemma cte_relation_empty_cnode_0:
  "cte_relation [] (CNode 0 (empty_cnode 0)) (KOCTE makeObject)"
  by (simp add: cte_relation_def empty_cnode_def makeObject_cte)

lemma pspace_relation_empty_cnodes:
  "pspace_relation (\<lambda>p. if P p then Some (CNode 0 (empty_cnode 0)) else None)
                   (\<lambda>p. if P p then Some (KOCTE makeObject) else None)"
  unfolding pspace_relation_def pspace_dom_def
  by (auto simp: obj_relation_cuts_empty_cnode_0 cte_relation_empty_cnode_0
           simp del: obj_relation_cuts.simps(1)
           split: if_split_asm)

lemma init_irq_cnodes_relation:
  "pspace_relation init_irq_cnodes init_irq_ctes_H"
  by (simp add: init_irq_cnodes_def init_irq_ctes_H_def cteSizeBits_cte_level_bits
                pspace_relation_empty_cnodes)

(* Interface to the abstract initial state *)
locale Init_R_2 = Init_R +
  assumes init_arch_kheap_ArchObj:
    "\<And>p ko. init_arch_kheap p = Some ko \<Longrightarrow> is_ArchObj ko"
  assumes init_kheap_0:
    "init_kheap 0 = None"
  assumes init_irq_node_ptr_aligned:
    "is_aligned init_irq_node_ptr (size (0::irq) + cteSizeBits)"
  assumes init_arch_pspace_relation:
    "pspace_relation init_arch_kheap init_arch_objs_H"
  assumes init_arch_objs_H_type:
    "\<And>p ko. init_arch_objs_H p = Some ko \<Longrightarrow> (\<exists>ako. ko = KOArch ako) \<or> ko = KOUserData"
  assumes init_arch_tcb_relation:
    "arch_tcb_relation init_arch_tcb init_arch_tcb_H"
  assumes init_arch_state_relation:
    "(init_arch_state, init_arch_state_H) \<in> arch_state_relation (aobjs_of' init_H_st)"
begin

lemma init_arch_kheap_idle_thread:
  "init_arch_kheap idle_thread_ptr = None"
  using init_kheap_idle_thread
  by (cases "init_arch_kheap idle_thread_ptr")
     (auto simp: init_kheap_def dest: init_arch_kheap_ArchObj)

lemma init_arch_kheap_idle_sc:
  "init_arch_kheap idle_sc_ptr = None"
  using init_kheap_idle_sc
  by (cases "init_arch_kheap idle_sc_ptr")
     (auto simp: init_kheap_def dest: init_arch_kheap_ArchObj)

lemma init_arch_kheap_irq_node:
  "init_arch_kheap (init_irq_node_ptr + (ucast (irq::irq) << cte_level_bits)) = None"
  using init_kheap_irq_node_cap_table[of irq]
  by (cases "init_arch_kheap (init_irq_node_ptr + (ucast irq << cte_level_bits))")
     (auto simp: init_kheap_def dest: init_arch_kheap_ArchObj)

lemma init_irq_node_neq_idle_thread:
  "init_irq_node_ptr + (ucast (irq::irq) << cte_level_bits) \<noteq> idle_thread_ptr"
  using init_kheap_idle_thread init_kheap_irq_node_cap_table[of irq]
  by auto

lemma init_irq_node_neq_idle_sc:
  "init_irq_node_ptr + (ucast (irq::irq) << cte_level_bits) \<noteq> idle_sc_ptr"
  using init_kheap_idle_sc init_kheap_irq_node_cap_table[of irq]
  by auto

lemma init_idle_sc_size:
  "valid_sched_context_size 0"
  using invs_valid_objs[OF invs_A] init_kheap_idle_sc
  by (fastforce simp: valid_objs_def valid_obj_def init_A_st_simps)

lemma init_gen_arch_kheap_disjoint:
  "dom init_gen_kheap \<inter> dom init_arch_kheap = {}"
  by (auto simp: init_gen_kheap_def init_irq_cnodes_def init_arch_kheap_idle_thread
                 init_arch_kheap_idle_sc init_arch_kheap_irq_node
           split: if_split_asm)

lemma init_kheap_irq_node:
  "init_kheap (init_irq_node_ptr + (ucast (irq::irq) << cte_level_bits)) =
   Some (CNode 0 (empty_cnode 0))"
  using init_irq_node_neq_idle_thread init_irq_node_neq_idle_sc
  by (auto simp: init_kheap_def init_gen_kheap_def init_irq_cnodes_def map_add_def
                 init_arch_kheap_irq_node)

lemma init_kheap_cases:
  "init_kheap p = Some ko \<Longrightarrow>
   (\<exists>irq::irq. p = init_irq_node_ptr + (ucast irq << cte_level_bits)) \<and>
     ko = CNode 0 (empty_cnode 0) \<or>
   p = idle_thread_ptr \<and> ko = TCB init_idle_tcb \<or>
   p = idle_sc_ptr \<and> ko = Structures_A.SchedContext init_idle_sc 0 \<or>
   init_arch_kheap p = Some ko"
  by (auto simp: init_kheap_def init_gen_kheap_def init_irq_cnodes_def map_add_def
           split: option.splits if_split_asm)

lemma init_idle_tcb_relation:
  "tcb_relation init_idle_tcb init_idle_tcb_H"
  by (simp add: tcb_relation_def init_idle_tcb_def init_idle_tcb_H_def makeObject_tcb
                makeObject_cte fault_rel_optionation_def init_arch_tcb_relation word_bits_def
                default_domain_def minBound_word VPtr_def)

lemma init_idle_sc_relation:
  "sc_relation init_idle_sc 0 init_idle_sc_H"
  by (simp add: sc_relation_def init_idle_sc_def init_idle_sc_H_def makeObject_sc
                default_sched_context_def refills_map_def wrap_slice_def refill_map_def
                refillSize_def MIN_REFILLS_def)

lemma init_gen_pspace_relation:
  "pspace_relation init_gen_kheap
                   (init_irq_ctes_H ++
                    [idle_thread_ptr \<mapsto> KOTCB init_idle_tcb_H] ++
                    [idle_sc_ptr \<mapsto> KOSchedContext init_idle_sc_H])"
  unfolding init_gen_kheap_def
  apply (rule pspace_relation_map_add[where qs="[_ \<mapsto> _]", simplified])
     apply (rule pspace_relation_map_add[where qs="[_ \<mapsto> _]", simplified])
        apply (rule init_irq_cnodes_relation)
       apply (simp add: pspace_relation_def pspace_dom_def tcb_relation_cut_def
                        init_idle_tcb_relation)
      apply (auto simp: init_irq_cnodes_def init_irq_ctes_H_def cteSizeBits_cte_level_bits
                        init_irq_node_neq_idle_thread
                  split: if_split_asm)[2]
    apply (simp add: pspace_relation_def pspace_dom_def init_idle_sc_relation init_idle_sc_size)
   apply (auto simp: init_irq_cnodes_def init_irq_ctes_H_def cteSizeBits_cte_level_bits
                     init_irq_node_neq_idle_sc idle_ptrs_neq[symmetric]
               split: if_split_asm)
  done

(* Abstract arch objects do not overlap with the objects in init_gen_kheap. Follows directly
   from pspace_distinct on the abstract state, and therefore does not need to reason about
   concrete addresses. *)
lemma init_arch_objs_H_gen_kheap:
  "init_arch_objs_H p = Some ko' \<Longrightarrow> init_gen_kheap p = None"
  apply (rule ccontr, clarsimp)
  apply (rename_tac ko_p)
  apply (frule map_add_disj_left[OF init_gen_arch_kheap_disjoint])
  apply (drule pspace_relation_mask_range[OF init_arch_pspace_relation, rotated])
   apply (simp add: init_kheap_aligned init_kheap_def)
  apply (clarsimp simp flip: init_kheap_def)
  apply (rename_tac x ko)
  apply (frule init_kheap_aligned[THEN is_aligned_no_overflow_mask])
  apply (frule_tac x=x and ko=ko in init_kheap_distinct[rotated])
    apply (cut_tac init_gen_arch_kheap_disjoint, fastforce)
   apply (simp add: init_kheap_def)
  apply fastforce
  done

lemma init_pspace_relation:
  "pspace_relation init_kheap init_pspace_H"
  unfolding init_kheap_def init_pspace_H_def
  using init_gen_pspace_relation init_arch_pspace_relation init_gen_arch_kheap_disjoint
  by (rule pspace_relation_map_add)
     (auto simp: init_gen_kheap_def init_irq_cnodes_def init_irq_ctes_H_def
                 cteSizeBits_cte_level_bits
           dest!: init_arch_objs_H_gen_kheap
           split: if_split_asm)

lemma init_pspace_aligned':
  "pspace_aligned' init_H_st"
  by (rule pspace_aligned_cross[OF invs_psp_aligned[OF invs_A]])
     (simp add: init_A_st_simps ksPSpace_init_H_st init_pspace_relation)

lemma init_pspace_distinct':
  "pspace_distinct' init_H_st"
  by (rule pspace_distinct_cross[OF invs_distinct[OF invs_A] invs_psp_aligned[OF invs_A]])
     (simp add: init_A_st_simps ksPSpace_init_H_st init_pspace_relation)

lemma init_pspace_bounded':
  "pspace_bounded' init_H_st"
  by (rule pspace_relation_pspace_bounded'[where s="init_A_st :: det_state"])
     (simp add: init_A_st_simps ksPSpace_init_H_st init_pspace_relation)

lemma init_arch_objs_H_None:
  "p \<in> dom init_gen_kheap \<Longrightarrow> init_arch_objs_H p = None"
  by (cases "init_arch_objs_H p")
     (auto dest: init_arch_objs_H_gen_kheap)

lemma init_pspace_H_idle_thread:
  "init_pspace_H idle_thread_ptr = Some (KOTCB init_idle_tcb_H)"
  by (simp add: init_pspace_H_def map_add_def init_arch_objs_H_None init_gen_kheap_def)

lemma init_pspace_H_idle_sc:
  "init_pspace_H idle_sc_ptr = Some (KOSchedContext init_idle_sc_H)"
  by (simp add: init_pspace_H_def map_add_def init_arch_objs_H_None init_gen_kheap_def)

lemma init_pspace_H_irq_node:
  "init_pspace_H (init_irq_node_ptr + (ucast (irq::irq) << cteSizeBits)) = Some (KOCTE makeObject)"
  using init_irq_node_neq_idle_thread[of irq] init_irq_node_neq_idle_sc[of irq]
  by (auto simp: init_pspace_H_def map_add_def init_irq_ctes_H_def cteSizeBits_cte_level_bits
                 init_gen_kheap_def init_irq_cnodes_def
           dest!: init_arch_objs_H_gen_kheap
           split: option.splits if_split_asm)

lemma init_pspace_H_arch:
  "init_arch_objs_H p = Some ko \<Longrightarrow> init_pspace_H p = Some ko"
  by (simp add: init_pspace_H_def)

lemma init_pspace_H_cases:
  "init_pspace_H p = Some ko \<Longrightarrow>
   (\<exists>irq::irq. p = init_irq_node_ptr + (ucast irq << cteSizeBits)) \<and> ko = KOCTE makeObject \<or>
   p = idle_thread_ptr \<and> ko = KOTCB init_idle_tcb_H \<or>
   p = idle_sc_ptr \<and> ko = KOSchedContext init_idle_sc_H \<or>
   init_arch_objs_H p = Some ko"
  by (auto simp: init_pspace_H_def init_irq_ctes_H_def map_add_def
           split: option.splits if_split_asm)

lemma init_pspace_H_cte:
  "init_pspace_H p = Some (KOCTE cte) \<Longrightarrow> cte = makeObject"
  by (auto dest!: init_pspace_H_cases init_arch_objs_H_type)

lemma init_pspace_H_tcb:
  "init_pspace_H p = Some (KOTCB tcb) \<Longrightarrow> p = idle_thread_ptr \<and> tcb = init_idle_tcb_H"
  by (auto dest!: init_pspace_H_cases init_arch_objs_H_type)

lemma init_pspace_H_sc:
  "init_pspace_H p = Some (KOSchedContext sc) \<Longrightarrow> p = idle_sc_ptr \<and> sc = init_idle_sc_H"
  by (auto dest!: init_pspace_H_cases init_arch_objs_H_type)

lemma init_pspace_H_no_ipc_objs:
  "init_pspace_H p \<noteq> Some (KOEndpoint ep)"
  "init_pspace_H p \<noteq> Some (KONotification ntfn)"
  "init_pspace_H p \<noteq> Some (KOReply reply)"
  by (auto dest!: init_pspace_H_cases init_arch_objs_H_type)

lemma init_ko_wp_at'I:
  "\<lbrakk> init_pspace_H p = Some ko; P ko \<rbrakk> \<Longrightarrow> ko_wp_at' P p init_H_st"
  using aligned'_distinct'_ko_wp_at'I[OF _ _ init_pspace_aligned' init_pspace_distinct']
  by (fastforce simp: ksPSpace_init_H_st init_pspace_bounded')

lemma init_obj_at'_idle_thread:
  "P init_idle_tcb_H \<Longrightarrow> obj_at' P idle_thread_ptr init_H_st"
  unfolding obj_at'_real_def
  by (rule init_ko_wp_at'I[OF init_pspace_H_idle_thread]) simp

lemma init_obj_at'_idle_sc:
  "P init_idle_sc_H \<Longrightarrow> obj_at' P idle_sc_ptr init_H_st"
  unfolding obj_at'_real_def
  by (rule init_ko_wp_at'I[OF init_pspace_H_idle_sc]) simp

lemma init_irq_node_real_cte_at':
  "real_cte_at' (init_irq_node_ptr + (ucast (irq::irq) << cteSizeBits)) init_H_st"
  unfolding obj_at'_real_def
  by (rule init_ko_wp_at'I[OF init_pspace_H_irq_node]) simp

lemma init_irq_node_slot_range:
  "init_irq_node_ptr + (ucast (irq::irq) << cteSizeBits)
   \<in> mask_range init_irq_node_ptr (size (0::irq) + cteSizeBits)"
  using init_irq_node_ptr_aligned
  unfolding word_size
  by (rule is_aligned_add_mask_range)
     (rule ucast_shiftl_le_mask)

lemma init_idle_thread_range:
  "idle_thread_ptr \<in> mask_range idle_thread_ptr tcbBlockSizeBits"
  using pspace_alignedD'[OF _ init_pspace_aligned', of idle_thread_ptr]
  by (simp add: ksPSpace_init_H_st init_pspace_H_idle_thread gen_objBits_simps
                is_aligned_no_overflow_mask)

lemma init_idle_sc_range:
  "idle_sc_ptr \<in> mask_range idle_sc_ptr minSchedContextBits"
  using pspace_alignedD'[OF _ init_pspace_aligned', of idle_sc_ptr]
  by (simp add: ksPSpace_init_H_st init_pspace_H_idle_sc gen_objBits_simps init_idle_sc_H_def
                makeObject_sc is_aligned_no_overflow_mask)

lemma init_no_0_obj':
  "no_0_obj' init_H_st"
  apply (clarsimp simp: no_0_obj'_def ksPSpace_init_H_st)
  apply (rule ccontr, clarsimp)
  apply (drule pspace_relation_mask_range[OF init_pspace_relation, rotated])
   apply (erule init_kheap_aligned)
  apply (clarsimp simp: init_kheap_0)
  done

lemma init_ctes_of_Null:
  "ctes_of init_H_st p = Some cte \<Longrightarrow> cte = CTE NullCap nullMDBNode"
  by (drule ctes_of_cte_wp_atD)
     (auto simp: cte_wp_at_cases' ksPSpace_init_H_st makeObject_cte init_idle_tcb_H_def
                 makeObject_tcb tcb_cte_cases_def
           dest!: init_pspace_H_cte init_pspace_H_tcb
           split: if_split_asm)

lemma init_ctes_of_0:
  "ctes_of init_H_st 0 = None"
  apply (rule ccontr)
  apply (insert init_no_0_obj')
  apply (auto simp: cte_wp_at_cases' no_0_obj'_def
              dest!: ctes_of_cte_wp_atD tcb_cte_cases_aligned_helpers(1))
  done

lemma init_cte_wp_at'_Null:
  "cte_wp_at' P p init_H_st \<Longrightarrow> P (CTE NullCap nullMDBNode)"
  by (auto simp: cte_wp_at_ctes_of dest: init_ctes_of_Null)

lemma init_tcbs_of':
  "tcbs_of' init_H_st = [idle_thread_ptr \<mapsto> init_idle_tcb_H]"
  by (auto simp: fun_eq_iff opt_map_def ksPSpace_init_H_st init_pspace_H_idle_thread
                 projectKO_opt_tcb
           dest!: init_pspace_H_tcb
           split: option.splits kernel_object.splits)

lemma init_scs_of':
  "scs_of' init_H_st = [idle_sc_ptr \<mapsto> init_idle_sc_H]"
  by (auto simp: fun_eq_iff opt_map_def ksPSpace_init_H_st init_pspace_H_idle_sc
                 projectKO_opts_defs
           dest!: init_pspace_H_sc
           split: option.splits kernel_object.splits)

lemma init_replies_of':
  "replies_of' init_H_st = Map.empty"
  by (auto simp: fun_eq_iff opt_map_def ksPSpace_init_H_st init_pspace_H_no_ipc_objs
                 projectKO_opts_defs
           split: option.splits kernel_object.splits)

lemma init_eps_of':
  "eps_of' init_H_st = Map.empty"
  by (auto simp: fun_eq_iff opt_map_def ksPSpace_init_H_st init_pspace_H_no_ipc_objs
                 projectKO_opts_defs
           split: option.splits kernel_object.splits)

lemma init_ntfns_of':
  "ntfns_of' init_H_st = Map.empty"
  by (auto simp: fun_eq_iff opt_map_def ksPSpace_init_H_st init_pspace_H_no_ipc_objs
                 projectKO_opts_defs
           split: option.splits kernel_object.splits)

end (* Init_R_2 *)

lemma valid_mdb_ctes_Null:
  assumes null: "\<And>p cte. m p = Some cte \<Longrightarrow> cte = CTE NullCap nullMDBNode"
  assumes no_0: "m 0 = None"
  shows "valid_mdb_ctes m"
  apply (prop_tac "mdb_chain_0 m")
   apply (fastforce simp: mdb_chain_0_def mdb_next_unfold nullMDBNode_def dest: null)
  apply (auto simp: valid_mdb_ctes_def no_0_def no_0 valid_dlist_def Let_def valid_badges_def
                    caps_contained'_def mdb_chunked_def untyped_mdb'_def untyped_inc'_def
                    valid_nullcaps_def ut_revocable'_def class_links_def distinct_zombies_def
                    distinct_zombie_caps_def irq_control_def ran_def
                    gen_isCap_simps nullMDBNode_def valid_arch_badges_not_arch
              dest!: null)
  done

lemma descendants_of'_Null:
  assumes null: "\<And>p cte. m p = Some cte \<Longrightarrow> cte = CTE NullCap nullMDBNode"
  shows "descendants_of' p m = {}"
  apply (clarsimp simp: descendants_of'_def)
  apply (erule subtree.cases; clarsimp simp: mdb_next_unfold nullMDBNode_def dest!: null)
  done

lemma next_slot_empty:
  "next_slot p (const []) Map.empty = None"
  unfolding next_slot_def
  by (fastforce intro!: next_not_child_NoneI simp: next_sib_def finite_depth_def)

lemma init_domain_list_map:
  "domain_list_map ((0, -1) # replicate n (0, 0)) = (0, maxDomainDuration) # replicate n (0, 0)"
  by (simp add: maxDomainDuration_def mask_def)


(* Architecture-specific invariants, and the architecture part of the state relation that needs
   the abstract heap. *)
locale Init_R_3 = Init_R_2 +
  assumes init_arch_objs_H_valid:
    "\<And>p ko. init_arch_objs_H p = Some ko \<Longrightarrow> valid_obj' ko init_H_st"
  assumes init_arch_tcb_H_valid:
    "valid_arch_tcb' init_arch_tcb_H init_H_st"
  assumes init_valid_arch_state':
    "valid_arch_state' init_H_st"
  assumes init_pspace_canonical':
    "pspace_canonical' init_H_st"
  assumes init_pspace_in_kernel_mappings':
    "pspace_in_kernel_mappings' init_H_st"
  assumes init_H_st_global_refs':
    "global_refs' init_H_st \<subseteq> kernel_data_refs"
  assumes init_underlying_memory:
    "\<And>p. underlying_memory init_machine_state p = 0"
  assumes init_H_st_vs_valid_duplicates':
    "vs_valid_duplicates' (ksPSpace init_H_st)"
  assumes init_ghost_relation:
    "ghost_relation_wrapper_2 init_kheap init_user_pages_H init_cnodes_H init_arch_state_H"
begin

subsection \<open>Invariants\<close>

lemma init_idle_sc_H_valid:
  "valid_sched_context' init_idle_sc_H init_H_st"
  "valid_sched_context_size' init_idle_sc_H"
  using init_idle_sc_size MIN_REFILLS_refillAbsoluteMax'[OF order_refl]
  by (auto simp: valid_sched_context'_def valid_sched_context_size'_def sc_size_bounds_def
                 init_idle_sc_H_def makeObject_sc minRefillLength_def refillSize_def
                 MIN_REFILLS_def gen_objBits_simps valid_sched_context_size_def sc_const_conc
           intro!: init_obj_at'_idle_thread)

lemma init_valid_objs':
  "valid_objs' init_H_st"
  unfolding valid_objs'_def
  using init_arch_tcb_H_valid
  by (auto simp: ran_def ksPSpace_init_H_st valid_obj'_def valid_cte'_def valid_tcb'_def
                 init_idle_tcb_H_def makeObject_tcb makeObject_cte tcb_cte_cases_def
                 tcb_cte_cases_neqs VPtr_def minBound_word init_idle_sc_H_valid
           intro!: init_obj_at'_idle_sc
           dest!: init_pspace_H_cases init_arch_objs_H_valid)

lemma init_valid_mdb':
  "valid_mdb' init_H_st"
  unfolding valid_mdb'_def
  by (rule valid_mdb_ctes_Null; fact init_ctes_of_Null init_ctes_of_0)

lemma init_valid_replies':
  "valid_replies' init_H_st"
  by (simp add: valid_replies'_def is_reply_linked_def init_replies_of' opt_map_empty)

lemma init_valid_pspace':
  "valid_pspace' init_H_st"
  by (simp add: valid_pspace'_def init_valid_objs' init_valid_replies' init_pspace_aligned'
                init_pspace_distinct' init_pspace_bounded' init_pspace_canonical'
                init_pspace_in_kernel_mappings' init_no_0_obj' init_valid_mdb')

lemma init_sym_heap_reply_pointers:
  "sym_heap_reply_pointers init_H_st"
  by (simp add: sym_heap_def init_replies_of' opt_map_empty)

lemma init_if_unsafe_then_cap':
  "if_unsafe_then_cap' init_H_st"
  by (clarsimp simp: if_unsafe_then_cap'_def dest!: init_cte_wp_at'_Null)

lemma init_valid_global_refs':
  "valid_global_refs' init_H_st"
  by (auto simp: valid_global_refs'_def valid_refs'_def valid_cap_sizes'_def ran_def card_word
                 init_H_st_global_refs'
           dest!: init_ctes_of_Null)

lemma init_valid_irq_node':
  "valid_irq_node' (irq_node' init_H_st) init_H_st"
  by (simp add: valid_irq_node'_def init_irq_node_ptr_aligned init_irq_node_real_cte_at')

lemma init_valid_irq_handlers':
  "valid_irq_handlers' init_H_st"
  by (clarsimp simp: valid_irq_handlers'_def cteCaps_of_def ran_def dest!: init_ctes_of_Null)

lemma init_valid_irq_states':
  "valid_irq_states' init_H_st"
  using invs_valid_irq_states[OF invs_A]
  by (simp add: valid_irq_states_def valid_irq_masks_def valid_irq_masks'_def init_A_st_simps)

lemma init_valid_machine_state':
  "valid_machine_state' init_H_st"
  by (simp add: valid_machine_state'_def init_underlying_memory)

lemma init_irqs_masked':
  "irqs_masked' init_H_st"
  by (simp add: irqs_masked'_def)

lemma init_sched_pointers:
  "sym_heap_sched_pointers init_H_st"
  "valid_sched_pointers init_H_st"
  unfolding init_tcbs_of'
  by (auto simp: sym_heap_def valid_sched_pointers_def opt_map_def opt_pred_def
                 init_idle_tcb_H_def makeObject_tcb
           split: option.splits if_splits)

lemma init_valid_bitmaps:
  "valid_bitmaps init_H_st"
  by (simp add: valid_bitmaps_def valid_bitmapQ_def bitmapQ_def bitmapQ_no_L2_orphans_def
                bitmapQ_no_L1_orphans_def tcbQueueEmpty_def emptyHeadEndPtrs_def)

lemma init_valid_dom_schedule':
  "valid_dom_schedule' init_H_st"
  using numDomainSchedules_gt_1
  by (simp add: valid_dom_schedule'_def maxDomainDuration_def mask_def nth_Cons')

lemma init_untyped_ranges_zero':
  "untyped_ranges_zero' init_H_st"
  by (auto simp: untyped_ranges_zero_inv_def ran_def map_comp_def cteCaps_of_def
                 untypedZeroRange_def gen_isCap_simps
           dest!: init_ctes_of_Null
           split: option.splits)

theorem init_H_st_invs':
  "invs' init_H_st"
  unfolding invs'_def
  using init_valid_pspace' init_valid_bitmaps init_sym_heap_reply_pointers init_sched_pointers
        init_if_unsafe_then_cap' init_valid_global_refs' init_valid_arch_state'
        init_valid_irq_node' init_valid_irq_handlers' init_valid_irq_states'
        init_valid_machine_state' init_irqs_masked' init_valid_dom_schedule'
        init_untyped_ranges_zero'
  by simp

subsection \<open>State relation\<close>

lemma init_descendants_of':
  "descendants_of' p (ctes_of init_H_st) = {}"
  by (rule descendants_of'_Null)
     (erule init_ctes_of_Null)

lemma init_cdt_relation:
  "cdt_relation (swp cte_at (init_A_st :: det_state)) (cdt (init_A_st :: det_state))
                (ctes_of init_H_st)"
  by (auto simp: cdt_relation_def init_descendants_of' init_A_st_simps init_cdt_def
                 descendants_of_empty)

lemma init_cdt_list_relation:
  "cdt_list_relation (cdt_list (init_A_st :: det_state)) (cdt (init_A_st :: det_state))
                     (ctes_of init_H_st)"
  by (simp add: cdt_list_relation_def init_A_st_simps init_cdt_def next_slot_empty)

lemma init_revokable_relation:
  "revokable_relation (is_original_cap (init_A_st :: det_state))
                      (null_filter (caps_of_state (init_A_st :: det_state)))
                      (ctes_of init_H_st)"
  by (clarsimp simp: revokable_relation_def null_filter_def caps_of_state_init_A_st_Null
               split: if_split_asm)

lemma init_interrupt_state_relation:
  "interrupt_state_relation (interrupt_irq_node (init_A_st :: det_state))
                            (interrupt_states (init_A_st :: det_state))
                            (ksInterruptState init_H_st)"
  by (simp add: interrupt_state_relation_def irq_state_relation_def init_A_st_simps)

lemma init_ready_queues_relation:
  "ready_queues_relation (init_A_st :: det_state) init_H_st"
  by (auto simp: ready_queues_relation_def ready_queue_relation_def queue_end_valid_def
                 opt_pred_def list_queue_relation_def emptyHeadEndPtrs_def Let_def
                 headEndPtrsEmpty_def prev_queue_head_def init_A_st_simps init_tcbs_of' inQ_def
                 init_idle_tcb_H_def makeObject_tcb
           split: option.splits if_split_asm)

lemma init_release_queue_relation:
  "release_queue_relation (init_A_st :: det_state) init_H_st"
  by (auto simp: release_queue_relation_def queue_end_valid_def opt_pred_def
                 list_queue_relation_def emptyHeadEndPtrs_def prev_queue_head_def
                 init_A_st_simps init_tcbs_of' init_idle_tcb_H_def makeObject_tcb
           split: option.splits if_split_asm)

lemma init_ep_queues_relation:
  "ep_queues_relation (init_A_st :: det_state) init_H_st"
  by (simp add: ep_queues_relation_def init_eps_of' opt_map_empty)

lemma init_ntfn_queues_relation:
  "ntfn_queues_relation (init_A_st :: det_state) init_H_st"
  by (simp add: ntfn_queues_relation_def init_ntfns_of' opt_map_empty)

lemma init_sc_replies_relation:
  "sc_replies_relation (init_A_st :: det_state) init_H_st"
  unfolding sc_replies_relation_def init_scs_of' init_replies_of' opt_map_empty
  by (auto simp: init_A_st_simps init_idle_sc_H_def makeObject_sc init_idle_sc_def
                 default_sched_context_def opt_map_def prev_list_head_def scs_of_kh_def
           dest!: init_kheap_SchedContext
           split: option.splits Structures_A.kernel_object.splits)

theorem init_H_st_state_relation:
  "(init_A_st, init_H_st) \<in> state_relation"
  unfolding state_relation_def
  using init_pspace_relation init_ep_queues_relation init_ntfn_queues_relation
        init_ready_queues_relation init_release_queue_relation init_sc_replies_relation
        init_ghost_relation init_cdt_relation init_cdt_list_relation init_revokable_relation
        init_arch_state_relation init_interrupt_state_relation init_domain_list_map
  by (simp add: init_A_st_simps ksPSpace_init_H_st)

end (* Init_R_3 *)

end
