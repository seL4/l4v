(*
 * Copyright 2014, General Dynamics C4 Systems
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

chapter "Toplevel Refinement Statement"

theory Init_C
imports
  ADT_C
  Globals_Layout_C
begin

(* To show that the initial set of ADT C states is not empty, we construct a witness C state that is
   related to the design-level example state init_H_st. *)

context kernel begin

lemma Init_C_rf_sr:
  "Init_C s = lift_state_relation rf_sr `` Init_H"
  by (simp add: Init_C_def rf_sr_def)

lemma init_refinement_C:
  "Init_C s \<subseteq> lift_state_relation rf_sr `` Init_H"
  by (simp add: Init_C_rf_sr)

end (* kernel *)

section \<open>Objects of the Haskell-level example state\<close>

(* Projections from the init_H_st heap to the object types of the C state relation. *)

context begin interpretation Arch .

lemma map_to_empty_init_pspace_H[simp]:
  "map_to_eps init_pspace_H = Map.empty"
  "map_to_ntfns init_pspace_H = Map.empty"
  "map_to_asidpools init_pspace_H = Map.empty"
  "map_to_user_data_device init_pspace_H = Map.empty"
  by (auto simp: fun_eq_iff map_comp_def projectKO_opts_defs
           dest!: init_pspace_H_obj_cases
           split: option.splits)

lemma map_to_tcbs_init_pspace_H:
  "map_to_tcbs init_pspace_H = [idle_thread_ptr \<mapsto> init_idle_tcb_H]"
  by (auto simp: fun_eq_iff map_comp_def projectKO_opts_defs init_pspace_H_idle_thread
           dest!: init_pspace_H_tcb
           split: option.splits kernel_object.splits)

lemma map_to_user_data_init_pspace_H:
  "map_to_user_data init_pspace_H = [init_globals_frame \<mapsto> UserData]"
  by (auto simp: fun_eq_iff map_comp_def projectKO_opts_defs
                 init_arch_objs_H_globals_frame[THEN init_pspace_H_arch]
           dest!: init_pspace_H_cases init_arch_objs_H_cases
           split: option.splits kernel_object.splits)

lemma map_to_pdes_init_pspace_H:
  "map_to_pdes init_pspace_H =
   (\<lambda>p. if p \<in> range init_global_pd_slot
        then Some (init_global_pde_H (inv init_global_pd_slot p))
        else None)"
  apply (rule ext)
  apply (rename_tac p)
  apply (case_tac "p \<in> range init_global_pd_slot")
   apply (clarsimp simp: map_comp_def projectKO_opts_defs inj_init_global_pd_slot
                         init_arch_objs_H_slot[THEN init_pspace_H_arch])
  apply (clarsimp simp: map_comp_def projectKO_opts_defs
                  split: option.splits kernel_object.splits arch_kernel_object.splits)
  apply (fastforce simp: init_pspace_H_arch_iff dest!: init_arch_objs_H_cases)
  done

lemma map_to_ptes_init_pspace_H:
  "map_to_ptes init_pspace_H =
   (\<lambda>p. if p \<in> range init_global_pt_slot then Some InvalidPTE else None)"
  apply (rule ext)
  apply (rename_tac p)
  apply (case_tac "p \<in> range init_global_pt_slot")
   apply (clarsimp simp: map_comp_def projectKO_opts_defs
                         init_arch_objs_H_pt_slot[THEN init_pspace_H_arch])
  apply (clarsimp simp: map_comp_def projectKO_opts_defs
                  split: option.splits kernel_object.splits arch_kernel_object.splits)
  apply (fastforce simp: init_pspace_H_arch_iff dest!: init_arch_objs_H_cases)
  done

lemma dom_map_to_pdes_init_pspace_H:
  "dom (map_to_pdes init_pspace_H) = range init_global_pd_slot"
  by (auto simp: map_to_pdes_init_pspace_H split: if_split_asm)

lemma dom_map_to_ptes_init_pspace_H:
  "dom (map_to_ptes init_pspace_H) = range init_global_pt_slot"
  by (auto simp: map_to_ptes_init_pspace_H split: if_split_asm)

(* The table-sized aligned blocks of PDEs and PTEs in the example state are exactly the global
   page directory and the global page table, for the array relations of the state relation. *)
lemma init_carray_pd:
  "(is_aligned p pdBits \<and>
    (\<forall>p'. p' && ~~ mask pdBits = p \<and> is_aligned p' (objBits (the (map_to_pdes init_pspace_H p')))
          \<longrightarrow> p' \<in> dom (map_to_pdes init_pspace_H))) =
   (p = init_global_pd)"
  apply (simp add: dom_map_to_pdes_init_pspace_H init_global_pd_slots objBits_simps)
  apply (rule iffI)
   apply clarsimp
   apply (drule_tac x=p in spec)
   apply clarsimp
   apply (erule impCE)
    apply (erule notE, erule is_aligned_weaken, simp add: init_table_bits)
   apply (fastforce dest: init_global_pd_slot_aligned)
  apply (intro conjI allI impI)
   apply (cut_tac init_global_pd_aligned, simp)
  apply (rename_tac p')
  apply (cut_tac p=p' in init_global_pd_slot_cover; simp)
  done

lemma init_carray_pt:
  "(is_aligned p ptBits \<and>
    (\<forall>p'. p' && ~~ mask ptBits = p \<and> is_aligned p' (objBits (the (map_to_ptes init_pspace_H p')))
          \<longrightarrow> p' \<in> dom (map_to_ptes init_pspace_H))) =
   (p = init_global_pt)"
  apply (simp add: dom_map_to_ptes_init_pspace_H init_global_pt_slots objBits_simps)
  apply (rule iffI)
   apply clarsimp
   apply (drule_tac x=p in spec)
   apply clarsimp
   apply (erule impCE)
    apply (erule notE, erule is_aligned_weaken, simp add: init_table_bits)
   apply (fastforce dest: init_global_pt_slot_aligned)
  apply (intro conjI allI impI)
   apply (cut_tac init_global_pt_aligned, simp)
  apply (rename_tac p')
  apply (cut_tac p=p' in init_global_pt_slot_cover; simp)
  done


section \<open>Memory regions and pointer guards of the initial objects\<close>

definition init_C_tcb_region :: "machine_word set" where
  "init_C_tcb_region \<equiv> {idle_thread_ptr ..+ 2 ^ tcbBlockSizeBits}"

definition init_C_pd_region :: "machine_word set" where
  "init_C_pd_region \<equiv> {init_global_pd ..+ 2 ^ pdBits}"

definition init_C_pt_region :: "machine_word set" where
  "init_C_pt_region \<equiv> {init_global_pt ..+ 2 ^ ptBits}"

definition init_C_frame_region :: "machine_word set" where
  "init_C_frame_region \<equiv> {init_globals_frame ..+ 2 ^ pageBits}"

definition init_C_irq_region :: "machine_word set" where
  "init_C_irq_region \<equiv> {init_irq_node_ptr ..+ 2 ^ (LENGTH(irq_len) + cteSizeBits)}"

lemmas init_C_region_defs =
  init_C_tcb_region_def init_C_pd_region_def init_C_pt_region_def init_C_frame_region_def
  init_C_irq_region_def

lemmas init_C_ptr_defs =
  idle_thread_ptr_def init_globals_frame_def init_global_pt_def init_irq_node_ptr_def
  init_global_pd_def init_objs_base_def

(* The regions, in the order of their addresses. *)
lemma init_C_regions_disjoint:
  "init_C_tcb_region \<inter> init_C_frame_region = {}"
  "init_C_tcb_region \<inter> init_C_pt_region = {}"
  "init_C_tcb_region \<inter> init_C_irq_region = {}"
  "init_C_tcb_region \<inter> init_C_pd_region = {}"
  "init_C_frame_region \<inter> init_C_pt_region = {}"
  "init_C_frame_region \<inter> init_C_irq_region = {}"
  "init_C_frame_region \<inter> init_C_pd_region = {}"
  "init_C_pt_region \<inter> init_C_irq_region = {}"
  "init_C_pt_region \<inter> init_C_pd_region = {}"
  "init_C_irq_region \<inter> init_C_pd_region = {}"
  unfolding init_C_region_defs
  by (rule intvl_disjoint_unat_le;
      simp add: init_C_ptr_defs init_table_bits pageBits_def objBits_simps')+

(* Each region is disjoint from the regions that are typed before it. *)
lemma init_C_regions_fresh:
  "init_C_pd_region \<inter> init_C_tcb_region = {}"
  "init_C_pt_region \<inter> (init_C_tcb_region \<union> init_C_pd_region) = {}"
  "init_C_frame_region \<inter> (init_C_tcb_region \<union> init_C_pd_region \<union> init_C_pt_region) = {}"
  "init_C_irq_region \<inter>
   (init_C_tcb_region \<union> init_C_pd_region \<union> init_C_pt_region \<union> init_C_frame_region) = {}"
  by (simp_all add: Int_Un_distrib init_C_regions_disjoint
                    init_C_regions_disjoint[THEN trans[OF Int_commute]])

lemma init_C_regions_global_refs':
  "init_C_tcb_region \<union> init_C_pd_region \<union> init_C_pt_region \<union> init_C_irq_region =
   init_global_refs'"
  using init_irq_node_ptr_aligned init_global_pd_aligned init_global_pt_aligned
  by (simp add: init_C_region_defs init_global_refs'_def upto_intvl_eq add_mask_fold
                idle_thread_ptr_aligned word_size)

lemma init_C_frame_region_user:
  "init_C_frame_region \<subseteq> init_user_obj_range'"
proof -
  have "init_C_frame_region \<subseteq>
        {init_objs_base .. init_objs_base + mask (pageBitsForSize ARMSection)}"
    unfolding init_C_frame_region_def upto_intvl_eq[OF init_globals_frame_aligned]
    by (simp add: init_globals_frame_def init_objs_base_def pageBits_def mask_def)
  then show ?thesis
    unfolding init_user_obj_range'_def init_C_regions_global_refs'[symmetric]
    using init_C_regions_disjoint
    by blast
qed

(* The spans of the C objects are inside these regions. *)
lemma init_C_tcb_span:
  "ptr_span (tcb_ptr_to_ctcb_ptr idle_thread_ptr) \<subseteq> init_C_tcb_region"
  unfolding init_C_tcb_region_def tcb_ptr_to_ctcb_ptr_def
  apply simp
  apply (rule intvl_sub_offset)
  apply (simp add: ctcb_offset_defs objBits_simps')
  done

lemma init_C_tcb_ctes_span:
  "{idle_thread_ptr ..+ tcb_cnode_entries * size_of TYPE(cte_C)} \<subseteq> init_C_tcb_region"
  unfolding init_C_tcb_region_def
  by (rule intvl_start_le)
     (simp add: objBits_simps' tcb_cnode_entries_val)

lemma init_C_tcb_ctes_tcb_disjoint:
  "{idle_thread_ptr ..+ tcb_cnode_entries * size_of TYPE(cte_C)} \<inter>
   ptr_span (tcb_ptr_to_ctcb_ptr idle_thread_ptr) = {}"
  unfolding tcb_ptr_to_ctcb_ptr_def
  apply simp
  apply (rule intvl_disjoint_unat_le; simp add: idle_thread_ptr_def init_objs_base_def
                                                ctcb_offset_defs tcb_cnode_entries_val)
  done

lemma init_C_table_spans:
  "{init_global_pd ..+ CARD(pd_array_len) * size_of TYPE(pde_C)} = init_C_pd_region"
  "{init_global_pt ..+ CARD(pt_array_len) * size_of TYPE(pte_C)} = init_C_pt_region"
  unfolding init_C_pd_region_def init_C_pt_region_def
  by (simp_all add: init_table_bits)

lemma init_C_tcb_guard:
  "c_guard (tcb_ptr_to_ctcb_ptr idle_thread_ptr)"
  apply (rule is_aligned_c_guard[where n=ctcb_size_bits and m=2])
      apply (simp add: tcb_ptr_to_ctcb_ptr_def)
      apply (rule aligned_add_aligned[OF idle_thread_ptr_aligned];
             simp add: ctcb_offset_defs objBits_simps' is_aligned_def)
     apply (simp add: tcb_ptr_to_ctcb_ptr_def idle_thread_ptr_def init_objs_base_def
                      ctcb_offset_defs)
    apply (simp add: align_of_def)
   apply (simp add: ctcb_size_bits_def)
  apply (simp add: ctcb_size_bits_def)
  done

lemma init_C_tcb_ctes_guard:
  "\<forall>k < tcb_cnode_entries. c_guard (CTypesDefs.ptr_add (cte_Ptr idle_thread_ptr) (of_nat k))"
  apply (intro allI impI)
  apply (rule array_elem_c_guard[where sz=tcbBlockSizeBits and n=cteSizeBits and m=2,
                                 OF idle_thread_ptr_aligned _ idle_thread_ptr_neq_0];
         simp add: objBits_simps' align_of_def tcb_cnode_entries_val)
  done

(* Guards of the global tables, as arrays of entries and as objects of array type. *)
lemma init_C_pd_guard:
  "\<forall>k < CARD(pd_array_len). c_guard (CTypesDefs.ptr_add (pde_Ptr init_global_pd) (of_nat k))"
  apply (intro allI impI)
  apply (rule array_elem_c_guard[where n=pdeBits and m=2,
                                 OF init_global_pd_aligned _ init_global_pd_neq_0];
         simp add: init_table_bits align_of_def)
  done

lemma init_C_pt_guard:
  "\<forall>k < CARD(pt_array_len). c_guard (CTypesDefs.ptr_add (pte_Ptr init_global_pt) (of_nat k))"
  apply (intro allI impI)
  apply (rule array_elem_c_guard[where n=pteBits and m=2,
                                 OF init_global_pt_aligned _ init_global_pt_neq_0];
         simp add: init_table_bits align_of_def)
  done

lemma init_C_pd_array_guard:
  "c_guard (pd_Ptr init_global_pd)"
  apply (rule is_aligned_c_guard[where n=pdBits and m=2])
      apply (cut_tac init_global_pd_aligned, simp)
     apply (simp add: init_global_pd_neq_0)
    apply (simp add: align_of_def align_td_array)
   apply (simp add: init_table_bits)
  apply (simp add: init_table_bits)
  done

lemma init_C_pt_array_guard:
  "c_guard (pt_Ptr init_global_pt)"
  apply (rule is_aligned_c_guard[where n=ptBits and m=2])
      apply (cut_tac init_global_pt_aligned, simp)
     apply (simp add: init_global_pt_neq_0)
    apply (simp add: align_of_def align_td_array)
   apply (simp add: init_table_bits)
  apply (simp add: init_table_bits)
  done

lemma init_C_frame_guard:
  "c_guard (Ptr init_globals_frame :: user_data_C ptr)"
  apply (rule is_aligned_c_guard[where n=pageBits and m=2])
      apply (cut_tac init_globals_frame_aligned, simp)
     apply (simp add: init_globals_frame_neq_0)
    apply (simp add: align_of_def align_td_array)
   apply (simp add: pageBits_def)
  apply (simp add: pageBits_def)
  done

end (* Arch *)

context state_rel begin

lemma init_C_irq_span:
  "{init_irq_node_ptr ..+ CARD(intState_array_size) * size_of TYPE(cte_C)} = init_C_irq_region"
  unfolding init_C_irq_region_def
  by (simp add: objBits_simps')

lemma init_C_irq_guard:
  "\<forall>k < CARD(intState_array_size).
     c_guard (CTypesDefs.ptr_add (cte_Ptr init_irq_node_ptr) (of_nat k))"
  apply (intro allI impI)
  apply (rule array_elem_c_guard[where n=cteSizeBits and m=2,
                                 OF init_irq_node_ptr_aligned _ init_irq_node_ptr_neq_0];
         simp add: objBits_simps' align_of_def word_size)
  done

lemma init_C_irq_array_guard:
  "c_guard (Ptr init_irq_node_ptr :: (cte_C[intState_array_size]) ptr)"
  apply (rule is_aligned_c_guard[where n="LENGTH(irq_len) + cteSizeBits" and m=2])
      apply (cut_tac init_irq_node_ptr_aligned)
      apply (simp add: word_size)
     apply (simp add: init_irq_node_ptr_neq_0)
    apply (simp add: align_of_def align_td_array)
   apply (simp add: objBits_simps')
  apply (simp add: objBits_simps')
  done

end (* state_rel *)

section \<open>The heap of the example state\<close>

context kernel_m begin

abbreviation (input) idle_ctcb_ptr :: "tcb_C ptr" where
  "idle_ctcb_ptr \<equiv> tcb_ptr_to_ctcb_ptr idle_thread_ptr"

abbreviation (input) init_C_frame_ptr :: "user_data_C ptr" where
  "init_C_frame_ptr \<equiv> Ptr init_globals_frame"

(* We start with a heap that is zero everywhere and has types for all initial objects:
   idle thread TCB plus CTEs, the global page directory, the global page table, the globals
   frame, and the IRQ node. Some of these objects will then incrementally receive content, but
   no longer change their type. *)
definition init_C_hrs_tcb :: heap_raw_state where
  "init_C_hrs_tcb \<equiv> hrs_htd_update (ptr_retyps_gen 1 idle_ctcb_ptr False) (\<lambda>_. 0, empty_htd)"

definition init_C_hrs_tcb_ctes :: heap_raw_state where
  "init_C_hrs_tcb_ctes \<equiv>
     hrs_htd_update (ptr_retyps_gen tcb_cnode_entries (cte_Ptr idle_thread_ptr) True)
                    init_C_hrs_tcb"

definition init_C_hrs_pd :: heap_raw_state where
  "init_C_hrs_pd \<equiv>
     hrs_htd_update (ptr_retyps_gen CARD(pd_array_len) (pde_Ptr init_global_pd) True)
                    init_C_hrs_tcb_ctes"

definition init_C_hrs_pt :: heap_raw_state where
  "init_C_hrs_pt \<equiv>
     hrs_htd_update (ptr_retyps_gen CARD(pt_array_len) (pte_Ptr init_global_pt) True) init_C_hrs_pd"

definition init_C_hrs_frame :: heap_raw_state where
  "init_C_hrs_frame \<equiv> hrs_htd_update (ptr_retyps_gen 1 init_C_frame_ptr False) init_C_hrs_pt"

definition init_C_hrs_irq :: heap_raw_state where
  "init_C_hrs_irq \<equiv>
     hrs_htd_update (ptr_retyps_gen CARD(intState_array_size) (cte_Ptr init_irq_node_ptr) True)
                    init_C_hrs_frame"

lemmas init_C_hrs_defs =
  init_C_hrs_irq_def init_C_hrs_frame_def init_C_hrs_pt_def init_C_hrs_pd_def
  init_C_hrs_tcb_ctes_def init_C_hrs_tcb_def

lemma init_C_hrs_mem:
  "hrs_mem init_C_hrs_tcb = (\<lambda>_. 0)"
  "hrs_mem init_C_hrs_tcb_ctes = (\<lambda>_. 0)"
  "hrs_mem init_C_hrs_pd = (\<lambda>_. 0)"
  "hrs_mem init_C_hrs_pt = (\<lambda>_. 0)"
  "hrs_mem init_C_hrs_frame = (\<lambda>_. 0)"
  "hrs_mem init_C_hrs_irq = (\<lambda>_. 0)"
  by (simp_all add: init_C_hrs_defs hrs_mem_def hrs_htd_update_def)

(* Untyped regions of the intermediate heaps. *)
lemma init_C_bytes_tcb:
  "{p ..+ n} \<inter> ptr_span idle_ctcb_ptr = {} \<Longrightarrow> region_is_bytes' p n (hrs_htd init_C_hrs_tcb)"
  unfolding init_C_hrs_tcb_def hrs_htd_update
  by (rule region_is_bytes'_ptr_retyps_gen_disjoint; simp add: hrs_htd_def)

lemma init_C_bytes_tcb_ctes:
  "{p ..+ n} \<inter> init_C_tcb_region = {} \<Longrightarrow> region_is_bytes' p n (hrs_htd init_C_hrs_tcb_ctes)"
  unfolding init_C_hrs_tcb_ctes_def hrs_htd_update
  apply (rule region_is_bytes'_ptr_retyps_gen_disjoint)
   apply (rule init_C_bytes_tcb)
   apply (cut_tac init_C_tcb_span, blast)
  apply (cut_tac init_C_tcb_ctes_span, simp, blast)
  done

lemma init_C_bytes_pd:
  "{p ..+ n} \<inter> (init_C_tcb_region \<union> init_C_pd_region) = {} \<Longrightarrow>
   region_is_bytes' p n (hrs_htd init_C_hrs_pd)"
  unfolding init_C_hrs_pd_def
  by (erule region_is_bytes'_retype_step[OF init_C_bytes_tcb_ctes, rotated -1];
      simp add: init_C_pd_region_def init_C_pt_region_def init_table_bits)

lemma init_C_bytes_pt:
  "{p ..+ n} \<inter> (init_C_tcb_region \<union> init_C_pd_region \<union> init_C_pt_region) = {} \<Longrightarrow>
   region_is_bytes' p n (hrs_htd init_C_hrs_pt)"
  unfolding init_C_hrs_pt_def
  by (erule region_is_bytes'_retype_step[OF init_C_bytes_pd, rotated -1];
      simp add: init_C_pd_region_def init_C_pt_region_def init_table_bits)

lemma init_C_bytes_frame:
  "{p ..+ n} \<inter>
   (init_C_tcb_region \<union> init_C_pd_region \<union> init_C_pt_region \<union> init_C_frame_region) = {} \<Longrightarrow>
   region_is_bytes' p n (hrs_htd init_C_hrs_frame)"
  unfolding init_C_hrs_frame_def
  by (erule region_is_bytes'_retype_step[OF init_C_bytes_pt, rotated -1];
      simp add: init_C_frame_region_def pageBits_def)

lemmas init_C_tcb_ctes_bytes = init_C_bytes_tcb[OF init_C_tcb_ctes_tcb_disjoint]

lemma init_C_pd_bytes:
  "region_is_bytes' init_global_pd (CARD(pd_array_len) * size_of TYPE(pde_C))
                    (hrs_htd init_C_hrs_tcb_ctes)"
  by (rule init_C_bytes_tcb_ctes init_C_bytes_pd,
      simp only: init_C_table_spans init_C_regions_fresh)

lemma init_C_pt_bytes:
  "region_is_bytes' init_global_pt (CARD(pt_array_len) * size_of TYPE(pte_C))
                    (hrs_htd init_C_hrs_pd)"
  by (rule init_C_bytes_tcb_ctes init_C_bytes_pd,
      simp only: init_C_table_spans init_C_regions_fresh)

lemma init_C_frame_bytes:
  "region_is_bytes' (ptr_val init_C_frame_ptr) (size_of TYPE(user_data_C))
                    (hrs_htd init_C_hrs_pt)"
  using init_C_regions_fresh
  by - (rule init_C_bytes_pt, simp add: init_C_frame_region_def pageBits_def)

lemma init_C_irq_bytes:
  "region_is_bytes' init_irq_node_ptr (CARD(intState_array_size) * size_of TYPE(cte_C))
                    (hrs_htd init_C_hrs_frame)"
  by (rule init_C_bytes_frame)
     (simp only: init_C_irq_span init_C_regions_fresh)

lemma init_C_tcb_ctes_size:
  "tcb_cnode_entries * size_of TYPE(cte_C) < 2 ^ word_bits"
  by (simp add: cte_C_size word_bits_def tcb_cnode_entries_val)

lemma init_C_pd_size:
  "CARD(pd_array_len) * size_of TYPE(pde_C) < 2 ^ word_bits"
  by (simp add: cte_C_size word_bits_def)

lemma init_C_pt_size:
  "CARD(pt_array_len) * size_of TYPE(pte_C) < 2 ^ word_bits"
  by (simp add: cte_C_size word_bits_def)

lemma init_C_irq_size:
  "CARD(intState_array_size) * size_of TYPE(cte_C) < 2 ^ word_bits"
  by (simp add: cte_C_size word_bits_def)

lemma init_C_cte_not_byte:
  "typ_uinfo_t TYPE(cte_C) \<noteq> typ_uinfo_t TYPE(word8)"
  by simp

lemma init_C_pde_not_byte:
  "typ_uinfo_t TYPE(pde_C) \<noteq> typ_uinfo_t TYPE(word8)"
  by simp

lemma init_C_pte_not_byte:
  "typ_uinfo_t TYPE(pte_C) \<noteq> typ_uinfo_t TYPE(word8)"
  by simp

(* The effect of each retype step on the lifted heaps of other types. *)

lemma init_C_clift_tcb_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(tcb_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_tcb = (Map.empty :: 'a::mem_type typ_heap)"
  unfolding init_C_hrs_tcb_def
  by (subst clift_ptr_retyps_gen_other; simp add: hrs_htd_def addr_card_wb[symmetric])

lemma init_C_clift_tcb_ctes_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(cte_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_tcb_ctes = (clift init_C_hrs_tcb :: 'a::mem_type typ_heap)"
  unfolding init_C_hrs_tcb_ctes_def
  by (rule clift_ptr_retyps_gen_other_Ptr[OF init_C_tcb_ctes_bytes init_C_tcb_ctes_size])

lemma init_C_clift_pd_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pde_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_pd = (clift init_C_hrs_tcb_ctes :: 'a::mem_type typ_heap)"
  unfolding init_C_hrs_pd_def
  by (rule clift_ptr_retyps_gen_other_Ptr[OF init_C_pd_bytes init_C_pd_size])

lemma init_C_clift_pt_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pte_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_pt = (clift init_C_hrs_pd :: 'a::mem_type typ_heap)"
  unfolding init_C_hrs_pt_def
  by (rule clift_ptr_retyps_gen_other_Ptr[OF init_C_pt_bytes init_C_pt_size])

lemma init_C_clift_frame_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(user_data_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_frame = (clift init_C_hrs_pt :: 'a::mem_type typ_heap)"
  unfolding init_C_hrs_frame_def
  using init_C_frame_bytes
  by - (rule clift_ptr_retyps_gen_other; simp add: word_bits_def)

lemma init_C_clift_irq_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(cte_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_irq = (clift init_C_hrs_frame :: 'a::mem_type typ_heap)"
  unfolding init_C_hrs_irq_def
  by (rule clift_ptr_retyps_gen_other_Ptr[OF init_C_irq_bytes init_C_irq_size])

lemmas init_C_clift_others =
  init_C_clift_irq_other init_C_clift_frame_other init_C_clift_pt_other init_C_clift_pd_other
  init_C_clift_tcb_ctes_other init_C_clift_tcb_other

(* The effect of each retype step on the lifted heap of the retyped type. *)

lemma init_C_clift_tcb_tcb:
  "clift init_C_hrs_tcb = [idle_ctcb_ptr \<mapsto> from_bytes (replicate (size_of TYPE(tcb_C)) 0)]"
  unfolding init_C_hrs_tcb_def
  by (subst clift_ptr_retyp_zero;
      simp add: init_C_tcb_guard hrs_htd_def hrs_mem_def heap_list_rpbs)

lemma init_C_clift_tcb_ctes_cte:
  "clift init_C_hrs_tcb_ctes =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (cte_Ptr idle_thread_ptr) \<circ> of_nat) ` {k. k < tcb_cnode_entries}
        then Some (from_bytes (replicate (size_of TYPE(cte_C)) 0))
        else clift init_C_hrs_tcb p)"
  unfolding init_C_hrs_tcb_ctes_def
  by (rule clift_ptr_retyps_gen_prev_memset_same[OF init_C_tcb_ctes_guard init_C_tcb_ctes_bytes
                                                    init_C_cte_not_byte refl init_C_tcb_ctes_size])
     (simp add: init_C_hrs_mem heap_list_rpbs)

lemma init_C_clift_pd_pde:
  "clift init_C_hrs_pd =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (pde_Ptr init_global_pd) \<circ> of_nat) ` {k. k < CARD(pd_array_len)}
        then Some (from_bytes (replicate (size_of TYPE(pde_C)) 0))
        else clift init_C_hrs_tcb_ctes p)"
  unfolding init_C_hrs_pd_def
  by (rule clift_ptr_retyps_gen_prev_memset_same[OF init_C_pd_guard init_C_pd_bytes
                                                    init_C_pde_not_byte refl init_C_pd_size])
     (simp add: init_C_hrs_mem heap_list_rpbs)

lemma init_C_clift_pt_pte:
  "clift init_C_hrs_pt =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (pte_Ptr init_global_pt) \<circ> of_nat) ` {k. k < CARD(pt_array_len)}
        then Some (from_bytes (replicate (size_of TYPE(pte_C)) 0))
        else clift init_C_hrs_pd p)"
  unfolding init_C_hrs_pt_def
  by (rule clift_ptr_retyps_gen_prev_memset_same[OF init_C_pt_guard init_C_pt_bytes
                                                    init_C_pte_not_byte refl init_C_pt_size])
     (simp add: init_C_hrs_mem heap_list_rpbs)

(* The contents of the globals frame. The explicit constant avoids simplifier arithmetic. *)
definition init_user_data_C :: user_data_C where
  "init_user_data_C \<equiv> from_bytes (replicate (size_of TYPE(user_data_C)) 0)"

lemma init_C_clift_frame_frame:
  "clift init_C_hrs_frame = (clift init_C_hrs_pt)(init_C_frame_ptr \<mapsto> init_user_data_C)"
  unfolding init_C_hrs_frame_def init_user_data_C_def
  by (rule clift_ptr_retyp_zero[OF init_C_frame_guard init_C_frame_bytes];
      simp add: init_C_hrs_mem heap_list_rpbs del: replicate_numeral)

lemma init_C_clift_irq_cte:
  "clift init_C_hrs_irq =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (cte_Ptr init_irq_node_ptr) \<circ> of_nat) `
                  {k. k < CARD(intState_array_size)}
        then Some (from_bytes (replicate (size_of TYPE(cte_C)) 0))
        else clift init_C_hrs_frame p)"
  unfolding init_C_hrs_irq_def
  by (rule clift_ptr_retyps_gen_prev_memset_same[OF init_C_irq_guard init_C_irq_bytes
                                                    init_C_cte_not_byte refl init_C_irq_size])
     (simp add: init_C_hrs_mem heap_list_rpbs)

(* The lifted heaps after all retype steps. *)
lemma init_C_clift_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(tcb_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(cte_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pde_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pte_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(user_data_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_irq = (Map.empty :: 'a::mem_type typ_heap)"
  by (simp add: init_C_clift_others)

lemma init_C_clift_tcb:
  "clift init_C_hrs_irq = [idle_ctcb_ptr \<mapsto> from_bytes (replicate (size_of TYPE(tcb_C)) 0)]"
  by (simp add: init_C_clift_tcb_tcb init_C_clift_others tag_disj_via_td_name)

lemma init_C_clift_cte:
  "clift init_C_hrs_irq =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (cte_Ptr init_irq_node_ptr) \<circ> of_nat) `
                  {k. k < CARD(intState_array_size)} \<union>
                (CTypesDefs.ptr_add (cte_Ptr idle_thread_ptr) \<circ> of_nat) ` {k. k < tcb_cnode_entries}
        then Some (from_bytes (replicate (size_of TYPE(cte_C)) 0))
        else None)"
  by (auto simp: init_C_clift_irq_cte init_C_clift_tcb_ctes_cte init_C_clift_others
                 tag_disj_via_td_name fun_eq_iff
           cong: if_cong split: if_split)

lemma init_C_pde_Ptrs:
  "(CTypesDefs.ptr_add (pde_Ptr init_global_pd) \<circ> of_nat) ` {k. k < CARD(pd_array_len)} =
   pde_Ptr ` range init_global_pd_slot"
  by (simp add: init_global_pd_slots image_image ptr_add_def pdBits_def pdeBits_def)

lemma init_C_pte_Ptrs:
  "(CTypesDefs.ptr_add (pte_Ptr init_global_pt) \<circ> of_nat) ` {k. k < CARD(pt_array_len)} =
   pte_Ptr ` range init_global_pt_slot"
  by (simp add: init_global_pt_slots image_image ptr_add_def ptBits_def pteBits_def)

lemma init_C_clift_pde:
  "clift init_C_hrs_irq =
   (\<lambda>p. if p \<in> pde_Ptr ` range init_global_pd_slot
        then Some (from_bytes (replicate (size_of TYPE(pde_C)) 0))
        else None)"
  by (simp add: init_C_clift_pd_pde[unfolded init_C_pde_Ptrs] init_C_clift_others
                tag_disj_via_td_name
           cong: if_cong)

lemma init_C_clift_pte:
  "clift init_C_hrs_irq =
   (\<lambda>p. if p \<in> pte_Ptr ` range init_global_pt_slot
        then Some (from_bytes (replicate (size_of TYPE(pte_C)) 0))
        else None)"
  by (simp add: init_C_clift_pt_pte[unfolded init_C_pte_Ptrs] init_C_clift_others
                tag_disj_via_td_name
           cong: if_cong)

lemma init_C_clift_user_data:
  "clift init_C_hrs_irq = [init_C_frame_ptr \<mapsto> init_user_data_C]"
  by (simp add: init_C_clift_frame_frame init_C_clift_others tag_disj_via_td_name)

(* Validity of the object and array pointers. *)
lemma init_C_h_t_array_valid_irq:
  "h_t_array_valid (hrs_htd init_C_hrs_irq) (cte_Ptr init_irq_node_ptr)
                   CARD(intState_array_size)"
  unfolding init_C_hrs_irq_def hrs_htd_update
  by (rule h_t_array_valid_ptr_retyps_gen_array[OF _ init_C_irq_size]) simp

lemma init_C_h_t_valid_irq_array:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard
             (Ptr init_irq_node_ptr :: (cte_C[intState_array_size]) ptr)"
  using init_C_h_t_array_valid_irq
  by (simp add: h_t_valid_eq_array_valid init_C_irq_array_guard)

lemma init_C_h_t_array_valid_pt_steps:
  "h_t_array_valid (hrs_htd init_C_hrs_pt) p n \<Longrightarrow> h_t_array_valid (hrs_htd init_C_hrs_irq) p n"
  apply (unfold init_C_hrs_irq_def)
  apply (rule h_t_array_valid_retype_step[rotated], simp only: ptr_val.simps init_C_irq_bytes)
  apply (unfold init_C_hrs_frame_def)
  apply (rule h_t_array_valid_retype_step[rotated], cut_tac init_C_frame_bytes, simp)
  apply assumption
  done

lemma init_C_h_t_array_valid_pd_steps:
  "h_t_array_valid (hrs_htd init_C_hrs_pd) p n \<Longrightarrow> h_t_array_valid (hrs_htd init_C_hrs_irq) p n"
  apply (rule init_C_h_t_array_valid_pt_steps)
  apply (unfold init_C_hrs_pt_def)
  apply (rule h_t_array_valid_retype_step[rotated],
         simp only: ptr_val.simps init_C_pd_bytes init_C_pt_bytes)
  apply assumption
  done

lemma init_C_h_t_array_valid_tcb_ctes:
  "h_t_array_valid (hrs_htd init_C_hrs_irq) (cte_Ptr idle_thread_ptr) tcb_cnode_entries"
  apply (rule init_C_h_t_array_valid_pd_steps)
  apply (unfold init_C_hrs_pd_def)
  apply (rule h_t_array_valid_retype_step[rotated],
         simp only: ptr_val.simps init_C_pd_bytes init_C_pt_bytes)
  apply (unfold init_C_hrs_tcb_ctes_def hrs_htd_update)
  apply (rule h_t_array_valid_ptr_retyps_gen_array[OF _ init_C_tcb_ctes_size])
  apply (simp add: tcb_cnode_entries_val)
  done

lemma init_C_h_t_array_valid_pd:
  "h_t_array_valid (hrs_htd init_C_hrs_irq) (pde_Ptr init_global_pd) CARD(pd_array_len)"
  apply (rule init_C_h_t_array_valid_pd_steps)
  apply (unfold init_C_hrs_pd_def hrs_htd_update)
  apply (rule h_t_array_valid_ptr_retyps_gen_array[OF _ init_C_pd_size])
  apply simp
  done

lemma init_C_h_t_array_valid_pt:
  "h_t_array_valid (hrs_htd init_C_hrs_irq) (pte_Ptr init_global_pt) CARD(pt_array_len)"
  apply (rule init_C_h_t_array_valid_pt_steps)
  apply (unfold init_C_hrs_pt_def hrs_htd_update)
  apply (rule h_t_array_valid_ptr_retyps_gen_array[OF _ init_C_pt_size])
  apply simp
  done

lemma init_C_h_t_valid_pd:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard (pd_Ptr init_global_pd)"
  using init_C_h_t_array_valid_pd
  by (simp add: h_t_valid_eq_array_valid init_C_pd_array_guard)

lemma init_C_h_t_valid_pt:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard (pt_Ptr init_global_pt)"
  using init_C_h_t_array_valid_pt
  by (simp add: h_t_valid_eq_array_valid init_C_pt_array_guard)

lemma init_C_h_t_valid_tcb:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard idle_ctcb_ptr"
  by (simp add: h_t_valid_clift_Some_iff init_C_clift_tcb)

lemma init_C_h_t_valid_pde:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard (pde_Ptr (init_global_pd_slot idx))"
  by (simp add: h_t_valid_clift_Some_iff init_C_clift_pde)

(* The entries of the global tables are the only valid PDE and PTE pointers. *)
lemma init_C_h_t_valid_pde_iff:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard (q :: pde_C ptr) =
   (q \<in> (CTypesDefs.ptr_add (pde_Ptr init_global_pd) \<circ> of_nat) ` {k. k < CARD(pd_array_len)})"
  unfolding init_C_pde_Ptrs
  by (simp add: h_t_valid_clift_Some_iff init_C_clift_pde split: if_split)

lemma init_C_h_t_valid_pte_iff:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard (q :: pte_C ptr) =
   (q \<in> (CTypesDefs.ptr_add (pte_Ptr init_global_pt) \<circ> of_nat) ` {k. k < CARD(pt_array_len)})"
  unfolding init_C_pte_Ptrs
  by (simp add: h_t_valid_clift_Some_iff init_C_clift_pte split: if_split)

lemma array_last_slot:
  assumes eq:
    "(of_nat k :: machine_word) * of_nat sz + of_nat ((n - 1) * sz) = of_nat k' * of_nat sz"
  assumes k: "k < n"
  assumes k': "k' < n"
  assumes sz: "0 < sz"
  assumes bound: "2 * n * sz \<le> 2 ^ word_bits"
  shows "k = 0"
proof -
  have bound': "2 * n * sz \<le> 2 ^ LENGTH(machine_word_len)"
    using bound by (simp add: word_bits_def)
  have "(k + (n - 1)) * sz < 2 * n * sz"
    using k sz by simp
  note lt = order_less_le_trans[OF this bound']
  have "k' * sz < 2 * n * sz"
    using k' sz by simp
  note lt' = order_less_le_trans[OF this bound']
  have "(of_nat ((k + (n - 1)) * sz) :: machine_word) = of_nat (k' * sz)"
    using eq by (simp add: add_mult_distrib)
  then have "(k + (n - 1)) * sz = k' * sz"
    by (simp only: of_nat_inj[OF lt lt'])
  then show ?thesis
    using k' sz by simp
qed

lemmas init_C_pd_last_slot =
  array_last_slot[where n="CARD(pd_array_len)" and sz="size_of TYPE(pde_C)",
                  simplified word_bits_def, simplified]

lemmas init_C_pt_last_slot =
  array_last_slot[where n="CARD(pt_array_len)" and sz="size_of TYPE(pte_C)",
                  simplified word_bits_def, simplified]

(* The global tables are the only valid objects of table type. *)
lemma init_C_h_t_valid_pd_iff:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard (pd_Ptr p) = (p = init_global_pd)"
  apply (rule iffI)
   apply (frule h_t_valid_Array_element[where n=0], simp, simp)
   apply (drule h_t_valid_Array_element[where n="int CARD(pd_array_len) - 1"], simp, simp)
   apply (clarsimp simp: init_C_h_t_valid_pde_iff ptr_add_def)
   apply (drule (2) init_C_pd_last_slot)
   apply simp
  apply (simp add: init_C_h_t_valid_pd)
  done

lemma init_C_h_t_valid_pt_iff:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard (pt_Ptr p) = (p = init_global_pt)"
  apply (rule iffI)
   apply (frule h_t_valid_Array_element[where n=0], simp, simp)
   apply (drule h_t_valid_Array_element[where n="int CARD(pt_array_len) - 1"], simp, simp)
   apply (clarsimp simp: init_C_h_t_valid_pte_iff ptr_add_def)
   apply (drule (2) init_C_pt_last_slot)
   apply simp
  apply (simp add: init_C_h_t_valid_pt)
  done

lemma init_C_htd_safe:
  "\<lbrakk> ptr_span idle_ctcb_ptr \<subseteq> D;
     {idle_thread_ptr ..+ tcb_cnode_entries * size_of TYPE(cte_C)} \<subseteq> D;
     {init_global_pd ..+ CARD(pd_array_len) * size_of TYPE(pde_C)} \<subseteq> D;
     {init_global_pt ..+ CARD(pt_array_len) * size_of TYPE(pte_C)} \<subseteq> D;
     ptr_span init_C_frame_ptr \<subseteq> D;
     {init_irq_node_ptr ..+ CARD(intState_array_size) * size_of TYPE(cte_C)} \<subseteq> D \<rbrakk> \<Longrightarrow>
   htd_safe D (hrs_htd init_C_hrs_irq)"
  unfolding init_C_hrs_defs hrs_htd_update
  by (intro ptr_retyps_htd_safe; simp add: hrs_htd_def)

(* The non-address bits of a kernel window section entry in C, by field of pde_section. *)
definition kernel_section_attrs :: machine_word where
  "kernel_section_attrs \<equiv>
     scast pde_pde_section \<comment> \<open>pdeType\<close>
     || (1 << 10) \<comment> \<open>AP: kernel-only\<close>
     || (1 << 16) \<comment> \<open>S\<close>
     || (1 << 17) \<comment> \<open>nG\<close>"

(* The C representation of the entry of the global page directory that maps the kernel window: a
   section that is not global, not cacheable, and kernel-only. *)
definition init_pde_C :: pde_C where
  "init_pde_C \<equiv> pde_C.pde_C (ARRAY _. addrFromPPtr init_objs_base || kernel_section_attrs)"

lemma kernel_section_tag:
  "is_aligned base (pageBitsForSize ARMSection) \<Longrightarrow>
   (base || kernel_section_attrs) && 3 = (2 :: machine_word)"
  apply (simp add: is_aligned_mask mask_def kernel_section_attrs_def pde_tag_defs)
  apply word_bitwise
  apply simp
  done

lemma cpde_relation_kernel_section:
  "is_aligned base (pageBitsForSize ARMSection) \<Longrightarrow>
   cpde_relation (SectionPDE base False 0 False False False VMKernelOnly)
                 (pde_C.pde_C (ARRAY _. base || kernel_section_attrs))"
  apply (simp add: cpde_relation_def Let_def pde_lift_def pde_get_tag_def pde_tag_defs
                   pde_pde_section_lift_def s_from_cacheable_def tex_from_cacheable_def
                   b_from_cacheable_def ap_from_vm_rights_def mask_def kernel_section_tag)
  apply (simp add: is_aligned_mask mask_def kernel_section_attrs_def pde_tag_defs)
  apply word_bitwise
  apply simp
  done

lemma pde_stored_asid_kernel_section:
  "is_aligned base (pageBitsForSize ARMSection) \<Longrightarrow>
   pde_stored_asid (pde_C.pde_C (ARRAY _. base || kernel_section_attrs)) = None"
  by (simp add: pde_stored_asid_def pde_get_tag_def pde_tag_defs mask_def kernel_section_tag)

lemma cpde_relation_init_pde_C:
  "cpde_relation (init_global_pde_H init_kernel_pd_index) init_pde_C"
  unfolding init_global_pde_H_kernel init_pde_C_def
  by (rule cpde_relation_kernel_section[OF init_kernel_section_aligned])

lemma pde_stored_asid_init_pde_C:
  "pde_stored_asid init_pde_C = None"
  unfolding init_pde_C_def
  by (rule pde_stored_asid_kernel_section[OF init_kernel_section_aligned])

(* The final heap of the example state *)
definition init_C_hrs_upd :: "tcb_C \<Rightarrow> heap_raw_state" where
  "init_C_hrs_upd tcb \<equiv>
     hrs_mem_update
       (heap_update (pde_Ptr (init_global_pd_slot init_kernel_pd_index)) init_pde_C)
       (hrs_mem_update (heap_update idle_ctcb_ptr tcb) init_C_hrs_irq)"

lemma init_C_hrs_upd_htd[simp]:
  "hrs_htd (init_C_hrs_upd tcb) = hrs_htd init_C_hrs_irq"
  by (simp add: init_C_hrs_upd_def)

lemma init_C_hrs_upd_clift_same:
  "\<lbrakk> typ_uinfo_t TYPE(tcb_C) \<bottom>\<^sub>t typ_uinfo_t TYPE('a);
     typ_uinfo_t TYPE(pde_C) \<bottom>\<^sub>t typ_uinfo_t TYPE('a) \<rbrakk> \<Longrightarrow>
   clift (init_C_hrs_upd tcb) = (clift init_C_hrs_irq :: 'a::mem_type typ_heap)"
  unfolding init_C_hrs_upd_def
  by (simp add: clift_heap_update_same init_C_h_t_valid_pde init_C_h_t_valid_tcb)

lemma init_C_hrs_upd_clift_tcb:
  "clift (init_C_hrs_upd tcb) = [idle_ctcb_ptr \<mapsto> tcb]"
  unfolding init_C_hrs_upd_def
  by (simp add: clift_heap_update_same clift_heap_update init_C_h_t_valid_pde
                init_C_h_t_valid_tcb init_C_clift_tcb tag_disj_via_td_name)

lemma init_C_hrs_upd_clift_pde:
  "clift (init_C_hrs_upd tcb) =
   (clift init_C_hrs_irq)(pde_Ptr (init_global_pd_slot init_kernel_pd_index) \<mapsto> init_pde_C)"
  unfolding init_C_hrs_upd_def
  by (simp add: clift_heap_update clift_heap_update_same[OF init_C_h_t_valid_tcb]
                init_C_h_t_valid_pde tag_disj_via_td_name)

lemma init_C_hrs_upd_clift_cte:
  "clift (init_C_hrs_upd tcb) = (clift init_C_hrs_irq :: cte_C typ_heap)"
  by (rule init_C_hrs_upd_clift_same; rule tag_disj_via_td_name; simp)

lemma init_C_hrs_upd_clift_pte:
  "clift (init_C_hrs_upd tcb) = (clift init_C_hrs_irq :: pte_C typ_heap)"
  by (rule init_C_hrs_upd_clift_same; rule tag_disj_via_td_name; simp)

lemma init_C_hrs_upd_clift_user_data:
  "clift (init_C_hrs_upd tcb) = [init_C_frame_ptr \<mapsto> init_user_data_C]"
  by (simp add: init_C_hrs_upd_clift_same init_C_clift_user_data tag_disj_via_td_name)

lemma init_C_hrs_upd_clift_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(tcb_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(cte_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pde_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pte_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(user_data_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift (init_C_hrs_upd tcb) = (Map.empty :: 'a::mem_type typ_heap)"
  by (simp add: init_C_hrs_upd_clift_same init_C_clift_other)

lemma init_C_hrs_upd_clift_empty:
  "(clift (init_C_hrs_upd tcb) :: endpoint_C typ_heap) = Map.empty"
  "(clift (init_C_hrs_upd tcb) :: notification_C typ_heap) = Map.empty"
  "(clift (init_C_hrs_upd tcb) :: asid_pool_C typ_heap) = Map.empty"
  "(clift (init_C_hrs_upd tcb) :: user_data_device_C typ_heap) = Map.empty"
  by (rule init_C_hrs_upd_clift_other; (rule tag_disj_via_td_name)?; simp)+

section \<open>The example state\<close>

definition init_idle_tcb_C :: tcb_C where
  "init_idle_tcb_C \<equiv>
     tcb_C.tcb_C
       (arch_tcb_C (user_context_C (ARRAY _. 0))) \<comment> \<open>tcbArch\<close>
       (thread_state_C
          (ARRAY i. if i = 0 then scast ThreadState_IdleThreadState else 0)) \<comment> \<open>tcbState\<close>
       0 \<comment> \<open>tcbFlags\<close>
       NULL \<comment> \<open>tcbBoundNotification\<close>
       (seL4_Fault_C (ARRAY _. 0)) \<comment> \<open>tcbFault\<close>
       (lookup_fault_C (ARRAY _. 0)) \<comment> \<open>tcbLookupFailure\<close>
       0 \<comment> \<open>tcbDomain\<close>
       0 \<comment> \<open>tcbMCP\<close>
       0 \<comment> \<open>tcbPriority\<close>
       (of_nat timeSlice) \<comment> \<open>tcbTimeSlice\<close>
       0 \<comment> \<open>tcbFaultHandler\<close>
       0 \<comment> \<open>tcbIPCBuffer\<close>
       NULL \<comment> \<open>tcbSchedNext\<close>
       NULL \<comment> \<open>tcbSchedPrev\<close>
       NULL \<comment> \<open>tcbEPNext\<close>
       NULL \<comment> \<open>tcbEPPrev\<close>"

lemma ctcb_relation_init_idle_tcb:
  "ctcb_relation init_idle_tcb_H init_idle_tcb_C"
  unfolding ctcb_relation_def makeObject_tcb init_idle_tcb_H_def init_idle_tcb_C_def
  by (simp add: minBound_word cthread_state_relation_def thread_state_lift_def ThreadState_defs
                mask_def carch_tcb_relation_def ccontext_relation_def init_arch_tcb_H_def
                atcbContextGet_def atcbContextSet_def newArchTCB_def empty_context_def
                cregs_relation_def option_to_ptr_def option_to_0_def
                unat_of_nat_timeSlice cfault_rel_def seL4_Fault_lift_def
                seL4_Fault_get_tag_def Let_def lookup_fault_lift_def lookup_fault_get_tag_def
                seL4_Fault_NullFault_def is_cap_fault_def option_to_ctcb_ptr_def)

(* The global variables of the example state. Globals that do not occur in the state relation
   remain unspecified. *)
definition init_C_globals :: globals where
  "init_C_globals \<equiv>
     undefined\<lparr>
       t_hrs_' := init_C_hrs_upd init_idle_tcb_C,
       phantom_machine_state_' := init_machine_state,
       ghost'state_' := (init_user_pages_H, init_cnodes_H, \<lambda>_. 0),
       ksReadyQueues_' := ARRAY _. tcb_queue_C NULL NULL,
       ksReadyQueuesL1Bitmap_' := ARRAY _. 0,
       ksReadyQueuesL2Bitmap_' := ARRAY _. ARRAY _. 0,
       ksCurThread_' := idle_ctcb_ptr,
       ksIdleThread_' := idle_ctcb_ptr,
       ksSchedulerAction_' := NULL,
       intStateIRQTable_' := ARRAY _. scast Kernel_C.IRQInactive,
       ksWorkUnitsCompleted_' := 0,
       ksDomSchedule_' := ARRAY i. if i = 0 then maxDomainDuration else 0,
       ksDomScheduleIdx_' := 0,
       ksDomScheduleStart_' := 0,
       ksCurDomain_' := 0,
       ksDomainTime_' := 15,
       armKSASIDTable_' := ARRAY _. NULL,
       armKSNextASID_' := hwASIDMin,
       armKSHWASIDTable_' := ARRAY _. 0
     \<rparr>"

lemma t_hrs_init_C_globals[simp]:
  "t_hrs_' init_C_globals = init_C_hrs_upd init_idle_tcb_C"
  by (simp add: init_C_globals_def)

lemma init_C_ready_queues_relation:
  "cready_queues_relation (ksReadyQueues init_H_st) (ksReadyQueues_' init_C_globals)"
  by (simp add: cready_queues_relation_def init_C_globals_def ctcb_queue_relation_def
                emptyHeadEndPtrs_def option_to_ctcb_ptr_def index_fcp_const)

lemma init_C_bitmap_L1_relation:
  "cbitmap_L1_relation (ksReadyQueuesL1Bitmap_' init_C_globals) (ksReadyQueuesL1Bitmap init_H_st)"
  by (simp add: cbitmap_L1_relation_def init_C_globals_def index_fcp_const)

lemma init_C_bitmap_L2_relation:
  "cbitmap_L2_relation (ksReadyQueuesL2Bitmap_' init_C_globals) (ksReadyQueuesL2Bitmap init_H_st)"
  by (simp add: cbitmap_L2_relation_def init_C_globals_def index_fcp_const)

lemma init_C_scheduler_action_relation:
  "cscheduler_action_relation (ksSchedulerAction init_H_st) (ksSchedulerAction_' init_C_globals)"
  by (simp add: cscheduler_action_relation_def init_C_globals_def)

lemma init_C_machine_state_relation:
  "cmachine_state_relation (ksMachineState init_H_st) init_C_globals"
  by (simp add: cmachine_state_relation_def init_C_globals_def)

lemma init_C_ghost_size_rel:
  "ghost_size_rel (ghost'state_' init_C_globals) (gsMaxObjectSize init_H_st)"
  by (simp add: ghost_size_rel_def init_C_globals_def ghost_assertion_data_get_def)

lemma init_C_dom_schedule_relation:
  "cdom_schedule_relation (ksDomSchedule init_H_st) (ksDomSchedule_' init_C_globals)"
  apply (clarsimp simp: cdom_schedule_relation_def init_C_globals_def
                        unat_domScheduleLength_to_H[symmetric] dom_schedule_len_def[symmetric]
                        dom_schedule_len_val
                  simp del: replicate_numeral)
  apply (rename_tac n)
  apply (case_tac "n = 0";
         simp add: dom_schedule_entry_relation_def maxDomainDuration_def mask_def
              del: replicate_numeral)
  done

lemma heap_to_user_data_init_pspace_H:
  "heap_to_user_data init_pspace_H um =
   [init_globals_frame \<mapsto> byte_to_word_heap um init_globals_frame]"
  "heap_to_device_data init_pspace_H um = Map.empty"
  by (simp_all add: fun_eq_iff heap_to_user_data_def heap_to_device_data_def Let_def
                    map_to_user_data_init_pspace_H
               split: if_split)

lemma tcb_cte_slots_tcb_cnode_entries:
  "tcb_cte_slots = tcb_cnode_entries"
  by (simp add: tcb_cte_slots_def tcb_cnode_entries_val)

lemma init_C_cpspace_cte_relation:
  "cpspace_cte_relation init_pspace_H (init_C_hrs_upd tcb)"
  unfolding map_to_ctes_init_pspace_H init_C_hrs_upd_clift_cte init_C_clift_cte
  apply (rule cmap_relation_If_upd)
     apply (simp add: cmap_relation_def)
    apply (rule ccte_relation_makeObject[simplified makeObject_cte])
   apply (simp add: image_Un image_image ptr_add_def objBits_simps' cte_C_size
                    tcb_cte_slots_tcb_cnode_entries)
  apply simp
  done

lemma init_C_cpspace_pde_relation:
  "cpspace_pde_relation init_pspace_H (init_C_hrs_upd tcb)"
  unfolding init_C_hrs_upd_clift_pde init_C_clift_pde cmap_relation_def
            dom_map_to_pdes_init_pspace_H
  apply (rule conjI)
   apply (simp add: dom_if insert_absorb)
  apply (clarsimp simp: map_to_pdes_init_pspace_H inj_init_global_pd_slot)
  apply (rename_tac idx)
  apply (case_tac "idx = init_kernel_pd_index";
         simp add: cpde_relation_init_pde_C init_global_pde_H_invalid
                   cpde_relation_makeObject[unfolded makeObject_pde, simplified]
                   inj_eq[OF inj_init_global_pd_slot])
  done

lemma init_C_cpspace_pte_relation:
  "cpspace_pte_relation init_pspace_H (init_C_hrs_upd tcb)"
  unfolding map_to_ptes_init_pspace_H init_C_hrs_upd_clift_pte init_C_clift_pte
  apply (rule cmap_relation_If_upd)
     apply (simp add: cmap_relation_def)
    apply (rule cpte_relation_makeObject[simplified makeObject_pte])
   apply simp
  apply simp
  done

lemma init_C_cuser_user_data_relation:
  "cuser_user_data_relation (byte_to_word_heap (underlying_memory init_machine_state) p)
                            init_user_data_C"
proof -
  have zs: "(replicate (size_of TYPE(user_data_C)) 0 :: word8 list) = replicate (2 ^ pageBits) 0"
    by (simp add: pageBits_def del: replicate_numeral)
  show ?thesis
    unfolding cuser_user_data_relation_def init_user_data_C_def zs
    by (simp add: user_data_C_words_from_bytes_zero[OF refl] byte_to_word_heap_def Let_def
                  init_machine_state_def init_underlying_memory_def word_rcat_bl of_bl_append
             del: replicate_numeral)
qed

lemma init_C_cpspace_user_data_relation:
  "cpspace_user_data_relation init_pspace_H (underlying_memory (ksMachineState init_H_st))
                              (init_C_hrs_upd tcb)"
  by (simp add: heap_to_user_data_init_pspace_H init_C_hrs_upd_clift_user_data cmap_relation_def
                init_C_cuser_user_data_relation)

lemma init_C_cpspace_pde_array_relation:
  "cpspace_pde_array_relation init_pspace_H (init_C_hrs_upd tcb)"
  using init_carray_pd
  by (simp add: carray_map_relation_def init_C_h_t_valid_pd_iff)

lemma init_C_cpspace_pte_array_relation:
  "cpspace_pte_array_relation init_pspace_H (init_C_hrs_upd tcb)"
  using init_carray_pt
  by (simp add: carray_map_relation_def init_C_h_t_valid_pt_iff)

lemma init_C_pde_stored_asid:
  "pde_stored_asid \<circ>\<^sub>m clift (init_C_hrs_upd tcb) \<circ>\<^sub>m f = Map.empty"
  by (auto simp: fun_eq_iff map_comp_def init_C_hrs_upd_clift_pde init_C_clift_pde
                 pde_stored_asid_from_bytes_zero[simplified] pde_stored_asid_init_pde_C
           split: option.split if_split_asm)

lemma init_C_cpspace_relation:
  "cpspace_relation (ksPSpace init_H_st) (underlying_memory (ksMachineState init_H_st))
                    (t_hrs_' init_C_globals)"
  using init_C_cpspace_user_data_relation[of init_idle_tcb_C]
  by (simp add: cpspace_relation_def ksPSpace_init_H_st init_C_cpspace_cte_relation
                init_C_cpspace_pde_relation init_C_cpspace_pte_relation
                init_C_cpspace_pde_array_relation[simplified]
                init_C_cpspace_pte_array_relation[simplified]
                heap_to_user_data_init_pspace_H
                cmap_relation_def[where as=Map.empty]
                cmap_relation_def[where as="[p \<mapsto> v]" for p v] init_C_hrs_upd_clift_empty
                map_to_tcbs_init_pspace_H init_C_hrs_upd_clift_tcb ctcb_relation_init_idle_tcb)

lemma init_C_tcb_cte_array_relation:
  "tcb_cte_array_relation init_H_st init_C_globals"
  by (clarsimp simp: cvariable_array_map_relation_def ksPSpace_init_H_st
                     map_to_tcbs_init_pspace_H
                     init_C_h_t_array_valid_tcb_ctes[simplified tcb_cnode_entries_val]
               split: if_split_asm)

lemma init_C_spans_global_refs':
  "ptr_span idle_ctcb_ptr \<subseteq> init_global_refs'"
  "{idle_thread_ptr ..+ tcb_cnode_entries * size_of TYPE(cte_C)} \<subseteq> init_global_refs'"
  "{init_global_pd ..+ CARD(pd_array_len) * size_of TYPE(pde_C)} \<subseteq> init_global_refs'"
  "{init_global_pt ..+ CARD(pt_array_len) * size_of TYPE(pte_C)} \<subseteq> init_global_refs'"
  "{init_irq_node_ptr ..+ CARD(intState_array_size) * size_of TYPE(cte_C)} \<subseteq> init_global_refs'"
  unfolding init_C_regions_global_refs'[symmetric] init_C_table_spans init_C_irq_span
  using init_C_tcb_span init_C_tcb_ctes_span
  by blast+

lemma init_C_frame_span:
  "ptr_span init_C_frame_ptr = init_C_frame_region"
  by (simp add: init_C_frame_region_def pageBits_def)

end (* kernel_m *)

section \<open>The example state is an initial state\<close>

(* Collect the symbol layout assumptions and other state independent assumptions that are used
   in the state relation. Anything that satisfies these assumptions will produce a valid
   initial state. *)
locale init_C_layout_assms = state_rel +
  assumes init_irq_node_symbol: "symbol_table ''intStateIRQNode'' = init_irq_node_ptr"
  assumes init_global_pd_symbol: "symbol_table ''armKSGlobalPD'' = init_global_pd"
  assumes init_global_pt_symbol: "symbol_table ''armKSGlobalPT'' = init_global_pt"
  assumes init_kernel_vspace: "armKSKernelVSpace_C = arm_kernel_vspace init_arch_state"
  assumes init_domain_kernel_data: "- domain \<subseteq> kernel_data_refs"
  assumes init_global_refs_domain: "init_global_refs' \<subseteq> domain"
  assumes init_globals_list_distinct:
    "globals_list_distinct (- kernel_data_refs) symbol_table globals_list"

locale init_C_layout = kernel_m + init_C_layout_assms
begin

lemma init_C_arch_state_relation:
  "carch_state_relation (ksArchState init_H_st) init_C_globals"
  unfolding carch_state_relation_def
  by (simp add: init_C_globals_def init_kernel_vspace
                array_relation_def option_to_ptr_def option_to_0_def carch_globals_def
                init_global_pd_symbol init_global_pt_symbol asid_map_pd_to_hwasids_def
                init_C_pde_stored_asid fun_eq_iff index_fcp_const)

lemma init_C_interrupt_relation:
  "cinterrupt_relation (ksInterruptState init_H_st) intStateIRQNode_array_Ptr
                       (intStateIRQTable_' init_C_globals)"
  by (simp add: cinterrupt_relation_def init_irq_node_symbol init_C_globals_def index_fcp_const)

lemma non_irq_cnodes_init_cnodes_H:
  "non_irq_cnodes init_cnodes_H = Map.empty"
  apply (rule ext)
  apply (clarsimp simp: non_irq_cnodes_def init_cnodes_H_def intStateIRQNode_slots_def
                        init_irq_node_symbol
                  split: if_split)
  apply (rename_tac irq)
  apply (rule_tac x="unat irq" in exI)
  apply (simp add: shiftl_t2n ucast_nat_def cte_C_size objBits_simps' mult.commute
                   unat_lt2p[where 'a=irq_len, simplified])
  done

lemma init_C_cte_array_relation:
  "cte_array_relation init_H_st init_C_globals"
  by (simp add: non_irq_cnodes_init_cnodes_H cvariable_array_map_relation_def)

lemma init_C_h_t_valid_globals:
  "hrs_htd (t_hrs_' init_C_globals) \<Turnstile>\<^sub>t intStateIRQNode_array_Ptr"
  "hrs_htd (t_hrs_' init_C_globals) \<Turnstile>\<^sub>t armKSGlobalPD_Ptr"
  by (simp_all add: init_irq_node_symbol init_global_pd_symbol init_C_h_t_valid_irq_array
                    init_C_h_t_valid_pd)

lemma init_C_ptr_span_globals:
  "ptr_span intStateIRQNode_array_Ptr \<subseteq> kernel_data_refs"
  "ptr_span armKSGlobalPD_Ptr \<subseteq> kernel_data_refs"
  using init_C_spans_global_refs' init_global_refs'_kernel_data_refs
  by (auto simp: init_irq_node_symbol init_global_pd_symbol)

(* The globals frame is not kernel data, so it is in domain, because everything outside
   of domain is kernel data. *)
lemma init_C_frame_span_domain:
  "ptr_span init_C_frame_ptr \<subseteq> domain"
  unfolding init_C_frame_span
  using init_domain_kernel_data
        kernel_data_refs_disj_init_user_obj_range'[OF init_C_frame_region_user]
  by blast

lemma init_C_htd_safe_domain:
  "htd_safe domain (hrs_htd (t_hrs_' init_C_globals))"
  apply simp
  apply (rule init_C_htd_safe;
         rule init_C_frame_span_domain
              init_C_spans_global_refs'[THEN order_trans, OF init_global_refs_domain])
  done

lemma init_C_cstate_relation:
  "cstate_relation init_H_st init_C_globals"
  unfolding cstate_relation_def Let_def
  apply (intro conjI;
         (rule init_C_cpspace_relation init_C_ready_queues_relation init_C_bitmap_L1_relation
               init_C_bitmap_L2_relation init_C_interrupt_relation
               init_C_scheduler_action_relation init_C_arch_state_relation
               init_C_machine_state_relation init_C_cte_array_relation
               init_C_tcb_cte_array_relation init_C_ghost_size_rel
               init_C_h_t_valid_globals init_C_ptr_span_globals init_C_htd_safe_domain
               init_domain_kernel_data init_globals_list_distinct
               init_C_dom_schedule_relation)?)
  apply (simp_all add: init_C_globals_def zero_ranges_are_zero_def)
  done

(* The local variables of the example state are unspecified. *)
definition init_C_st :: cstate where
  "init_C_st \<equiv> undefined\<lparr>globals := init_C_globals\<rparr>"

lemma init_C_st_rf_sr:
  "(init_H_st, init_C_st) \<in> rf_sr"
  by (simp add: rf_sr_def init_C_st_def init_C_cstate_relation)

theorem Init_C_non_empty:
  "((empty_context, init_C_st), IdleMode, None) \<in> Init_C s"
  unfolding Init_C_rf_sr
  by (rule ImageI[OF _ init_H_st_Init_H[where tc=empty_context]])
     (simp add: in_lift_state_relation_eq init_C_st_rf_sr)

end (* init_C_layout *)

section \<open>The layout assumptions are satisfiable\<close>

(* An example symbol table. *)

context begin interpretation Arch .

definition init_kernel_globals_slot :: nat where
  "init_kernel_globals_slot \<equiv> 2 ^ 19"

definition init_symbol_table :: "string \<Rightarrow> addr" where
  "init_symbol_table \<equiv>
     (slot_symbol_table init_kernel_globals_ptr init_kernel_globals_slot
                        kernel_all_global_addresses.global_data_list)
       (''intStateIRQNode'' := init_irq_node_ptr,
        ''armKSGlobalPD'' := init_global_pd,
        ''armKSGlobalPT'' := init_global_pt)"

lemmas init_globals_list_defs =
  kernel_all_global_addresses.global_data_list_def kernel_all_global_addresses.global_data_defs

lemma init_globals_names_distinct:
  "distinct (map global_data_name kernel_all_global_addresses.global_data_list)"
  by (simp only: init_globals_list_defs list.map global_data_name_simps) eval

lemma init_globals_sizes:
  "\<forall>gd \<in> set kernel_all_global_addresses.global_data_list.
     global_data_size gd \<le> init_kernel_globals_slot"
  by (simp only: init_globals_list_defs list.set ball_simps global_data_size_simps)
     (simp add: init_kernel_globals_slot_def)

(* The addressed global objects of the example state are part of the heap.
   They do not need to be allocated separately. *)
lemma init_globals_objs_addressed:
  "\<forall>gd \<in> set kernel_all_global_addresses.global_data_list.
     global_data_size gd \<noteq> 0 \<longrightarrow>
     global_data_name gd \<notin> {''intStateIRQNode'', ''armKSGlobalPD'', ''armKSGlobalPT''}"
  by (simp only: init_globals_list_defs list.set ball_simps global_data_size_simps
                 global_data_name_simps)
     simp

lemma init_kernel_globals_ptr_aligned:
  "is_aligned init_kernel_globals_ptr init_kernel_globals_bits"
  by (simp add: init_kernel_globals_ptr_def init_kernel_globals_bits_def init_objs_base_def
                is_aligned_def)

lemma init_kernel_globals_slots_kernel_data_refs:
  "{init_kernel_globals_ptr ..+
      length kernel_all_global_addresses.global_data_list * init_kernel_globals_slot}
   \<subseteq> kernel_data_refs"
proof -
  have "length kernel_all_global_addresses.global_data_list * init_kernel_globals_slot
        \<le> 2 ^ init_kernel_globals_bits"
    by (simp add: init_globals_list_defs init_kernel_globals_slot_def init_kernel_globals_bits_def)
  then have "{init_kernel_globals_ptr ..+
               length kernel_all_global_addresses.global_data_list * init_kernel_globals_slot}
             \<subseteq> {init_kernel_globals_ptr ..+ 2 ^ init_kernel_globals_bits}"
    by (rule intvl_start_le)
  then show ?thesis
    using init_kernel_globals_kernel_data_refs
    unfolding upto_intvl_eq[OF init_kernel_globals_ptr_aligned] add_mask_fold
    by blast
qed

lemma init_symbol_table_globals_list_distinct:
  "globals_list_distinct (- kernel_data_refs) init_symbol_table
                         kernel_all_global_addresses.global_data_list"
  apply (rule globals_list_distinct_slots[where base=init_kernel_globals_ptr
                                            and slot=init_kernel_globals_slot])
      apply (rule init_globals_names_distinct)
     apply (rule init_globals_sizes)
    using init_globals_objs_addressed
    apply (fastforce simp: init_symbol_table_def)
   using init_kernel_globals_slots_kernel_data_refs
   apply blast
  apply (simp add: init_globals_list_defs init_kernel_globals_slot_def addr_card)
  done

(* The assumptions of init_C_layout_assms hold for the example symbol table, with no restriction
   on where typed memory can be. *)
theorem init_C_layout_assms_example:
  "init_C_layout_assms init_symbol_table UNIV (arm_kernel_vspace init_arch_state)"
  by unfold_locales
     (simp_all add: init_symbol_table_globals_list_distinct, simp_all add: init_symbol_table_def)

end (* Arch *)

end
