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
  "map_to_user_data init_pspace_H = Map.empty"
  "map_to_user_data_device init_pspace_H = Map.empty"
  by (auto simp: fun_eq_iff map_comp_def projectKO_opts_defs
           dest!: init_pspace_H_obj_cases
           split: option.splits)

lemma map_to_tcbs_init_pspace_H:
  "map_to_tcbs init_pspace_H = [idle_thread_ptr \<mapsto> init_idle_tcb_H]"
  by (auto simp: fun_eq_iff map_comp_def projectKO_opts_defs init_pspace_H_idle_thread
           dest!: init_pspace_H_tcb
           split: option.splits kernel_object.splits)

lemma map_to_ptes_init_pspace_H:
  "map_to_ptes init_pspace_H =
   (\<lambda>p. if p \<in> range init_global_pt_slot
        then Some (init_global_pte_H (inv init_global_pt_slot p))
        else if p \<in> range init_global_level1_pt_slot then Some InvalidPTE
        else None)"
  apply (rule ext)
  apply (rename_tac p)
  apply (case_tac "p \<in> range init_global_pt_slot")
   apply (clarsimp simp: map_comp_def projectKO_opts_defs inj_init_global_pt_slot
                         init_arch_objs_H_slot[THEN init_pspace_H_arch])
  apply (case_tac "p \<in> range init_global_level1_pt_slot")
   apply (clarsimp simp: map_comp_def projectKO_opts_defs
                         init_arch_objs_H_level1_slot[THEN init_pspace_H_arch])
  apply (prop_tac "p \<notin> dom init_arch_objs_H", simp add: dom_init_arch_objs_H)
  apply (clarsimp simp: map_comp_def projectKO_opts_defs
                  split: option.splits kernel_object.splits arch_kernel_object.splits)
  apply (fastforce simp: init_pspace_H_arch_iff)
  done

lemma dom_map_to_ptes_init_pspace_H:
  "dom (map_to_ptes init_pspace_H) =
   range init_global_pt_slot \<union> range init_global_level1_pt_slot"
  by (auto simp: map_to_ptes_init_pspace_H split: if_split_asm)

lemma init_carray_pt:
  "(is_aligned p ptBits \<and>
    (\<forall>p'. p' && ~~ mask ptBits = p \<and> is_aligned p' pteBits \<longrightarrow>
          p' \<in> dom (map_to_ptes init_pspace_H))) =
   (p = riscv_global_pt_ptr \<or> p = riscv_global_level1_pt_ptr)"
  unfolding dom_map_to_ptes_init_pspace_H init_global_pt_slot_def init_global_level1_pt_slot_def
  apply (rule iffI)
   apply clarsimp
   apply (drule_tac x=p in spec)
   apply clarsimp
   apply (erule impE)
    apply (erule is_aligned_weaken, simp add: bit_simps)
   apply (fastforce dest: init_pt_slot_aligned_base[simplified, rotated])
  apply (erule disjE; simp; intro allI impI; elim conjE)
   apply (rule disjI1, erule (1) init_pt_slot_cover[simplified])
  apply (rule disjI2, erule (1) init_pt_slot_cover[simplified])
  done


section \<open>Memory regions and pointer guards of the initial objects\<close>

definition init_C_tcb_region :: "machine_word set" where
  "init_C_tcb_region \<equiv> {idle_thread_ptr ..+ 2 ^ tcbBlockSizeBits}"

definition init_C_pt_region :: "machine_word set" where
  "init_C_pt_region \<equiv> {riscv_global_pt_ptr ..+ 2 ^ ptBits}"

definition init_C_level1_pt_region :: "machine_word set" where
  "init_C_level1_pt_region \<equiv> {riscv_global_level1_pt_ptr ..+ 2 ^ ptBits}"

definition init_C_irq_region :: "machine_word set" where
  "init_C_irq_region \<equiv> {init_irq_node_ptr ..+ 2 ^ (LENGTH(irq_len) + cteSizeBits)}"

lemmas init_C_region_defs =
  init_C_tcb_region_def init_C_pt_region_def init_C_level1_pt_region_def init_C_irq_region_def

(* The regions, in the order of their addresses. *)
lemma init_C_regions_disjoint:
  "init_C_tcb_region \<inter> init_C_pt_region = {}"
  "init_C_tcb_region \<inter> init_C_level1_pt_region = {}"
  "init_C_tcb_region \<inter> init_C_irq_region = {}"
  "init_C_pt_region \<inter> init_C_level1_pt_region = {}"
  "init_C_pt_region \<inter> init_C_irq_region = {}"
  "init_C_level1_pt_region \<inter> init_C_irq_region = {}"
  unfolding init_C_region_defs
  by (rule intvl_disjoint_unat_le; simp add: ptr_defs pptr_base_num bit_simps objBits_simps')+

lemma init_C_regions_global_refs':
  "init_C_tcb_region \<union> init_C_pt_region \<union> init_C_level1_pt_region \<union> init_C_irq_region =
   init_global_refs'"
  using init_irq_node_ptr_aligned
  by (simp add: init_C_region_defs init_global_refs'_def upto_intvl_eq add_mask_fold
                idle_thread_ptr_aligned word_size)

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
  apply (rule intvl_disjoint_unat_le; simp add: idle_thread_ptr_def pptr_base_num
                                                ctcb_offset_defs tcb_cnode_entries_val)
  done

lemma init_C_pt_spans:
  "{riscv_global_pt_ptr ..+ CARD(pt_array_len) * size_of TYPE(pte_C)} = init_C_pt_region"
  "{riscv_global_level1_pt_ptr ..+ CARD(pt_array_len) * size_of TYPE(pte_C)} =
   init_C_level1_pt_region"
  unfolding init_C_pt_region_def init_C_level1_pt_region_def
  by (simp_all add: bit_simps)

lemma init_C_tcb_guard:
  "c_guard (tcb_ptr_to_ctcb_ptr idle_thread_ptr)"
  apply (rule is_aligned_c_guard[where n=ctcb_size_bits and m=word_size_bits])
      apply (simp add: tcb_ptr_to_ctcb_ptr_def)
      apply (rule aligned_add_aligned[OF idle_thread_ptr_aligned];
             simp add: ctcb_offset_defs objBits_simps' is_aligned_def)
     apply (simp add: tcb_ptr_to_ctcb_ptr_def idle_thread_ptr_def pptr_base_num ctcb_offset_defs)
    apply (simp add: align_of_def word_size_bits_def)
   apply (simp add: ctcb_size_bits_def)
  apply (simp add: word_size_bits_def ctcb_size_bits_def)
  done

lemma init_C_tcb_ctes_guard:
  "\<forall>k < tcb_cnode_entries. c_guard (CTypesDefs.ptr_add (cte_Ptr idle_thread_ptr) (of_nat k))"
  apply (intro allI impI)
  apply (rule array_elem_c_guard[where sz=tcbBlockSizeBits and n=cteSizeBits and m=word_size_bits,
                                 OF idle_thread_ptr_aligned _ idle_thread_ptr_neq_0];
         simp add: objBits_simps' align_of_def word_size_bits_def tcb_cnode_entries_val)
  done

(* Guards of a page table, as an array of PTEs and as an object of array type. *)
lemma init_C_ptes_guard:
  "\<lbrakk> is_aligned base pt_bits; base \<noteq> 0 \<rbrakk> \<Longrightarrow>
   \<forall>k < CARD(pt_array_len). c_guard (CTypesDefs.ptr_add (pte_Ptr base) (of_nat k))"
  apply (intro allI impI)
  apply (rule array_elem_c_guard[where sz=pt_bits and n=pte_bits and m=word_size_bits];
         simp add: bit_simps align_of_def)
  done

lemma init_C_pt_guard:
  "\<lbrakk> is_aligned base pt_bits; base \<noteq> 0 \<rbrakk> \<Longrightarrow> c_guard (pt_Ptr base)"
  by (rule is_aligned_c_guard[where n=pt_bits and m=word_size_bits];
      simp add: align_of_def align_td_array bit_simps)

lemmas init_C_global_ptes_guard =
  init_C_ptes_guard[OF is_aligned_riscv_global_pt_ptr riscv_global_pt_ptr_neq_0]

lemmas init_C_global_level1_ptes_guard =
  init_C_ptes_guard[OF is_aligned_riscv_global_level1_pt_ptr riscv_global_level1_pt_ptr_neq_0]

lemmas init_C_global_pt_guards =
  init_C_pt_guard[OF is_aligned_riscv_global_pt_ptr riscv_global_pt_ptr_neq_0]
  init_C_pt_guard[OF is_aligned_riscv_global_level1_pt_ptr riscv_global_level1_pt_ptr_neq_0]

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
  apply (rule array_elem_c_guard[where n=cteSizeBits and m=word_size_bits,
                                 OF init_irq_node_ptr_aligned _ init_irq_node_ptr_neq_0];
         simp add: objBits_simps' align_of_def word_size_bits_def word_size)
  done

lemma init_C_irq_array_guard:
  "c_guard (Ptr init_irq_node_ptr :: (cte_C[intState_array_size]) ptr)"
  apply (rule is_aligned_c_guard[where n="LENGTH(irq_len) + cteSizeBits" and m=word_size_bits])
      apply (cut_tac init_irq_node_ptr_aligned)
      apply (simp add: word_size)
     apply (simp add: init_irq_node_ptr_neq_0)
    apply (simp add: align_of_def align_td_array word_size_bits_def)
   apply (simp add: objBits_simps')
  apply (simp add: objBits_simps' word_size_bits_def)
  done

end (* state_rel *)

section \<open>The heap of the example state\<close>

context kernel_m begin

abbreviation (input) idle_ctcb_ptr :: "tcb_C ptr" where
  "idle_ctcb_ptr \<equiv> tcb_ptr_to_ctcb_ptr idle_thread_ptr"

abbreviation (input) init_C_tcb_ctes_span :: "machine_word set" where
  "init_C_tcb_ctes_span \<equiv> {idle_thread_ptr ..+ tcb_cnode_entries * size_of TYPE(cte_C)}"

abbreviation (input) init_C_pt_span :: "machine_word set" where
  "init_C_pt_span \<equiv> {riscv_global_pt_ptr ..+ CARD(pt_array_len) * size_of TYPE(pte_C)}"

abbreviation (input) init_C_level1_pt_span :: "machine_word set" where
  "init_C_level1_pt_span \<equiv>
    {riscv_global_level1_pt_ptr ..+ CARD(pt_array_len) * size_of TYPE(pte_C)}"

abbreviation (input) init_C_irq_span :: "machine_word set" where
  "init_C_irq_span \<equiv> {init_irq_node_ptr ..+ CARD(intState_array_size) * size_of TYPE(cte_C)}"

lemma init_C_pt_tcb_disjoint:
  "init_C_pt_span \<inter> ptr_span idle_ctcb_ptr = {}"
  using init_C_regions_disjoint init_C_tcb_span init_C_tcb_ctes_span init_C_tcb_ctes_tcb_disjoint
  unfolding init_C_pt_spans init_C_irq_span
  by blast

lemma init_C_pt_tcb_ctes_disjoint:
  "init_C_pt_span \<inter> init_C_tcb_ctes_span = {}"
  using init_C_regions_disjoint init_C_tcb_span init_C_tcb_ctes_span init_C_tcb_ctes_tcb_disjoint
  unfolding init_C_pt_spans init_C_irq_span
  by blast

lemma init_C_level1_pt_tcb_disjoint:
  "init_C_level1_pt_span \<inter> ptr_span idle_ctcb_ptr = {}"
  using init_C_regions_disjoint init_C_tcb_span init_C_tcb_ctes_span init_C_tcb_ctes_tcb_disjoint
  unfolding init_C_pt_spans init_C_irq_span
  by blast

lemma init_C_level1_pt_tcb_ctes_disjoint:
  "init_C_level1_pt_span \<inter> init_C_tcb_ctes_span = {}"
  using init_C_regions_disjoint init_C_tcb_span init_C_tcb_ctes_span init_C_tcb_ctes_tcb_disjoint
  unfolding init_C_pt_spans init_C_irq_span
  by blast

lemma init_C_level1_pt_pt_disjoint:
  "init_C_level1_pt_span \<inter> init_C_pt_span = {}"
  using init_C_regions_disjoint init_C_tcb_span init_C_tcb_ctes_span init_C_tcb_ctes_tcb_disjoint
  unfolding init_C_pt_spans init_C_irq_span
  by blast

lemma init_C_irq_tcb_disjoint:
  "init_C_irq_span \<inter> ptr_span idle_ctcb_ptr = {}"
  using init_C_regions_disjoint init_C_tcb_span init_C_tcb_ctes_span init_C_tcb_ctes_tcb_disjoint
  unfolding init_C_pt_spans init_C_irq_span
  by blast

lemma init_C_irq_tcb_ctes_disjoint:
  "init_C_irq_span \<inter> init_C_tcb_ctes_span = {}"
  using init_C_regions_disjoint init_C_tcb_span init_C_tcb_ctes_span init_C_tcb_ctes_tcb_disjoint
  unfolding init_C_pt_spans init_C_irq_span
  by blast

lemma init_C_irq_pt_disjoint:
  "init_C_irq_span \<inter> init_C_pt_span = {}"
  using init_C_regions_disjoint init_C_tcb_span init_C_tcb_ctes_span init_C_tcb_ctes_tcb_disjoint
  unfolding init_C_pt_spans init_C_irq_span
  by blast

lemma init_C_irq_level1_pt_disjoint:
  "init_C_irq_span \<inter> init_C_level1_pt_span = {}"
  using init_C_regions_disjoint init_C_tcb_span init_C_tcb_ctes_span init_C_tcb_ctes_tcb_disjoint
  unfolding init_C_pt_spans init_C_irq_span
  by blast

(* We start with a heap that is zero everywhere and has types for all initial objects:
   idle thread TCB plus CTEs, the two global page tables, and the IRQ node. Some of these
   objects will then incrementally receive content, but no longer change their type. *)
definition init_C_hrs_tcb :: heap_raw_state where
  "init_C_hrs_tcb \<equiv> hrs_htd_update (ptr_retyps_gen 1 idle_ctcb_ptr False) (\<lambda>_. 0, empty_htd)"

definition init_C_hrs_tcb_ctes :: heap_raw_state where
  "init_C_hrs_tcb_ctes \<equiv>
     hrs_htd_update (ptr_retyps_gen tcb_cnode_entries (cte_Ptr idle_thread_ptr) True)
                    init_C_hrs_tcb"

definition init_C_hrs_pt :: heap_raw_state where
  "init_C_hrs_pt \<equiv>
     hrs_htd_update (ptr_retyps_gen 1 (pt_Ptr riscv_global_pt_ptr) False) init_C_hrs_tcb_ctes"

definition init_C_hrs_level1_pt :: heap_raw_state where
  "init_C_hrs_level1_pt \<equiv>
     hrs_htd_update (ptr_retyps_gen 1 (pt_Ptr riscv_global_level1_pt_ptr) False) init_C_hrs_pt"

definition init_C_hrs_irq :: heap_raw_state where
  "init_C_hrs_irq \<equiv>
     hrs_htd_update (ptr_retyps_gen CARD(intState_array_size) (cte_Ptr init_irq_node_ptr) True)
                    init_C_hrs_level1_pt"

lemmas init_C_hrs_defs =
  init_C_hrs_irq_def init_C_hrs_level1_pt_def init_C_hrs_pt_def init_C_hrs_tcb_ctes_def
  init_C_hrs_tcb_def

(* Typing a page table also types its entries as an array of PTEs. *)
lemma init_C_hrs_pt_ptes_pt:
  "init_C_hrs_pt =
   hrs_htd_update (ptr_retyps_gen CARD(pt_array_len) (pte_Ptr riscv_global_pt_ptr) True)
                  init_C_hrs_tcb_ctes"
  by (simp only: init_C_hrs_pt_def init_C_hrs_level1_pt_def ptr_retyp_to_array, simp)

lemma init_C_hrs_pt_ptes_level1_pt:
  "init_C_hrs_level1_pt =
   hrs_htd_update (ptr_retyps_gen CARD(pt_array_len) (pte_Ptr riscv_global_level1_pt_ptr) True)
                  init_C_hrs_pt"
  by (simp only: init_C_hrs_pt_def init_C_hrs_level1_pt_def ptr_retyp_to_array, simp)

lemma init_C_hrs_mem:
  "hrs_mem init_C_hrs_tcb = (\<lambda>_. 0)"
  "hrs_mem init_C_hrs_tcb_ctes = (\<lambda>_. 0)"
  "hrs_mem init_C_hrs_pt = (\<lambda>_. 0)"
  "hrs_mem init_C_hrs_level1_pt = (\<lambda>_. 0)"
  "hrs_mem init_C_hrs_irq = (\<lambda>_. 0)"
  by (simp_all add: init_C_hrs_defs hrs_mem_def hrs_htd_update_def)

(* Untyped regions of the intermediate heaps. *)
lemma init_C_region_is_bytes_tcb:
  "{p ..+ n} \<inter> ptr_span idle_ctcb_ptr = {} \<Longrightarrow> region_is_bytes' p n (hrs_htd init_C_hrs_tcb)"
  unfolding init_C_hrs_tcb_def hrs_htd_update
  by (rule region_is_bytes'_ptr_retyps_gen_disjoint; simp add: hrs_htd_def)

lemma init_C_region_is_bytes_tcb_ctes:
  "\<lbrakk> {p ..+ n} \<inter> ptr_span idle_ctcb_ptr = {}; {p ..+ n} \<inter> init_C_tcb_ctes_span = {} \<rbrakk> \<Longrightarrow>
   region_is_bytes' p n (hrs_htd init_C_hrs_tcb_ctes)"
  unfolding init_C_hrs_tcb_ctes_def hrs_htd_update
  by (rule region_is_bytes'_ptr_retyps_gen_disjoint; simp add: init_C_region_is_bytes_tcb)

lemma init_C_region_is_bytes_pt:
  "\<lbrakk> {p ..+ n} \<inter> ptr_span idle_ctcb_ptr = {}; {p ..+ n} \<inter> init_C_tcb_ctes_span = {};
     {p ..+ n} \<inter> init_C_pt_span = {} \<rbrakk> \<Longrightarrow>
   region_is_bytes' p n (hrs_htd init_C_hrs_pt)"
  unfolding init_C_hrs_pt_ptes_pt hrs_htd_update
  by (rule region_is_bytes'_ptr_retyps_gen_disjoint; simp add: init_C_region_is_bytes_tcb_ctes)

lemma init_C_region_is_bytes_level1_pt:
  "\<lbrakk> {p ..+ n} \<inter> ptr_span idle_ctcb_ptr = {}; {p ..+ n} \<inter> init_C_tcb_ctes_span = {};
     {p ..+ n} \<inter> init_C_pt_span = {}; {p ..+ n} \<inter> init_C_level1_pt_span = {} \<rbrakk> \<Longrightarrow>
   region_is_bytes' p n (hrs_htd init_C_hrs_level1_pt)"
  unfolding init_C_hrs_pt_ptes_level1_pt hrs_htd_update
  by (rule region_is_bytes'_ptr_retyps_gen_disjoint; simp add: init_C_region_is_bytes_pt)

lemmas init_C_tcb_ctes_bytes =
  init_C_region_is_bytes_tcb[OF init_C_tcb_ctes_tcb_disjoint]

lemmas init_C_pt_bytes =
  init_C_region_is_bytes_tcb_ctes[OF init_C_pt_tcb_disjoint init_C_pt_tcb_ctes_disjoint]

lemmas init_C_level1_pt_bytes =
  init_C_region_is_bytes_pt[OF init_C_level1_pt_tcb_disjoint init_C_level1_pt_tcb_ctes_disjoint
                               init_C_level1_pt_pt_disjoint]

lemmas init_C_irq_bytes =
  init_C_region_is_bytes_level1_pt[OF init_C_irq_tcb_disjoint init_C_irq_tcb_ctes_disjoint
                                      init_C_irq_pt_disjoint init_C_irq_level1_pt_disjoint]

lemma init_C_tcb_ctes_size:
  "tcb_cnode_entries * size_of TYPE(cte_C) < 2 ^ word_bits"
  by (simp add: cte_C_size word_bits_def tcb_cnode_entries_val)

lemma init_C_pt_size:
  "CARD(pt_array_len) * size_of TYPE(pte_C) < 2 ^ word_bits"
  by (simp add: cte_C_size word_bits_def)

lemma init_C_irq_size:
  "CARD(intState_array_size) * size_of TYPE(cte_C) < 2 ^ word_bits"
  by (simp add: cte_C_size word_bits_def)

lemma init_C_cte_not_byte:
  "typ_uinfo_t TYPE(cte_C) \<noteq> typ_uinfo_t TYPE(word8)"
  by simp

lemma init_C_pte_not_byte:
  "typ_uinfo_t TYPE(pte_C) \<noteq> typ_uinfo_t TYPE(word8)"
  by simp

lemma init_C_not_byte:
  "typ_uinfo_t TYPE(tcb_C) \<noteq> typ_uinfo_t TYPE(word8)"
  "typ_uinfo_t TYPE(pte_C[pt_array_len]) \<noteq> typ_uinfo_t TYPE(word8)"
  by simp_all

lemma init_C_tcb_cte_disj:
  "typ_uinfo_t TYPE(tcb_C) \<bottom>\<^sub>t typ_uinfo_t TYPE(cte_C)"
  by (rule tag_disj_via_td_name; simp)

lemma init_C_tcb_pte_disj:
  "typ_uinfo_t TYPE(tcb_C) \<bottom>\<^sub>t typ_uinfo_t TYPE(pte_C)"
  by (rule tag_disj_via_td_name; simp)

lemma init_C_pte_cte_disj:
  "typ_uinfo_t TYPE(pte_C) \<bottom>\<^sub>t typ_uinfo_t TYPE(cte_C)"
  by (rule tag_disj_via_td_name; simp)

lemma init_C_tag_disj:
  "typ_uinfo_t TYPE(cte_C) \<bottom>\<^sub>t typ_uinfo_t TYPE(pte_C)"
  "typ_uinfo_t TYPE(cte_C) \<bottom>\<^sub>t typ_uinfo_t TYPE(tcb_C)"
  "typ_uinfo_t TYPE(pte_C) \<bottom>\<^sub>t typ_uinfo_t TYPE(tcb_C)"
  "typ_uinfo_t TYPE(pte_C[pt_array_len]) \<bottom>\<^sub>t typ_uinfo_t TYPE(tcb_C)"
  "typ_uinfo_t TYPE(pte_C[pt_array_len]) \<bottom>\<^sub>t typ_uinfo_t TYPE(cte_C)"
  by (rule tag_disj_via_td_name; simp)+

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

lemma init_C_clift_pt_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pte_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_pt = (clift init_C_hrs_tcb_ctes :: 'a::mem_type typ_heap)"
  unfolding init_C_hrs_pt_ptes_pt
  by (rule clift_ptr_retyps_gen_other_Ptr[OF init_C_pt_bytes init_C_pt_size])

lemma init_C_clift_level1_pt_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pte_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_level1_pt = (clift init_C_hrs_pt :: 'a::mem_type typ_heap)"
  unfolding init_C_hrs_pt_ptes_level1_pt
  by (rule clift_ptr_retyps_gen_other_Ptr[OF init_C_level1_pt_bytes init_C_pt_size])

lemma init_C_clift_irq_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(cte_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_irq = (clift init_C_hrs_level1_pt :: 'a::mem_type typ_heap)"
  unfolding init_C_hrs_irq_def
  by (rule clift_ptr_retyps_gen_other_Ptr[OF init_C_irq_bytes init_C_irq_size])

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

lemma init_C_clift_pt_pte:
  "clift init_C_hrs_pt =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (pte_Ptr riscv_global_pt_ptr) \<circ> of_nat) `
                  {k. k < CARD(pt_array_len)}
        then Some (from_bytes (replicate (size_of TYPE(pte_C)) 0))
        else clift init_C_hrs_tcb_ctes p)"
  unfolding init_C_hrs_pt_ptes_pt
  by (rule clift_ptr_retyps_gen_prev_memset_same[OF init_C_global_ptes_guard init_C_pt_bytes
                                                    init_C_pte_not_byte refl init_C_pt_size])
     (simp add: init_C_hrs_mem heap_list_rpbs)

lemma init_C_clift_level1_pt_pte:
  "clift init_C_hrs_level1_pt =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (pte_Ptr riscv_global_level1_pt_ptr) \<circ> of_nat) `
                  {k. k < CARD(pt_array_len)}
        then Some (from_bytes (replicate (size_of TYPE(pte_C)) 0))
        else clift init_C_hrs_pt p)"
  unfolding init_C_hrs_pt_ptes_level1_pt
  apply (rule clift_ptr_retyps_gen_prev_memset_same[OF init_C_global_level1_ptes_guard
                                                       init_C_level1_pt_bytes
                                                       init_C_pte_not_byte refl init_C_pt_size])
  apply (simp add: init_C_hrs_mem heap_list_rpbs)
  done

lemma init_C_clift_irq_cte:
  "clift init_C_hrs_irq =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (cte_Ptr init_irq_node_ptr) \<circ> of_nat) `
                  {k. k < CARD(intState_array_size)}
        then Some (from_bytes (replicate (size_of TYPE(cte_C)) 0))
        else clift init_C_hrs_level1_pt p)"
  unfolding init_C_hrs_irq_def
  by (rule clift_ptr_retyps_gen_prev_memset_same[OF init_C_irq_guard init_C_irq_bytes
                                                    init_C_cte_not_byte refl init_C_irq_size])
     (simp add: init_C_hrs_mem heap_list_rpbs)

(* The page tables as objects of array type. *)
lemma init_C_clift_pt_pt:
  "clift init_C_hrs_pt =
   [pt_Ptr riscv_global_pt_ptr \<mapsto> from_bytes (replicate (size_of TYPE(pte_C[pt_array_len])) 0)]"
  unfolding init_C_hrs_pt_def
  apply (subst clift_ptr_retyp_zero)
      apply (rule init_C_global_pt_guards)
     apply (cut_tac init_C_pt_bytes, simp)
    apply simp
   apply (simp add: init_C_hrs_mem heap_list_rpbs del: replicate_numeral)
  apply (simp add: init_C_clift_tcb_ctes_other init_C_clift_tcb_other init_C_tag_disj
              del: replicate_numeral)
  done

lemma init_C_clift_level1_pt_pt:
  "clift init_C_hrs_level1_pt =
   [pt_Ptr riscv_global_pt_ptr \<mapsto> from_bytes (replicate (size_of TYPE(pte_C[pt_array_len])) 0),
    pt_Ptr riscv_global_level1_pt_ptr \<mapsto>
      from_bytes (replicate (size_of TYPE(pte_C[pt_array_len])) 0)]"
  unfolding init_C_hrs_level1_pt_def
  apply (subst clift_ptr_retyp_zero)
      apply (rule init_C_global_pt_guards)
     apply (cut_tac init_C_level1_pt_bytes, simp)
    apply simp
   apply (simp add: init_C_hrs_mem heap_list_rpbs del: replicate_numeral)
  apply (simp add: init_C_clift_pt_pt del: replicate_numeral)
  done

lemmas init_C_clift_others =
  init_C_clift_irq_other init_C_clift_level1_pt_other init_C_clift_pt_other
  init_C_clift_tcb_ctes_other init_C_clift_tcb_other

lemma init_C_clift_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(tcb_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(cte_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pte_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_irq = (Map.empty :: 'a::mem_type typ_heap)"
  by (simp add: init_C_clift_others)

lemma init_C_clift_cte:
  "clift init_C_hrs_irq =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (cte_Ptr init_irq_node_ptr) \<circ> of_nat) `
                  {k. k < CARD(intState_array_size)} \<union>
                (CTypesDefs.ptr_add (cte_Ptr idle_thread_ptr) \<circ> of_nat) ` {k. k < tcb_cnode_entries}
        then Some (from_bytes (replicate (size_of TYPE(cte_C)) 0))
        else None)"
  by (auto simp: init_C_clift_irq_cte init_C_clift_tcb_ctes_cte init_C_clift_others
                 init_C_tag_disj init_C_not_byte fun_eq_iff
           cong: if_cong split: if_split)

lemma init_C_clift_tcb:
  "clift init_C_hrs_irq = [idle_ctcb_ptr \<mapsto> from_bytes (replicate (size_of TYPE(tcb_C)) 0)]"
  by (simp add: init_C_clift_tcb_tcb init_C_clift_others init_C_tag_disj init_C_not_byte)

lemma init_C_pte_Ptrs:
  "(CTypesDefs.ptr_add (pte_Ptr riscv_global_pt_ptr) \<circ> of_nat) ` {k. k < CARD(pt_array_len)} =
   pte_Ptr ` range init_global_pt_slot"
  "(CTypesDefs.ptr_add (pte_Ptr riscv_global_level1_pt_ptr) \<circ> of_nat) `
   {k. k < CARD(pt_array_len)} =
   pte_Ptr ` range init_global_level1_pt_slot"
  by (simp_all add: init_global_pt_slots image_image ptr_add_def bit_simps)

lemma init_C_clift_pte:
  "clift init_C_hrs_irq =
   (\<lambda>p. if p \<in> pte_Ptr ` (range init_global_pt_slot \<union> range init_global_level1_pt_slot)
        then Some (from_bytes (replicate (size_of TYPE(pte_C)) 0))
        else None)"
  by (auto simp: init_C_clift_pt_pte[unfolded init_C_pte_Ptrs]
                 init_C_clift_level1_pt_pte[unfolded init_C_pte_Ptrs] init_C_clift_others
                 init_C_tag_disj init_C_not_byte fun_eq_iff
           cong: if_cong split: if_split)

lemma init_C_clift_pt:
  "clift init_C_hrs_irq =
   [pt_Ptr riscv_global_pt_ptr \<mapsto> from_bytes (replicate (size_of TYPE(pte_C[pt_array_len])) 0),
    pt_Ptr riscv_global_level1_pt_ptr \<mapsto>
      from_bytes (replicate (size_of TYPE(pte_C[pt_array_len])) 0)]"
  by (simp add: init_C_clift_irq_other init_C_tag_disj init_C_not_byte init_C_clift_level1_pt_pt
           del: replicate_numeral)

(* Validity of the array pointers. *)
lemma init_C_h_t_array_valid_pt_step:
  "h_t_array_valid (hrs_htd init_C_hrs_tcb_ctes) p n \<Longrightarrow>
   h_t_array_valid (hrs_htd init_C_hrs_pt) p n"
  unfolding init_C_hrs_pt_ptes_pt hrs_htd_update
  by (erule h_t_array_valid_ptr_retyps_gen[OF refl, rotated])
     (simp only: ptr_val.simps init_C_pt_bytes)

lemma init_C_h_t_array_valid_level1_pt_step:
  "h_t_array_valid (hrs_htd init_C_hrs_pt) p n \<Longrightarrow>
   h_t_array_valid (hrs_htd init_C_hrs_level1_pt) p n"
  unfolding init_C_hrs_pt_ptes_level1_pt hrs_htd_update
  by (erule h_t_array_valid_ptr_retyps_gen[OF refl, rotated])
     (simp only: ptr_val.simps init_C_level1_pt_bytes)

lemma init_C_h_t_array_valid_irq_step:
  "h_t_array_valid (hrs_htd init_C_hrs_level1_pt) p n \<Longrightarrow>
   h_t_array_valid (hrs_htd init_C_hrs_irq) p n"
  unfolding init_C_hrs_irq_def hrs_htd_update
  by (erule h_t_array_valid_ptr_retyps_gen[OF refl, rotated])
     (simp only: ptr_val.simps init_C_irq_bytes)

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

lemma init_C_h_t_valid_pt:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard (pt_Ptr p) =
   (p = riscv_global_pt_ptr \<or> p = riscv_global_level1_pt_ptr)"
  by (auto simp: h_t_valid_clift_Some_iff init_C_clift_pt riscv_global_pt_ptr_def
                 riscv_global_level1_pt_ptr_def
           simp del: replicate_numeral split: if_split_asm)

lemma init_C_h_t_valid_tcb:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard idle_ctcb_ptr"
  by (simp add: h_t_valid_clift_Some_iff init_C_clift_tcb)

lemma init_C_h_t_valid_pte:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard (pte_Ptr (init_global_pt_slot idx))"
  by (simp add: h_t_valid_clift_Some_iff init_C_clift_pte)

lemma init_C_h_t_array_valid_tcb_ctes:
  "h_t_array_valid (hrs_htd init_C_hrs_irq) (cte_Ptr idle_thread_ptr) tcb_cnode_entries"
  apply (rule init_C_h_t_array_valid_irq_step)
  apply (rule init_C_h_t_array_valid_level1_pt_step)
  apply (rule init_C_h_t_array_valid_pt_step)
  apply (unfold init_C_hrs_tcb_ctes_def hrs_htd_update)
  apply (rule h_t_array_valid_ptr_retyps_gen_array[OF _ init_C_tcb_ctes_size])
  apply (simp add: tcb_cnode_entries_val)
  done

lemma init_C_htd_safe:
  "\<lbrakk> ptr_span idle_ctcb_ptr \<subseteq> D; init_C_tcb_ctes_span \<subseteq> D; init_C_pt_span \<subseteq> D;
     init_C_level1_pt_span \<subseteq> D; init_C_irq_span \<subseteq> D \<rbrakk> \<Longrightarrow>
   htd_safe D (hrs_htd init_C_hrs_irq)"
  unfolding init_C_hrs_irq_def init_C_hrs_pt_ptes_pt init_C_hrs_pt_ptes_level1_pt
            init_C_hrs_tcb_ctes_def init_C_hrs_tcb_def
            hrs_htd_update
  by (intro ptr_retyps_htd_safe; simp add: hrs_htd_def)

(* Offset and width of the ppn field of pte in C. *)
definition pte_C_ppn_shift :: nat where
  "pte_C_ppn_shift \<equiv> 10"

definition pte_C_ppn_len :: nat where
  "pte_C_ppn_len \<equiv> 44"

(* The non-address bits of a kernel page entry in C, by field of pte. *)
definition kernel_page_attrs :: machine_word where
  "kernel_page_attrs \<equiv>
     1 \<comment> \<open>valid\<close>
     || (1 << 3) \<comment> \<open>execute\<close>
     || (1 << 6) \<comment> \<open>accessed\<close>
     || (1 << 7) \<comment> \<open>dirty\<close>"

(* The C representation of entry idx of the global top-level page table. Valid entries are
   kernel-only executable pages with the accessed and dirty bits set. *)
definition init_pte_C :: "pt_index \<Rightarrow> pte_C" where
  "init_pte_C idx \<equiv>
     pte_C (ARRAY _. case init_global_pte_H idx of
                       PagePTE ppn global user execute rights \<Rightarrow>
                         (ucast ppn << pte_C_ppn_shift) || kernel_page_attrs
                     | _ \<Rightarrow> 0)"

lemma init_elf_ppn_bound:
  "(kernelELFPAddrBase && ~~ mask toplevel_bits) >> pageBits < (2 ^ pte_C_ppn_len :: machine_word)"
  using kernelELFPAddrBase_paddr_bound
  by - (rule shiftr_less_t2n, rule le_less_trans[OF word_and_le2],
        simp add: bit_simps pte_C_ppn_len_def)

lemma cpte_relation_kernel_page:
  "ppn < 2 ^ pte_C_ppn_len \<Longrightarrow>
   cpte_relation (PagePTE ppn False False True VMKernelOnly)
                 (pte_C (ARRAY _. (ppn << pte_C_ppn_shift) || kernel_page_attrs))"
  apply (simp add: cpte_relation_def pte_lift_def Let_def readable_from_vm_rights_def
                   writable_from_vm_rights_def mask_def kernel_page_attrs_def
                   pte_C_ppn_shift_def pte_C_ppn_len_def)
  apply word_bitwise
  apply simp
  done

lemma cpte_relation_init_pte_C:
  "cpte_relation (init_global_pte_H idx) (init_pte_C idx)"
  apply (cases "idx \<in> kernel_mapping_slots"; cases "idx = init_kernel_window_index";
         cases "idx = elf_index";
         simp add: init_pte_C_def init_global_pte_H_def global_pte_def init_pte_to_H_def
                   vm_kernel_only_def vmrights_map_def cpte_relation_def[where pte=InvalidPTE]
                   pte_lift_def Let_def elf_index_value
                   init_kernel_window_index_value)
   apply (rule cpte_relation_kernel_page,
          simp add: bit_simps maxPTLevel_def mask_def pte_C_ppn_len_def)
  apply (rule cpte_relation_kernel_page, rule init_elf_ppn_bound)
  done

(* The final heap of the example state *)
definition init_C_hrs_upd :: "tcb_C \<Rightarrow> heap_raw_state" where
  "init_C_hrs_upd tcb \<equiv>
     hrs_mem_update
       (heap_update (pte_Ptr (init_global_pt_slot init_kernel_window_index))
                    (init_pte_C init_kernel_window_index))
       (hrs_mem_update
          (heap_update (pte_Ptr (init_global_pt_slot elf_index)) (init_pte_C elf_index))
          (hrs_mem_update (heap_update idle_ctcb_ptr tcb) init_C_hrs_irq))"

lemma init_C_hrs_upd_htd[simp]:
  "hrs_htd (init_C_hrs_upd tcb) = hrs_htd init_C_hrs_irq"
  by (simp add: init_C_hrs_upd_def)

lemma init_C_hrs_upd_clift_same:
  "\<lbrakk> typ_uinfo_t TYPE(tcb_C) \<bottom>\<^sub>t typ_uinfo_t TYPE('a);
     typ_uinfo_t TYPE(pte_C) \<bottom>\<^sub>t typ_uinfo_t TYPE('a) \<rbrakk> \<Longrightarrow>
   clift (init_C_hrs_upd tcb) = (clift init_C_hrs_irq :: 'a::mem_type typ_heap)"
  unfolding init_C_hrs_upd_def
  by (simp add: clift_heap_update_same init_C_h_t_valid_pte init_C_h_t_valid_tcb)

lemma init_C_hrs_upd_clift_tcb:
  "clift (init_C_hrs_upd tcb) = [idle_ctcb_ptr \<mapsto> tcb]"
  unfolding init_C_hrs_upd_def
  by (simp add: clift_heap_update_same clift_heap_update init_C_h_t_valid_pte
                init_C_h_t_valid_tcb init_C_clift_tcb init_C_tag_disj)

lemma init_C_hrs_upd_clift_cte:
  "clift (init_C_hrs_upd tcb) = (clift init_C_hrs_irq :: cte_C typ_heap)"
  by (rule init_C_hrs_upd_clift_same[OF init_C_tcb_cte_disj init_C_pte_cte_disj])

lemma init_C_hrs_upd_clift_pte:
  "clift (init_C_hrs_upd tcb) =
   (clift init_C_hrs_irq)
     (pte_Ptr (init_global_pt_slot elf_index) \<mapsto> init_pte_C elf_index,
      pte_Ptr (init_global_pt_slot init_kernel_window_index) \<mapsto>
        init_pte_C init_kernel_window_index)"
  unfolding init_C_hrs_upd_def
  apply (subst clift_heap_update, simp add: init_C_h_t_valid_pte)
  apply (subst clift_heap_update, simp add: init_C_h_t_valid_pte)
  apply (subst clift_heap_update_same'[OF init_C_h_t_valid_tcb init_C_tcb_pte_disj])
  apply simp
  done

lemma init_C_hrs_upd_clift_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(tcb_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(cte_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pte_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift (init_C_hrs_upd tcb) = (Map.empty :: 'a::mem_type typ_heap)"
  by (simp add: init_C_hrs_upd_clift_same init_C_clift_other)

lemma init_C_hrs_upd_clift_empty:
  "(clift (init_C_hrs_upd tcb) :: endpoint_C typ_heap) = Map.empty"
  "(clift (init_C_hrs_upd tcb) :: notification_C typ_heap) = Map.empty"
  "(clift (init_C_hrs_upd tcb) :: asid_pool_C typ_heap) = Map.empty"
  "(clift (init_C_hrs_upd tcb) :: user_data_C typ_heap) = Map.empty"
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
       riscvKSASIDTable_' := ARRAY _. NULL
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

lemma heap_to_user_data_init_pspace_H[simp]:
  "heap_to_user_data init_pspace_H um = Map.empty"
  "heap_to_device_data init_pspace_H um = Map.empty"
  by (simp_all add: heap_to_user_data_def heap_to_device_data_def Let_def)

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

lemma init_C_cpspace_pte_relation:
  "cpspace_pte_relation init_pspace_H (init_C_hrs_upd tcb)"
  unfolding init_C_hrs_upd_clift_pte init_C_clift_pte cmap_relation_def
            dom_map_to_ptes_init_pspace_H
  apply (rule conjI)
   apply (simp add: dom_if insert_absorb)
  apply (clarsimp simp: map_to_ptes_init_pspace_H)
  apply (erule disjE; clarsimp simp: inj_init_global_pt_slot init_global_pt_slots_neq
                                     inj_eq[OF inj_init_global_pt_slot])
   apply (rename_tac idx)
   apply (case_tac "idx = init_kernel_window_index"; case_tac "idx = elf_index";
          simp add: cpte_relation_init_pte_C init_global_pte_H_invalid
                    cpte_relation_makeObject[simplified makeObject_pte, simplified]
                    inj_eq[OF inj_init_global_pt_slot])
  apply (simp add: image_iff[where f=init_global_pt_slot] init_global_pt_slots_neq
                   cpte_relation_makeObject[simplified makeObject_pte, simplified])
  done

lemma init_C_cpspace_pte_array_relation:
  "cpspace_pte_array_relation init_pspace_H (init_C_hrs_upd tcb)"
  by (simp add: carray_map_relation_def init_C_h_t_valid_pt objBits_simps
                init_carray_pt[simplified])

lemma init_C_cpspace_relation:
  "cpspace_relation (ksPSpace init_H_st) (underlying_memory (ksMachineState init_H_st))
                    (t_hrs_' init_C_globals)"
  by (simp add: cpspace_relation_def ksPSpace_init_H_st init_C_cpspace_cte_relation
                init_C_cpspace_pte_relation init_C_cpspace_pte_array_relation[simplified]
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
  "init_C_tcb_ctes_span \<subseteq> init_global_refs'"
  "init_C_pt_span \<subseteq> init_global_refs'"
  "init_C_level1_pt_span \<subseteq> init_global_refs'"
  "init_C_irq_span \<subseteq> init_global_refs'"
  unfolding init_C_regions_global_refs'[symmetric] init_C_pt_spans init_C_irq_span
  using init_C_tcb_span init_C_tcb_ctes_span
  by blast+

end (* kernel_m *)

section \<open>The example state is an initial state\<close>

(* Collect the symbol layout assumptions and other state independent assumptions that are used
   in the state relation. Anything that satisfies these assumptions will produce a valid
   initial state. *)
locale init_C_layout_assms = state_rel +
  assumes init_irq_node_symbol: "symbol_table ''intStateIRQNode'' = init_irq_node_ptr"
  assumes init_global_pt_symbol: "symbol_table ''kernel_root_pageTable'' = riscv_global_pt_ptr"
  assumes init_global_level1_pt_symbol:
    "symbol_table ''kernel_image_level1_pt'' = riscv_global_level1_pt_ptr"
  assumes init_kernel_vspace: "riscvKSKernelVSpace_C = init_vspace_uses"
  assumes init_domain_kernel_data: "- domain \<subseteq> kernel_data_refs"
  assumes init_global_refs_domain: "init_global_refs' \<subseteq> domain"
  assumes init_globals_list_distinct:
    "globals_list_distinct (- kernel_data_refs) symbol_table globals_list"

locale init_C_layout = kernel_m + init_C_layout_assms
begin

lemma init_C_arch_state_relation:
  "carch_state_relation (ksArchState init_H_st) init_C_globals"
  unfolding carch_state_relation_def
  by (simp add: init_C_globals_def init_kernel_vspace array_relation_def option_to_ptr_def
                option_to_0_def carch_globals_def globalPTs_to_H_def init_global_pt_symbol
                init_global_level1_pt_symbol index_fcp_const
           cong: if_cong)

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
  "hrs_htd (t_hrs_' init_C_globals) \<Turnstile>\<^sub>t riscvKSGlobalPT_Ptr"
  by (simp_all add: init_irq_node_symbol init_global_pt_symbol init_C_h_t_valid_irq_array
                    init_C_h_t_valid_pt)

lemma init_C_ptr_span_globals:
  "ptr_span intStateIRQNode_array_Ptr \<subseteq> kernel_data_refs"
  "ptr_span riscvKSGlobalPT_Ptr \<subseteq> kernel_data_refs"
  using init_C_spans_global_refs' init_global_refs'_kernel_data_refs
  by (auto simp: init_irq_node_symbol init_global_pt_symbol)

lemma init_C_htd_safe_domain:
  "htd_safe domain (hrs_htd (t_hrs_' init_C_globals))"
  by simp
     (rule init_C_htd_safe;
      rule init_C_spans_global_refs'[THEN order_trans, OF init_global_refs_domain])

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
  "init_kernel_globals_slot \<equiv> 2 ^ 20"

definition init_symbol_table :: "string \<Rightarrow> addr" where
  "init_symbol_table \<equiv>
     (slot_symbol_table init_kernel_globals_ptr init_kernel_globals_slot
                        kernel_all_global_addresses.global_data_list)
       (''intStateIRQNode'' := init_irq_node_ptr,
        ''kernel_root_pageTable'' := riscv_global_pt_ptr,
        ''kernel_image_level1_pt'' := riscv_global_level1_pt_ptr)"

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
     global_data_name gd \<notin> {''intStateIRQNode'', ''kernel_root_pageTable'',
                             ''kernel_image_level1_pt''}"
  by (simp only: init_globals_list_defs list.set ball_simps global_data_size_simps
                 global_data_name_simps)
     simp

lemma init_kernel_globals_ptr_aligned:
  "is_aligned init_kernel_globals_ptr init_kernel_globals_bits"
  by (simp add: init_kernel_globals_ptr_def init_kernel_globals_bits_def pptr_base_def pptrBase_def
                canonical_bit_def is_aligned_def)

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
  "init_C_layout_assms init_symbol_table UNIV init_vspace_uses"
  by unfold_locales
     (simp_all add: init_symbol_table_globals_list_distinct, simp_all add: init_symbol_table_def)

end (* Arch *)

end
