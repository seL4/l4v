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


section \<open>Objects of the Haskell-level example state\<close>

(* Projections from the init_H_st heap to the object types of the C state relation. *)

context
  notes [simp del] = global_pml4_def global_pdpt_def global_pd_def
begin

lemma map_to_empty_init_pspace_H[simp]:
  "map_to_eps init_pspace_H = Map.empty"
  "map_to_ntfns init_pspace_H = Map.empty"
  "map_to_asidpools init_pspace_H = Map.empty"
  "map_to_ptes init_pspace_H = Map.empty"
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

(* The entries of the global tables. *)
lemma map_to_pml4es_init_pspace_H:
  "map_to_pml4es init_pspace_H (init_table_slot init_global_pml4 idx) =
   Some (init_pml4e_to_H (global_pml4 idx))"
  by (simp add: map_comp_def projectKO_opts_defs init_arch_objs_H_slots[THEN init_pspace_H_arch])

lemma map_to_pdptes_init_pspace_H:
  "map_to_pdptes init_pspace_H (init_table_slot init_global_pdpt idx) =
   Some (init_pdpte_to_H (global_pdpt idx))"
  by (simp add: map_comp_def projectKO_opts_defs init_arch_objs_H_slots[THEN init_pspace_H_arch])

lemma map_to_pdes_init_pspace_H:
  "map_to_pdes init_pspace_H (init_table_slot init_global_pd idx) =
   Some (init_pde_to_H (global_pd idx))"
  by (simp add: map_comp_def projectKO_opts_defs init_arch_objs_H_slots[THEN init_pspace_H_arch])

lemma dom_map_to_pml4es_init_pspace_H:
  "dom (map_to_pml4es init_pspace_H) = range (init_table_slot init_global_pml4)"
  by (auto simp: map_comp_def projectKO_opts_defs init_pspace_H_arch_iff
                 init_arch_objs_H_slots[THEN init_pspace_H_arch]
           dest!: init_arch_objs_H_cases
           split: option.splits kernel_object.splits arch_kernel_object.splits)

lemma dom_map_to_pdptes_init_pspace_H:
  "dom (map_to_pdptes init_pspace_H) = range (init_table_slot init_global_pdpt)"
  by (auto simp: map_comp_def projectKO_opts_defs init_pspace_H_arch_iff
                 init_arch_objs_H_slots[THEN init_pspace_H_arch]
           dest!: init_arch_objs_H_cases
           split: option.splits kernel_object.splits arch_kernel_object.splits)

lemma dom_map_to_pdes_init_pspace_H:
  "dom (map_to_pdes init_pspace_H) = range (init_table_slot init_global_pd)"
  by (auto simp: map_comp_def projectKO_opts_defs init_pspace_H_arch_iff
                 init_arch_objs_H_slots[THEN init_pspace_H_arch]
           dest!: init_arch_objs_H_cases
           split: option.splits kernel_object.splits arch_kernel_object.splits)

end (* nested simp del context *)

lemma init_carray_table:
  assumes al: "is_aligned base table_size"
  assumes dom: "dom m = range (init_table_slot base)"
  shows
    "(is_aligned p table_size \<and>
      (\<forall>p'. p' && ~~ mask table_size = p \<and> is_aligned p' word_size_bits \<longrightarrow> p' \<in> dom m)) =
     (p = base)"
  apply (rule iffI)
   apply clarsimp
   apply (drule_tac x=p in spec)
   apply (clarsimp simp: dom)
   apply (erule impE)
    apply (erule is_aligned_weaken, simp add: bit_simps)
   apply clarsimp
   apply (drule is_aligned_neg_mask_eq)
   apply (simp add: init_table_slot_base[OF al])
  apply (simp add: al dom init_table_slot_cover)
  done

end (* Arch *)

section \<open>Memory regions and pointer guards of the initial objects\<close>

context begin interpretation Arch .

definition init_C_tcb_region :: "machine_word set" where
  "init_C_tcb_region \<equiv> {idle_thread_ptr ..+ 2 ^ tcbBlockSizeBits}"

definition init_C_pml4_region :: "machine_word set" where
  "init_C_pml4_region \<equiv> {init_global_pml4 ..+ 2 ^ pml4Bits}"

definition init_C_pdpt_region :: "machine_word set" where
  "init_C_pdpt_region \<equiv> {init_global_pdpt ..+ 2 ^ pdptBits}"

definition init_C_pd_region :: "machine_word set" where
  "init_C_pd_region \<equiv> {init_global_pd ..+ 2 ^ pdBits}"

definition init_C_irq_region :: "machine_word set" where
  "init_C_irq_region \<equiv> {init_irq_node_ptr ..+ 2 ^ (LENGTH(irq_len) + cteSizeBits)}"

definition init_C_ioports_region :: "machine_word set" where
  "init_C_ioports_region \<equiv> {init_ioport_table_ptr ..+ 2 ^ init_ioport_table_bits}"

lemmas init_C_region_defs =
  init_C_tcb_region_def init_C_pml4_region_def init_C_pdpt_region_def init_C_pd_region_def
  init_C_irq_region_def init_C_ioports_region_def

(* The regions, in the order of their addresses. *)
lemma init_C_regions_disjoint:
  "init_C_tcb_region \<inter> init_C_irq_region = {}"
  "init_C_tcb_region \<inter> init_C_pml4_region = {}"
  "init_C_tcb_region \<inter> init_C_pdpt_region = {}"
  "init_C_tcb_region \<inter> init_C_pd_region = {}"
  "init_C_irq_region \<inter> init_C_pml4_region = {}"
  "init_C_irq_region \<inter> init_C_pdpt_region = {}"
  "init_C_irq_region \<inter> init_C_pd_region = {}"
  "init_C_pml4_region \<inter> init_C_pdpt_region = {}"
  "init_C_pml4_region \<inter> init_C_pd_region = {}"
  "init_C_pdpt_region \<inter> init_C_pd_region = {}"
  "init_C_tcb_region \<inter> init_C_ioports_region = {}"
  "init_C_irq_region \<inter> init_C_ioports_region = {}"
  "init_C_pml4_region \<inter> init_C_ioports_region = {}"
  "init_C_pdpt_region \<inter> init_C_ioports_region = {}"
  "init_C_pd_region \<inter> init_C_ioports_region = {}"
  unfolding init_C_region_defs
  apply (rule intvl_disjoint_unat_le;
         simp add: idle_thread_ptr_def init_irq_node_ptr_def init_global_pml4_def
                   init_global_pdpt_def init_global_pd_def init_ioport_table_ptr_def
                   init_ioport_table_bits_def kernel_base_def bit_simps objBits_simps')+
  done

lemma init_C_regions_global_refs':
  "init_C_tcb_region \<union> init_C_pml4_region \<union> init_C_pdpt_region \<union> init_C_pd_region \<union>
   init_C_irq_region \<union> init_C_ioports_region = init_global_refs'"
  using init_irq_node_ptr_aligned
  by (simp add: init_C_region_defs init_global_refs'_def upto_intvl_eq add_mask_fold
                idle_thread_ptr_aligned word_size init_global_tables_aligned_bits[simplified]
                init_ioport_table_ptr_aligned)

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
  apply (rule intvl_disjoint_unat_le; simp add: idle_thread_ptr_def kernel_base_def
                                                ctcb_offset_defs tcb_cnode_entries_val)
  done

lemma init_C_table_spans:
  "{init_global_pml4 ..+ CARD(pt_array_len) * size_of TYPE(pml4e_C)} = init_C_pml4_region"
  "{init_global_pdpt ..+ CARD(pt_array_len) * size_of TYPE(pdpte_C)} = init_C_pdpt_region"
  "{init_global_pd ..+ CARD(pt_array_len) * size_of TYPE(pde_C)} = init_C_pd_region"
  unfolding init_C_region_defs
  by (simp_all add: bit_simps)

lemma init_C_tcb_guard:
  "c_guard (tcb_ptr_to_ctcb_ptr idle_thread_ptr)"
  apply (rule is_aligned_c_guard[where n=ctcb_size_bits and m=word_size_bits])
      apply (simp add: tcb_ptr_to_ctcb_ptr_def)
      apply (rule aligned_add_aligned[OF idle_thread_ptr_aligned];
             simp add: ctcb_offset_defs objBits_simps' is_aligned_def)
     apply (simp add: tcb_ptr_to_ctcb_ptr_def idle_thread_ptr_def kernel_base_def ctcb_offset_defs)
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

lemma init_C_pml4_guard:
  "\<forall>k < CARD(pt_array_len). c_guard (CTypesDefs.ptr_add (pml4e_Ptr init_global_pml4) (of_nat k))"
  apply (intro allI impI)
  apply (rule array_elem_c_guard[where sz=table_size and n=word_size_bits and m=word_size_bits];
         simp add: init_global_tables_aligned[simplified bit_simps] init_global_tables_neq_0
                   bit_simps align_of_def)
  done

lemma init_C_pdpt_guard:
  "\<forall>k < CARD(pt_array_len). c_guard (CTypesDefs.ptr_add (pdpte_Ptr init_global_pdpt) (of_nat k))"
  apply (intro allI impI)
  apply (rule array_elem_c_guard[where sz=table_size and n=word_size_bits and m=word_size_bits];
         simp add: init_global_tables_aligned[simplified bit_simps] init_global_tables_neq_0
                   bit_simps align_of_def)
  done

lemma init_C_pd_guard:
  "\<forall>k < CARD(pt_array_len). c_guard (CTypesDefs.ptr_add (pde_Ptr init_global_pd) (of_nat k))"
  apply (intro allI impI)
  apply (rule array_elem_c_guard[where sz=table_size and n=word_size_bits and m=word_size_bits];
         simp add: init_global_tables_aligned[simplified bit_simps] init_global_tables_neq_0
                   bit_simps align_of_def)
  done

lemma init_C_table_array_guards:
  "c_guard (pml4_Ptr init_global_pml4)"
  "c_guard (pdpt_Ptr init_global_pdpt)"
  "c_guard (pd_Ptr init_global_pd)"
  by (rule is_aligned_c_guard[where n=table_size and m=word_size_bits];
      simp add: init_global_tables_aligned[simplified bit_simps] init_global_tables_neq_0
                bit_simps align_of_def align_td_array)+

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

abbreviation (input) init_ioports_ptr :: "ioport_table_C ptr" where
  "init_ioports_ptr \<equiv> ioport_table_Ptr (symbol_table ''x86KSAllocatedIOPorts'')"

(* The non-address bits of the valid entries of the global tables in C *)
definition kernel_table_attrs :: machine_word where
  "kernel_table_attrs \<equiv>
     1 \<comment> \<open>present\<close>
     || (1 << 1) \<comment> \<open>read_write\<close>"

definition kernel_page_attrs :: machine_word where
  "kernel_page_attrs \<equiv>
     kernel_table_attrs
     || (1 << 7) \<comment> \<open>page_size\<close>"

(* Contents of the global tables *)
definition init_pml4_C :: "pml4e_C[pt_array_len]" where
  "init_pml4_C \<equiv>
     ARRAY i. pml4e_C (ARRAY _. if i = CARD(pt_array_len) - 1
                                then addrFromPPtr init_global_pdpt || kernel_table_attrs
                                else 0)"

definition init_pdpt_C :: "pdpte_C[pt_array_len]" where
  "init_pdpt_C \<equiv>
     ARRAY i. pdpte_C.pdpte_C
                (ARRAY _. if i = CARD(pt_array_len) - 1
                          then addrFromPPtr init_global_pd || kernel_table_attrs
                          else (of_nat i << pageBitsForSize X64HugePage) || kernel_page_attrs)"

definition init_pd_C :: "pde_C[pt_array_len]" where
  "init_pd_C \<equiv>
     ARRAY i. pde_C.pde_C
                (ARRAY _. (((of_nat (CARD(pt_array_len) - 1) << ptTranslationBits) + of_nat i)
                           << pageBitsForSize X64LargePage)
                          || kernel_page_attrs)"

lemma init_table_C_index:
  "k < CARD(pt_array_len) \<Longrightarrow>
   init_pml4_C.[k] =
   pml4e_C (ARRAY _. if k = CARD(pt_array_len) - 1
                     then addrFromPPtr init_global_pdpt || kernel_table_attrs
                     else 0)"
  "k < CARD(pt_array_len) \<Longrightarrow>
   init_pdpt_C.[k] =
   pdpte_C.pdpte_C
     (ARRAY _. if k = CARD(pt_array_len) - 1
               then addrFromPPtr init_global_pd || kernel_table_attrs
               else (of_nat k << pageBitsForSize X64HugePage) || kernel_page_attrs)"
  "k < CARD(pt_array_len) \<Longrightarrow>
   init_pd_C.[k] =
   pde_C.pde_C
     (ARRAY _. (((of_nat (CARD(pt_array_len) - 1) << ptTranslationBits) + of_nat k)
                << pageBitsForSize X64LargePage)
               || kernel_page_attrs)"
  by (simp_all add: init_pml4_C_def init_pdpt_C_def init_pd_C_def)

lemma cpml4e_relation_init_pml4_C:
  "cpml4e_relation (init_pml4e_to_H (global_pml4 idx)) (init_pml4_C.[unat idx])"
  using unat_lt2p[of idx]
  apply (cases "unat idx = CARD(pt_array_len) - 1";
         simp add: init_table_C_index init_pml4e_to_H_def cpml4e_relation_def Let_def
                   pml4e_lift_def vmrights_map_def superuser_from_vm_rights_def
                   writable_from_vm_rights_def unat_eq_of_nat addrFromPPtr_def pptrBase_def
                   init_global_pdpt_def kernel_base_def mask_def
                   kernel_table_attrs_def kernel_page_attrs_def)
  done

lemma pdpte_get_tag_kernel_page:
  "pdpte_get_tag
     (pdpte_C.pdpte_C (ARRAY _. (x << pageBitsForSize X64HugePage) || kernel_page_attrs)) =
   scast pdpte_pdpte_1g"
  apply (simp add: pdpte_get_tag_def pdpte_pdpte_1g_def kernel_page_attrs_def
                   kernel_table_attrs_def bit_simps mask_def)
  apply word_bitwise
  done

lemma pde_get_tag_kernel_page:
  "pde_get_tag
     (pde_C.pde_C (ARRAY _. (x << pageBitsForSize X64LargePage) || kernel_page_attrs)) =
   scast pde_pde_large"
  apply (simp add: pde_get_tag_def pde_pde_large_def kernel_page_attrs_def
                   kernel_table_attrs_def bit_simps mask_def)
  apply word_bitwise
  done

lemma cpdpte_relation_init_pdpt_C:
  "cpdpte_relation (init_pdpte_to_H (global_pdpt idx)) (init_pdpt_C.[unat idx])"
  using unat_lt2p[of idx]
  apply (cases "unat idx = CARD(pt_array_len) - 1")
   apply (simp add: init_table_C_index init_pdpte_to_H_def cpdpte_relation_def Let_def
                    pdpte_lift_def pdpte_get_tag_def pdpte_pdpte_1g_def pdpte_pdpte_pd_def
                    vmrights_map_def superuser_from_vm_rights_def writable_from_vm_rights_def
                    unat_eq_of_nat addrFromPPtr_def pptrBase_def init_global_pd_def
                    kernel_base_def mask_def kernel_table_attrs_def)
  apply (simp add: init_table_C_index init_pdpte_to_H_def cpdpte_relation_def Let_def
                   pdpte_lift_def pdpte_get_tag_kernel_page[simplified] pdpte_pdpte_1g_def
                   unat_eq_of_nat ucast_nat_def)
  apply (simp add: vmrights_map_def superuser_from_vm_rights_def writable_from_vm_rights_def
                   mask_def kernel_page_attrs_def kernel_table_attrs_def bit_simps)
  apply word_bitwise
  done

lemma cpde_relation_init_pd_C:
  "cpde_relation (init_pde_to_H (global_pd idx)) (init_pd_C.[unat idx])"
  using unat_lt2p[of idx]
  apply (simp add: init_table_C_index init_pde_to_H_def cpde_relation_def Let_def
                   pde_lift_def pde_get_tag_kernel_page[simplified] pde_pde_large_def pde_pde_pt_def
                   ucast_nat_def)
  apply (simp add: vmrights_map_def superuser_from_vm_rights_def writable_from_vm_rights_def
                   mask_def kernel_page_attrs_def kernel_table_attrs_def bit_simps)
  apply word_bitwise
  done

(* The memory before the idle thread TCB and the IO port table are added *)
definition init_C_mem :: heap_mem where
  "init_C_mem \<equiv>
     heap_update (pml4_Ptr init_global_pml4) init_pml4_C
       (heap_update (pdpt_Ptr init_global_pdpt) init_pdpt_C
          (heap_update (pd_Ptr init_global_pd) init_pd_C (\<lambda>_. 0)))"

lemma h_val_heap_update_Array_element:
  fixes p :: "('a::array_outer_max_size['b::array_max_count]) ptr"
  shows "k < CARD('b) \<Longrightarrow>
         h_val (heap_update p arr h) (CTypesDefs.ptr_add (ptr_coerce p :: 'a ptr) (of_nat k)) =
         arr.[k]"
  using heap_access_Array_element'[where p=p and n=k and hp="heap_update p arr h"]
  by (simp add: array_ptr_index_def h_val_heap_update)

lemma array_elem_span:
  "k < n \<Longrightarrow>
   ptr_span (CTypesDefs.ptr_add (Ptr p :: 'a::mem_type ptr) (of_nat k)) \<subseteq>
   {p ..+ n * size_of TYPE('a)}"
  apply (clarsimp simp: ptr_add_def intvl_def)
  apply (rename_tac j)
  apply (rule_tac x="k * size_of TYPE('a) + j" in exI)
  apply (drule Suc_leI)
  apply (drule_tac k="size_of TYPE('a)" in mult_le_mono1)
  apply simp
  done

lemma init_C_table_array_spans:
  "ptr_span (pml4_Ptr init_global_pml4) = init_C_pml4_region"
  "ptr_span (pdpt_Ptr init_global_pdpt) = init_C_pdpt_region"
  "ptr_span (pd_Ptr init_global_pd) = init_C_pd_region"
  using init_C_table_spans
  by simp_all

lemma init_C_pdpt_elem_span:
  "k < CARD(pt_array_len) \<Longrightarrow>
   ptr_span (CTypesDefs.ptr_add (pdpte_Ptr init_global_pdpt) (of_nat k)) \<subseteq> init_C_pdpt_region"
  unfolding init_C_table_spans[symmetric]
  by (erule array_elem_span)

lemma init_C_pd_elem_span:
  "k < CARD(pt_array_len) \<Longrightarrow>
   ptr_span (CTypesDefs.ptr_add (pde_Ptr init_global_pd) (of_nat k)) \<subseteq> init_C_pd_region"
  unfolding init_C_table_spans[symmetric]
  by (erule array_elem_span)

(* Outside the global tables, this memory is zero. *)
lemma init_C_mem_zero:
  "\<lbrakk> ptr_span p \<inter> init_C_pml4_region = {}; ptr_span p \<inter> init_C_pdpt_region = {};
     ptr_span p \<inter> init_C_pd_region = {} \<rbrakk> \<Longrightarrow>
   h_val init_C_mem (p :: 'a::mem_type ptr) = from_bytes (replicate (size_of TYPE('a)) 0)"
  unfolding init_C_mem_def
  apply (subst h_val_heap_update_disjoint, simp only: init_C_table_array_spans)+
  apply (simp add: h_val_def heap_list_rpbs)
  done

(* The entries of the global tables in the memory of the example state. *)
lemma init_C_mem_pml4e:
  "k < CARD(pt_array_len) \<Longrightarrow>
   h_val init_C_mem (CTypesDefs.ptr_add (pml4e_Ptr init_global_pml4) (of_nat k)) =
   init_pml4_C.[k]"
  unfolding init_C_mem_def
  using h_val_heap_update_Array_element[where p="pml4_Ptr init_global_pml4" and k=k]
  by simp

lemma init_C_mem_pdpte:
  "k < CARD(pt_array_len) \<Longrightarrow>
   h_val init_C_mem (CTypesDefs.ptr_add (pdpte_Ptr init_global_pdpt) (of_nat k)) =
   init_pdpt_C.[k]"
  apply (frule init_C_pdpt_elem_span)
  apply (unfold init_C_mem_def)
  apply (subst h_val_heap_update_disjoint)
   apply (cut_tac init_C_regions_disjoint, simp only: init_C_table_array_spans, blast)
  apply (cut_tac h_val_heap_update_Array_element[where p="pdpt_Ptr init_global_pdpt" and k=k];
         simp)
  done

lemma init_C_mem_pde:
  "k < CARD(pt_array_len) \<Longrightarrow>
   h_val init_C_mem (CTypesDefs.ptr_add (pde_Ptr init_global_pd) (of_nat k)) = init_pd_C.[k]"
  apply (frule init_C_pd_elem_span)
  apply (unfold init_C_mem_def)
  apply (subst h_val_heap_update_disjoint)
   apply (cut_tac init_C_regions_disjoint, simp only: init_C_table_array_spans, blast)
  apply (subst h_val_heap_update_disjoint)
   apply (cut_tac init_C_regions_disjoint, simp only: init_C_table_array_spans, blast)
  apply (cut_tac h_val_heap_update_Array_element[where p="pd_Ptr init_global_pd" and k=k]; simp)
  done

(* We start with a heap that is zero everywhere apart from the contents of the global tables and
   has types for all initial objects: idle thread TCB plus CTEs, the global tables, the IO port
   table, and the IRQ node. Some of these objects will then incrementally receive content, but no
   longer change their type. *)
definition init_C_hrs_tcb :: heap_raw_state where
  "init_C_hrs_tcb \<equiv> hrs_htd_update (ptr_retyps_gen 1 idle_ctcb_ptr False) (init_C_mem, empty_htd)"

definition init_C_hrs_tcb_ctes :: heap_raw_state where
  "init_C_hrs_tcb_ctes \<equiv>
     hrs_htd_update (ptr_retyps_gen tcb_cnode_entries (cte_Ptr idle_thread_ptr) True)
                    init_C_hrs_tcb"

definition init_C_hrs_pml4 :: heap_raw_state where
  "init_C_hrs_pml4 \<equiv>
     hrs_htd_update (ptr_retyps_gen 1 (pml4_Ptr init_global_pml4) False) init_C_hrs_tcb_ctes"

definition init_C_hrs_pdpt :: heap_raw_state where
  "init_C_hrs_pdpt \<equiv>
     hrs_htd_update (ptr_retyps_gen 1 (pdpt_Ptr init_global_pdpt) False) init_C_hrs_pml4"

definition init_C_hrs_pd :: heap_raw_state where
  "init_C_hrs_pd \<equiv>
     hrs_htd_update (ptr_retyps_gen 1 (pd_Ptr init_global_pd) False) init_C_hrs_pdpt"

definition init_C_hrs_ioports :: heap_raw_state where
  "init_C_hrs_ioports \<equiv>
     hrs_htd_update (ptr_retyps_gen 1 init_ioports_ptr False) init_C_hrs_pd"

definition init_C_hrs_irq :: heap_raw_state where
  "init_C_hrs_irq \<equiv>
     hrs_htd_update (ptr_retyps_gen CARD(intState_array_size) (cte_Ptr init_irq_node_ptr) True)
                    init_C_hrs_ioports"

lemmas init_C_hrs_defs =
  init_C_hrs_irq_def init_C_hrs_ioports_def init_C_hrs_pd_def init_C_hrs_pdpt_def
  init_C_hrs_pml4_def init_C_hrs_tcb_ctes_def init_C_hrs_tcb_def

lemma init_C_hrs_pml4_elems:
  "init_C_hrs_pml4 =
   hrs_htd_update (ptr_retyps_gen CARD(pt_array_len) (pml4e_Ptr init_global_pml4) True)
                  init_C_hrs_tcb_ctes"
  unfolding init_C_hrs_pml4_def ptr_retyp_to_array
  by simp

lemma init_C_hrs_pdpt_elems:
  "init_C_hrs_pdpt =
   hrs_htd_update (ptr_retyps_gen CARD(pt_array_len) (pdpte_Ptr init_global_pdpt) True)
                  init_C_hrs_pml4"
  unfolding init_C_hrs_pdpt_def ptr_retyp_to_array
  by simp

lemma init_C_hrs_pd_elems:
  "init_C_hrs_pd =
   hrs_htd_update (ptr_retyps_gen CARD(pt_array_len) (pde_Ptr init_global_pd) True) init_C_hrs_pdpt"
  unfolding init_C_hrs_pd_def ptr_retyp_to_array
  by simp

lemma init_C_hrs_mem:
  "hrs_mem init_C_hrs_tcb = init_C_mem"
  "hrs_mem init_C_hrs_tcb_ctes = init_C_mem"
  "hrs_mem init_C_hrs_pml4 = init_C_mem"
  "hrs_mem init_C_hrs_pdpt = init_C_mem"
  "hrs_mem init_C_hrs_pd = init_C_mem"
  "hrs_mem init_C_hrs_ioports = init_C_mem"
  "hrs_mem init_C_hrs_irq = init_C_mem"
  by (simp_all add: init_C_hrs_defs hrs_mem_def hrs_htd_update_def)

end (* kernel_m *)

(* Collect the symbol layout assumptions and other state independent assumptions that are used
   in the state relation. Anything that satisfies these assumptions will produce a valid
   initial state. *)
locale init_C_layout_assms = state_rel +
  assumes init_irq_node_symbol: "symbol_table ''intStateIRQNode'' = init_irq_node_ptr"
  assumes init_global_pml4_symbol: "symbol_table ''x64KSSKIMPML4'' = init_global_pml4"
  assumes init_global_pdpt_symbol: "symbol_table ''x64KSSKIMPDPT'' = init_global_pdpt"
  assumes init_global_pd_symbol: "symbol_table ''x64KSSKIMPD'' = init_global_pd"
  assumes init_ioports_symbol: "symbol_table ''x86KSAllocatedIOPorts'' = init_ioport_table_ptr"
  assumes init_kernel_vspace: "x64KSKernelVSpace_C = x64_kernel_vspace init_arch_state"
  assumes init_domain_kernel_data: "- domain \<subseteq> kernel_data_refs"
  assumes init_global_refs_domain: "init_global_refs' \<subseteq> domain"
  assumes init_globals_list_distinct:
    "globals_list_distinct (- kernel_data_refs) symbol_table globals_list"

locale init_C_layout = kernel_m + init_C_layout_assms
begin

lemma init_C_ioports_span:
  "ptr_span init_ioports_ptr = init_C_ioports_region"
  by (simp add: init_ioports_symbol init_C_ioports_region_def init_ioport_table_bits_def)

lemma init_ioports_guard:
  "c_guard init_ioports_ptr"
  unfolding init_ioports_symbol
  apply (rule is_aligned_c_guard[where n=init_ioport_table_bits and m=word_size_bits];
         simp add: init_ioport_table_ptr_aligned init_ioport_table_bits_def align_of_def
                   align_td_array word_size_bits_def init_ioport_table_ptr_def kernel_base_def
                   is_aligned_def)
  done

lemma init_ioports_kernel_data:
  "ptr_span init_ioports_ptr \<subseteq> kernel_data_refs"
  using init_C_regions_global_refs' init_global_refs'_kernel_data_refs
  unfolding init_C_ioports_span
  by blast

lemma init_ioports_domain:
  "ptr_span init_ioports_ptr \<subseteq> domain"
  using init_C_regions_global_refs' init_global_refs_domain
  unfolding init_C_ioports_span
  by blast

(* Each region is disjoint from the regions that are typed before it. *)
lemma init_C_regions_fresh:
  "init_C_pml4_region \<inter> init_C_tcb_region = {}"
  "init_C_pdpt_region \<inter> (init_C_tcb_region \<union> init_C_pml4_region) = {}"
  "init_C_pd_region \<inter> (init_C_tcb_region \<union> init_C_pml4_region \<union> init_C_pdpt_region) = {}"
  "init_C_ioports_region \<inter>
   (init_C_tcb_region \<union> init_C_pml4_region \<union> init_C_pdpt_region \<union> init_C_pd_region) = {}"
  "init_C_irq_region \<inter>
   (init_C_tcb_region \<union> init_C_pml4_region \<union> init_C_pdpt_region \<union> init_C_pd_region \<union>
    init_C_ioports_region) = {}"
  using init_C_regions_disjoint
  by (simp_all add: Int_Un_distrib Int_Un_distrib2 Int_commute)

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

lemma init_C_bytes_pml4:
  "{p ..+ n} \<inter> (init_C_tcb_region \<union> init_C_pml4_region) = {} \<Longrightarrow>
   region_is_bytes' p n (hrs_htd init_C_hrs_pml4)"
  apply (subst init_C_hrs_pml4_elems)
  apply (erule region_is_bytes'_retype_step[OF init_C_bytes_tcb_ctes, rotated -1];
         simp only: ptr_val.simps init_C_table_spans order_refl)
  done

lemma init_C_bytes_pdpt:
  "{p ..+ n} \<inter> (init_C_tcb_region \<union> init_C_pml4_region \<union> init_C_pdpt_region) = {} \<Longrightarrow>
   region_is_bytes' p n (hrs_htd init_C_hrs_pdpt)"
  apply (subst init_C_hrs_pdpt_elems)
  apply (erule region_is_bytes'_retype_step[OF init_C_bytes_pml4, rotated -1];
         simp only: ptr_val.simps init_C_table_spans order_refl)
  done

lemma init_C_bytes_pd:
  "{p ..+ n} \<inter>
   (init_C_tcb_region \<union> init_C_pml4_region \<union> init_C_pdpt_region \<union> init_C_pd_region) = {} \<Longrightarrow>
   region_is_bytes' p n (hrs_htd init_C_hrs_pd)"
  apply (subst init_C_hrs_pd_elems)
  apply (erule region_is_bytes'_retype_step[OF init_C_bytes_pdpt, rotated -1];
         simp only: ptr_val.simps init_C_table_spans order_refl)
  done

lemma init_C_bytes_ioports:
  "{p ..+ n} \<inter>
   (init_C_tcb_region \<union> init_C_pml4_region \<union> init_C_pdpt_region \<union> init_C_pd_region \<union>
    init_C_ioports_region) = {} \<Longrightarrow>
   region_is_bytes' p n (hrs_htd init_C_hrs_ioports)"
  unfolding init_C_hrs_ioports_def
  by (erule region_is_bytes'_retype_step[OF init_C_bytes_pd, rotated -1];
      simp add: init_C_ioports_span[symmetric])

lemmas init_C_tcb_ctes_bytes = init_C_bytes_tcb[OF init_C_tcb_ctes_tcb_disjoint]

lemma init_C_pml4_bytes:
  "region_is_bytes' init_global_pml4 (CARD(pt_array_len) * size_of TYPE(pml4e_C))
                    (hrs_htd init_C_hrs_tcb_ctes)"
  by (rule init_C_bytes_tcb_ctes init_C_bytes_pml4 init_C_bytes_pdpt,
      simp only: init_C_table_spans init_C_regions_fresh)

lemma init_C_pdpt_bytes:
  "region_is_bytes' init_global_pdpt (CARD(pt_array_len) * size_of TYPE(pdpte_C))
                    (hrs_htd init_C_hrs_pml4)"
  by (rule init_C_bytes_tcb_ctes init_C_bytes_pml4 init_C_bytes_pdpt,
      simp only: init_C_table_spans init_C_regions_fresh)

lemma init_C_pd_bytes:
  "region_is_bytes' init_global_pd (CARD(pt_array_len) * size_of TYPE(pde_C))
                    (hrs_htd init_C_hrs_pdpt)"
  by (rule init_C_bytes_tcb_ctes init_C_bytes_pml4 init_C_bytes_pdpt,
      simp only: init_C_table_spans init_C_regions_fresh)

lemma init_C_ioports_bytes:
  "region_is_bytes' (ptr_val init_ioports_ptr) (size_of TYPE(ioport_table_C))
                    (hrs_htd init_C_hrs_pd)"
  by (rule init_C_bytes_pd) (simp only: init_C_ioports_span init_C_regions_fresh)

lemma init_C_irq_bytes:
  "region_is_bytes' init_irq_node_ptr (CARD(intState_array_size) * size_of TYPE(cte_C))
                    (hrs_htd init_C_hrs_ioports)"
  by (rule init_C_bytes_ioports) (simp only: init_C_irq_span init_C_regions_fresh)

lemma init_C_tcb_ctes_size:
  "tcb_cnode_entries * size_of TYPE(cte_C) < 2 ^ word_bits"
  by (simp add: cte_C_size word_bits_def tcb_cnode_entries_val)

lemma init_C_pml4_size:
  "CARD(pt_array_len) * size_of TYPE(pml4e_C) < 2 ^ word_bits"
  by (simp add: cte_C_size word_bits_def)

lemma init_C_pdpt_size:
  "CARD(pt_array_len) * size_of TYPE(pdpte_C) < 2 ^ word_bits"
  by (simp add: cte_C_size word_bits_def)

lemma init_C_pd_size:
  "CARD(pt_array_len) * size_of TYPE(pde_C) < 2 ^ word_bits"
  by (simp add: cte_C_size word_bits_def)

lemma init_C_irq_size:
  "CARD(intState_array_size) * size_of TYPE(cte_C) < 2 ^ word_bits"
  by (simp add: cte_C_size word_bits_def)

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

lemma init_C_clift_pml4_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pml4e_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_pml4 = (clift init_C_hrs_tcb_ctes :: 'a::mem_type typ_heap)"
  apply (subst init_C_hrs_pml4_elems)
  apply (erule (1) clift_ptr_retyps_gen_other_Ptr[OF init_C_pml4_bytes init_C_pml4_size])
  done

lemma init_C_clift_pdpt_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pdpte_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_pdpt = (clift init_C_hrs_pml4 :: 'a::mem_type typ_heap)"
  apply (subst init_C_hrs_pdpt_elems)
  apply (erule (1) clift_ptr_retyps_gen_other_Ptr[OF init_C_pdpt_bytes init_C_pdpt_size])
  done

lemma init_C_clift_pd_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pde_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_pd = (clift init_C_hrs_pdpt :: 'a::mem_type typ_heap)"
  apply (subst init_C_hrs_pd_elems)
  apply (erule (1) clift_ptr_retyps_gen_other_Ptr[OF init_C_pd_bytes init_C_pd_size])
  done

lemma init_C_clift_ioports_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(ioport_table_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_ioports = (clift init_C_hrs_pd :: 'a::mem_type typ_heap)"
  unfolding init_C_hrs_ioports_def
  using init_C_ioports_bytes
  by - (rule clift_ptr_retyps_gen_other; simp add: word_bits_def)

lemma init_C_clift_irq_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(cte_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_irq = (clift init_C_hrs_ioports :: 'a::mem_type typ_heap)"
  unfolding init_C_hrs_irq_def
  by (rule clift_ptr_retyps_gen_other_Ptr[OF init_C_irq_bytes init_C_irq_size])

lemmas init_C_clift_others =
  init_C_clift_irq_other init_C_clift_ioports_other init_C_clift_pd_other
  init_C_clift_pdpt_other init_C_clift_pml4_other init_C_clift_tcb_ctes_other
  init_C_clift_tcb_other

(* The effect of each retype step on the lifted heap of the retyped type. *)
lemma init_C_clift_tcb_tcb:
  "clift init_C_hrs_tcb = [idle_ctcb_ptr \<mapsto> h_val init_C_mem idle_ctcb_ptr]"
  unfolding init_C_hrs_tcb_def tcb_ptr_to_ctcb_ptr_def
  apply (subst clift_ptr_retyps_gen_h_val)
      apply (simp add: init_C_tcb_guard[unfolded tcb_ptr_to_ctcb_ptr_def])
     apply (simp add: hrs_htd_def)
    apply simp
   apply (simp add: addr_card_wb[symmetric])
  apply (simp add: fun_eq_iff hrs_mem_def cong: if_cong)
  done

lemma init_C_clift_tcb_ctes_cte:
  "clift init_C_hrs_tcb_ctes =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (cte_Ptr idle_thread_ptr) \<circ> of_nat) ` {k. k < tcb_cnode_entries}
        then Some (h_val init_C_mem p)
        else clift init_C_hrs_tcb p)"
  unfolding init_C_hrs_tcb_ctes_def
  by (subst clift_ptr_retyps_gen_h_val[OF init_C_tcb_ctes_guard init_C_tcb_ctes_bytes _
                                          init_C_tcb_ctes_size];
      simp add: init_C_hrs_mem cong: if_cong)

lemma init_C_clift_pml4_pml4e:
  "clift init_C_hrs_pml4 =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (pml4e_Ptr init_global_pml4) \<circ> of_nat) `
                  {k. k < CARD(pt_array_len)}
        then Some (h_val init_C_mem p)
        else clift init_C_hrs_tcb_ctes p)"
  apply (subst init_C_hrs_pml4_elems)
  apply (subst clift_ptr_retyps_gen_h_val[OF init_C_pml4_guard init_C_pml4_bytes _
                                             init_C_pml4_size];
         simp add: init_C_hrs_mem cong: if_cong)
  done

lemma init_C_clift_pdpt_pdpte:
  "clift init_C_hrs_pdpt =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (pdpte_Ptr init_global_pdpt) \<circ> of_nat) `
                  {k. k < CARD(pt_array_len)}
        then Some (h_val init_C_mem p)
        else clift init_C_hrs_pml4 p)"
  apply (subst init_C_hrs_pdpt_elems)
  apply (subst clift_ptr_retyps_gen_h_val[OF init_C_pdpt_guard init_C_pdpt_bytes _
                                             init_C_pdpt_size];
         simp add: init_C_hrs_mem cong: if_cong)
  done

lemma init_C_clift_pd_pde:
  "clift init_C_hrs_pd =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (pde_Ptr init_global_pd) \<circ> of_nat) ` {k. k < CARD(pt_array_len)}
        then Some (h_val init_C_mem p)
        else clift init_C_hrs_pdpt p)"
  apply (subst init_C_hrs_pd_elems)
  apply (subst clift_ptr_retyps_gen_h_val[OF init_C_pd_guard init_C_pd_bytes _
                                             init_C_pd_size];
         simp add: init_C_hrs_mem cong: if_cong)
  done

lemma init_C_clift_irq_cte:
  "clift init_C_hrs_irq =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (cte_Ptr init_irq_node_ptr) \<circ> of_nat) `
                  {k. k < CARD(intState_array_size)}
        then Some (h_val init_C_mem p)
        else clift init_C_hrs_ioports p)"
  unfolding init_C_hrs_irq_def
  by (subst clift_ptr_retyps_gen_h_val[OF init_C_irq_guard init_C_irq_bytes _ init_C_irq_size];
      simp add: init_C_hrs_mem cong: if_cong)

(* The global tables and the IO port table as objects of array type. *)
lemma init_C_clift_pml4_pml4:
  "clift init_C_hrs_pml4 =
   (clift init_C_hrs_tcb_ctes)
     (pml4_Ptr init_global_pml4 \<mapsto> h_val init_C_mem (pml4_Ptr init_global_pml4))"
  unfolding init_C_hrs_pml4_def
  using init_C_pml4_bytes
  by (subst clift_ptr_retyp_h_val; simp add: init_C_table_array_guards init_C_hrs_mem)

lemma init_C_clift_pdpt_pdpt:
  "clift init_C_hrs_pdpt =
   (clift init_C_hrs_pml4)
     (pdpt_Ptr init_global_pdpt \<mapsto> h_val init_C_mem (pdpt_Ptr init_global_pdpt))"
  unfolding init_C_hrs_pdpt_def
  using init_C_pdpt_bytes
  by (subst clift_ptr_retyp_h_val; simp add: init_C_table_array_guards init_C_hrs_mem)

lemma init_C_clift_pd_pd:
  "clift init_C_hrs_pd =
   (clift init_C_hrs_pdpt)(pd_Ptr init_global_pd \<mapsto> h_val init_C_mem (pd_Ptr init_global_pd))"
  unfolding init_C_hrs_pd_def
  using init_C_pd_bytes
  by (subst clift_ptr_retyp_h_val; simp add: init_C_table_array_guards init_C_hrs_mem)

lemma init_C_clift_ioports_ioports:
  "clift init_C_hrs_ioports =
   (clift init_C_hrs_pd)(init_ioports_ptr \<mapsto> h_val init_C_mem init_ioports_ptr)"
  unfolding init_C_hrs_ioports_def
  using init_C_ioports_bytes
  by (subst clift_ptr_retyp_h_val; simp add: init_ioports_guard init_C_hrs_mem)

(* The lifted heaps after all retype steps. *)
lemma init_C_clift_other:
  "\<lbrakk> typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(tcb_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(cte_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pml4e_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pdpte_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(pde_C);
     typ_uinfo_t TYPE('a) \<bottom>\<^sub>t typ_uinfo_t TYPE(ioport_table_C);
     typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(word8) \<rbrakk> \<Longrightarrow>
   clift init_C_hrs_irq = (Map.empty :: 'a::mem_type typ_heap)"
  by (simp add: init_C_clift_others)

lemma init_C_clift_tcb:
  "clift init_C_hrs_irq = [idle_ctcb_ptr \<mapsto> h_val init_C_mem idle_ctcb_ptr]"
  by (simp add: init_C_clift_tcb_tcb init_C_clift_others tag_disj_via_td_name)

lemma init_C_clift_cte:
  "clift init_C_hrs_irq =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (cte_Ptr init_irq_node_ptr) \<circ> of_nat) `
                  {k. k < CARD(intState_array_size)} \<union>
                (CTypesDefs.ptr_add (cte_Ptr idle_thread_ptr) \<circ> of_nat) ` {k. k < tcb_cnode_entries}
        then Some (h_val init_C_mem p)
        else None)"
  by (auto simp: init_C_clift_irq_cte init_C_clift_tcb_ctes_cte init_C_clift_others
                 tag_disj_via_td_name fun_eq_iff
           cong: if_cong split: if_split)

lemma init_C_clift_pml4e:
  "clift init_C_hrs_irq =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (pml4e_Ptr init_global_pml4) \<circ> of_nat) `
                  {k. k < CARD(pt_array_len)}
        then Some (h_val init_C_mem p)
        else None)"
  by (simp add: init_C_clift_pml4_pml4e init_C_clift_others tag_disj_via_td_name cong: if_cong)

lemma init_C_clift_pdpte:
  "clift init_C_hrs_irq =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (pdpte_Ptr init_global_pdpt) \<circ> of_nat) `
                  {k. k < CARD(pt_array_len)}
        then Some (h_val init_C_mem p)
        else None)"
  by (simp add: init_C_clift_pdpt_pdpte init_C_clift_others tag_disj_via_td_name cong: if_cong)

lemma init_C_clift_pde:
  "clift init_C_hrs_irq =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (pde_Ptr init_global_pd) \<circ> of_nat) ` {k. k < CARD(pt_array_len)}
        then Some (h_val init_C_mem p)
        else None)"
  by (simp add: init_C_clift_pd_pde init_C_clift_others tag_disj_via_td_name cong: if_cong)

lemma init_C_clift_pml4:
  "clift init_C_hrs_irq =
   [pml4_Ptr init_global_pml4 \<mapsto> h_val init_C_mem (pml4_Ptr init_global_pml4)]"
  by (simp add: init_C_clift_pml4_pml4 init_C_clift_others tag_disj_via_td_name)

lemma init_C_clift_pdpt:
  "clift init_C_hrs_irq =
   [pdpt_Ptr init_global_pdpt \<mapsto> h_val init_C_mem (pdpt_Ptr init_global_pdpt)]"
  by (simp add: init_C_clift_pdpt_pdpt init_C_clift_others tag_disj_via_td_name)

lemma init_C_clift_pd:
  "clift init_C_hrs_irq = [pd_Ptr init_global_pd \<mapsto> h_val init_C_mem (pd_Ptr init_global_pd)]"
  by (simp add: init_C_clift_pd_pd init_C_clift_others tag_disj_via_td_name)

lemma init_C_clift_ioports:
  "clift init_C_hrs_irq = [init_ioports_ptr \<mapsto> h_val init_C_mem init_ioports_ptr]"
  by (simp add: init_C_clift_ioports_ioports init_C_clift_others tag_disj_via_td_name)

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

lemma init_C_h_t_array_valid_tcb_ctes:
  "h_t_array_valid (hrs_htd init_C_hrs_irq) (cte_Ptr idle_thread_ptr) tcb_cnode_entries"
  apply (unfold init_C_hrs_irq_def)
  apply (rule h_t_array_valid_retype_step[rotated], simp only: ptr_val.simps init_C_irq_bytes)
  apply (unfold init_C_hrs_ioports_def)
  apply (rule h_t_array_valid_retype_step[rotated], cut_tac init_C_ioports_bytes, simp)
  apply (subst init_C_hrs_pd_elems)
  apply (rule h_t_array_valid_retype_step[rotated],
         simp only: ptr_val.simps init_C_pml4_bytes init_C_pdpt_bytes init_C_pd_bytes)
  apply (subst init_C_hrs_pdpt_elems)
  apply (rule h_t_array_valid_retype_step[rotated],
         simp only: ptr_val.simps init_C_pml4_bytes init_C_pdpt_bytes init_C_pd_bytes)
  apply (subst init_C_hrs_pml4_elems)
  apply (rule h_t_array_valid_retype_step[rotated],
         simp only: ptr_val.simps init_C_pml4_bytes init_C_pdpt_bytes init_C_pd_bytes)
  apply (unfold init_C_hrs_tcb_ctes_def hrs_htd_update)
  apply (rule h_t_array_valid_ptr_retyps_gen_array[OF _ init_C_tcb_ctes_size])
  apply (simp add: tcb_cnode_entries_val)
  done

lemma init_C_h_t_valid_tcb:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard idle_ctcb_ptr"
  by (simp add: h_t_valid_clift_Some_iff init_C_clift_tcb)

lemma init_C_h_t_valid_ioports:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard init_ioports_ptr"
  by (simp add: h_t_valid_clift_Some_iff init_C_clift_ioports)

(* The global tables are the only valid objects of table type. *)
lemma init_C_h_t_valid_tables:
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard (pml4_Ptr p) = (p = init_global_pml4)"
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard (pdpt_Ptr p) = (p = init_global_pdpt)"
  "h_t_valid (hrs_htd init_C_hrs_irq) c_guard (pd_Ptr p) = (p = init_global_pd)"
  "\<not> h_t_valid (hrs_htd init_C_hrs_irq) c_guard (pt_Ptr p)"
  by (auto simp: h_t_valid_clift_Some_iff init_C_clift_pml4 init_C_clift_pdpt init_C_clift_pd
                 init_C_clift_other tag_disj_via_td_name
           split: if_split_asm)

lemma init_C_regions_domain:
  "init_C_tcb_region \<subseteq> domain"
  "init_C_pml4_region \<subseteq> domain"
  "init_C_pdpt_region \<subseteq> domain"
  "init_C_pd_region \<subseteq> domain"
  "init_C_irq_region \<subseteq> domain"
  using init_global_refs_domain
  unfolding init_C_regions_global_refs'[symmetric]
  by simp_all

lemma init_C_spans_domain:
  "ptr_span idle_ctcb_ptr \<subseteq> domain"
  "{idle_thread_ptr ..+ tcb_cnode_entries * size_of TYPE(cte_C)} \<subseteq> domain"
  "ptr_span (pml4_Ptr init_global_pml4) \<subseteq> domain"
  "ptr_span (pdpt_Ptr init_global_pdpt) \<subseteq> domain"
  "ptr_span (pd_Ptr init_global_pd) \<subseteq> domain"
  "{init_irq_node_ptr ..+ CARD(intState_array_size) * size_of TYPE(cte_C)} \<subseteq> domain"
  using init_C_regions_domain init_C_tcb_span init_C_tcb_ctes_span
  unfolding init_C_table_array_spans init_C_irq_span
  by blast+

lemma init_C_htd_safe:
  "htd_safe domain (hrs_htd init_C_hrs_irq)"
  unfolding init_C_hrs_defs hrs_htd_update
  using init_C_spans_domain init_ioports_domain
  by - (intro ptr_retyps_htd_safe; simp add: hrs_htd_def)

(* The CTEs of the example state are zero. *)
lemma init_C_mem_irq_cte:
  "k < CARD(intState_array_size) \<Longrightarrow>
   h_val init_C_mem (CTypesDefs.ptr_add (cte_Ptr init_irq_node_ptr) (of_nat k)) =
   from_bytes (replicate (size_of TYPE(cte_C)) 0)"
  apply (drule array_elem_span[where p=init_irq_node_ptr and 'a=cte_C])
  apply (unfold init_C_irq_span)
  apply (rule init_C_mem_zero; cut_tac init_C_regions_disjoint; blast)
  done

lemma init_C_mem_tcb_cte:
  "k < tcb_cnode_entries \<Longrightarrow>
   h_val init_C_mem (CTypesDefs.ptr_add (cte_Ptr idle_thread_ptr) (of_nat k)) =
   from_bytes (replicate (size_of TYPE(cte_C)) 0)"
  apply (drule array_elem_span[where p=idle_thread_ptr and 'a=cte_C])
  apply (drule order_trans[OF _ init_C_tcb_ctes_span])
  apply (rule init_C_mem_zero; cut_tac init_C_regions_disjoint; blast)
  done

lemma init_C_clift_cte_zero:
  "clift init_C_hrs_irq =
   (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (cte_Ptr init_irq_node_ptr) \<circ> of_nat) `
                  {k. k < CARD(intState_array_size)} \<union>
                (CTypesDefs.ptr_add (cte_Ptr idle_thread_ptr) \<circ> of_nat) ` {k. k < tcb_cnode_entries}
        then Some (from_bytes (replicate (size_of TYPE(cte_C)) 0))
        else None)"
  unfolding init_C_clift_cte
  apply (rule ext, rule if_cong[OF refl _ refl])
  apply (elim UnE imageE; hypsubst;
         simp only: comp_apply mem_Collect_eq option.inject init_C_mem_irq_cte
                    init_C_mem_tcb_cte)
  done

end

section \<open>The example state\<close>

context kernel_m begin

(* The final heap of the example state, including the idle thread TCB and an empty IO port table *)
definition init_C_hrs_upd :: "tcb_C \<Rightarrow> heap_raw_state" where
  "init_C_hrs_upd tcb \<equiv>
     hrs_mem_update (heap_update init_ioports_ptr (ARRAY _. 0))
       (hrs_mem_update (heap_update idle_ctcb_ptr tcb) init_C_hrs_irq)"

lemma init_C_hrs_upd_htd[simp]:
  "hrs_htd (init_C_hrs_upd tcb) = hrs_htd init_C_hrs_irq"
  by (simp add: init_C_hrs_upd_def)

definition init_idle_tcb_C :: tcb_C where
  "init_idle_tcb_C \<equiv>
     tcb_C.tcb_C
       (arch_tcb_C (user_context_C (user_fpu_state_C (ARRAY _. 0)) (ARRAY _. 0))) \<comment> \<open>tcbArch\<close>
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
                cregs_relation_def fpu_relation_def option_to_ptr_def option_to_0_def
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
       x86KSASIDTable_' := ARRAY _. NULL,
       x64KSCurrentUserCR3_' := 1 << 63,
       x86KSnullFpuState_' := user_fpu_state_C (ARRAY i. FPUNullState (finite_index i)),
       num_ioapics_' := 1,
       ioapic_nirqs_' := ARRAY _. ucast Kernel_Config.ioapicIRQLines,
       x86KSIRQState_' := ARRAY _. x86_irq_state_C (ARRAY _. 0),
       ksCurFPUOwner_' := NULL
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

end (* kernel_m *)

context init_C_layout begin

(* The lifted heaps of the example state. *)
lemma init_C_hrs_upd_clift_same:
  "\<lbrakk> typ_uinfo_t TYPE(tcb_C) \<bottom>\<^sub>t typ_uinfo_t TYPE('a);
     typ_uinfo_t TYPE(ioport_table_C) \<bottom>\<^sub>t typ_uinfo_t TYPE('a) \<rbrakk> \<Longrightarrow>
   clift (init_C_hrs_upd tcb) = (clift init_C_hrs_irq :: 'a::mem_type typ_heap)"
  by (simp add: init_C_hrs_upd_def clift_heap_update_same init_C_h_t_valid_ioports
                init_C_h_t_valid_tcb)

lemma init_C_hrs_upd_clift_tcb:
  "clift (init_C_hrs_upd tcb) = [idle_ctcb_ptr \<mapsto> tcb]"
  by (simp add: init_C_hrs_upd_def clift_heap_update_same clift_heap_update
                init_C_h_t_valid_ioports init_C_h_t_valid_tcb init_C_clift_tcb
                tag_disj_via_td_name)

lemma init_C_hrs_upd_clift_ioports:
  "clift (init_C_hrs_upd tcb) = [init_ioports_ptr \<mapsto> ARRAY _. 0]"
  by (simp add: init_C_hrs_upd_def clift_heap_update_same clift_heap_update
                init_C_h_t_valid_ioports init_C_h_t_valid_tcb init_C_clift_ioports
                tag_disj_via_td_name)

lemma init_C_hrs_upd_clift_objs:
  "clift (init_C_hrs_upd tcb) = (clift init_C_hrs_irq :: cte_C typ_heap)"
  "clift (init_C_hrs_upd tcb) = (clift init_C_hrs_irq :: pml4e_C typ_heap)"
  "clift (init_C_hrs_upd tcb) = (clift init_C_hrs_irq :: pdpte_C typ_heap)"
  "clift (init_C_hrs_upd tcb) = (clift init_C_hrs_irq :: pde_C typ_heap)"
  by (rule init_C_hrs_upd_clift_same; rule tag_disj_via_td_name; simp)+

lemma init_C_hrs_upd_clift_empty:
  "(clift (init_C_hrs_upd tcb) :: endpoint_C typ_heap) = Map.empty"
  "(clift (init_C_hrs_upd tcb) :: notification_C typ_heap) = Map.empty"
  "(clift (init_C_hrs_upd tcb) :: asid_pool_C typ_heap) = Map.empty"
  "(clift (init_C_hrs_upd tcb) :: pte_C typ_heap) = Map.empty"
  "(clift (init_C_hrs_upd tcb) :: user_data_C typ_heap) = Map.empty"
  "(clift (init_C_hrs_upd tcb) :: user_data_device_C typ_heap) = Map.empty"
  by (simp_all add: init_C_hrs_upd_clift_same init_C_clift_other tag_disj_via_td_name)

lemma tcb_cte_slots_tcb_cnode_entries:
  "tcb_cte_slots = tcb_cnode_entries"
  by (simp add: tcb_cte_slots_def tcb_cnode_entries_val)

(* The heap relations of the example state. *)
lemma init_C_cpspace_cte_relation:
  "cpspace_cte_relation init_pspace_H (init_C_hrs_upd tcb)"
  unfolding map_to_ctes_init_pspace_H init_C_hrs_upd_clift_objs init_C_clift_cte_zero
  apply (rule cmap_relation_If_upd)
     apply (simp add: cmap_relation_def)
    apply (rule ccte_relation_makeObject[simplified makeObject_cte])
   apply (simp add: image_Un image_image ptr_add_def objBits_simps' cte_C_size
                    tcb_cte_slots_tcb_cnode_entries)
  apply simp
  done

lemma init_table_cmap_relation:
  fixes rel :: "'h \<Rightarrow> 'a::mem_type \<Rightarrow> bool"
  assumes dom: "dom m = range (init_table_slot base)"
  assumes cl:
    "cl = (\<lambda>p. if p \<in> (CTypesDefs.ptr_add (Ptr base :: 'a ptr) \<circ> of_nat) `
                         {k. k < CARD(pt_array_len)}
               then Some (h_val mem p)
               else None)"
  assumes sz: "size_of TYPE('a) = 8"
  assumes rel:
    "\<And>idx. rel (the (m (init_table_slot base idx))) (h_val mem (Ptr (init_table_slot base idx)))"
  shows "cmap_relation m cl Ptr rel"
proof -
  have ptrs:
    "(CTypesDefs.ptr_add (Ptr base :: 'a ptr) \<circ> of_nat) ` {k. k < CARD(pt_array_len)} =
     Ptr ` range (init_table_slot base)"
    by (simp add: range_init_table_slot image_image ptr_add_def sz word_size_bits_def
                  ptTranslationBits_def)
  show ?thesis
    unfolding cmap_relation_def cl ptrs dom
    by (auto simp: rel split: if_split_asm)
qed

lemma init_C_mem_table_slots:
  "h_val init_C_mem (pml4e_Ptr (init_table_slot init_global_pml4 idx)) = init_pml4_C.[unat idx]"
  "h_val init_C_mem (pdpte_Ptr (init_table_slot init_global_pdpt idx)) = init_pdpt_C.[unat idx]"
  "h_val init_C_mem (pde_Ptr (init_table_slot init_global_pd idx)) = init_pd_C.[unat idx]"
  using init_C_mem_pml4e[of "unat idx"] init_C_mem_pdpte[of "unat idx"]
        init_C_mem_pde[of "unat idx"] init_table_slot_of_nat[of "unat idx"] unat_lt2p[of idx]
  by (simp_all add: ptr_add_def word_size_bits_def ptTranslationBits_def)

lemma init_C_cpspace_pml4e_relation:
  "cpspace_pml4e_relation init_pspace_H (init_C_hrs_upd tcb)"
  apply (rule init_table_cmap_relation[where mem=init_C_mem])
     apply (rule dom_map_to_pml4es_init_pspace_H dom_map_to_pdptes_init_pspace_H
                 dom_map_to_pdes_init_pspace_H)
    apply (simp only: init_C_hrs_upd_clift_objs init_C_clift_pml4e)
   apply simp
  apply (simp only: map_to_pml4es_init_pspace_H option.sel init_C_mem_table_slots
                    cpml4e_relation_init_pml4_C)
  done

lemma init_C_cpspace_pdpte_relation:
  "cpspace_pdpte_relation init_pspace_H (init_C_hrs_upd tcb)"
  apply (rule init_table_cmap_relation[where mem=init_C_mem])
     apply (rule dom_map_to_pml4es_init_pspace_H dom_map_to_pdptes_init_pspace_H
                 dom_map_to_pdes_init_pspace_H)
    apply (simp only: init_C_hrs_upd_clift_objs init_C_clift_pdpte)
   apply simp
  apply (simp only: map_to_pdptes_init_pspace_H option.sel init_C_mem_table_slots
                    cpdpte_relation_init_pdpt_C)
  done

lemma init_C_cpspace_pde_relation:
  "cpspace_pde_relation init_pspace_H (init_C_hrs_upd tcb)"
  apply (rule init_table_cmap_relation[where mem=init_C_mem])
     apply (rule dom_map_to_pml4es_init_pspace_H dom_map_to_pdptes_init_pspace_H
                 dom_map_to_pdes_init_pspace_H)
    apply (simp only: init_C_hrs_upd_clift_objs init_C_clift_pde)
   apply simp
  apply (simp only: map_to_pdes_init_pspace_H option.sel init_C_mem_table_slots
                    cpde_relation_init_pd_C)
  done

(* The global tables are the only table-sized arrays of table entries. *)
lemma init_C_pml4e_array_relation:
  "cpspace_pml4e_array_relation init_pspace_H (init_C_hrs_upd tcb)"
  unfolding carray_map_relation_def
  by (simp add: init_C_h_t_valid_tables objBits_simps bit_simps
                init_carray_table[OF init_global_tables_aligned(1)
                                     dom_map_to_pml4es_init_pspace_H,
                                  simplified bit_simps])

lemma init_C_pdpte_array_relation:
  "cpspace_pdpte_array_relation init_pspace_H (init_C_hrs_upd tcb)"
  unfolding carray_map_relation_def
  by (simp add: init_C_h_t_valid_tables objBits_simps bit_simps
                init_carray_table[OF init_global_tables_aligned(2)
                                     dom_map_to_pdptes_init_pspace_H,
                                  simplified bit_simps])

lemma init_C_pde_array_relation:
  "cpspace_pde_array_relation init_pspace_H (init_C_hrs_upd tcb)"
  unfolding carray_map_relation_def
  by (simp add: init_C_h_t_valid_tables objBits_simps bit_simps
                init_carray_table[OF init_global_tables_aligned(3)
                                     dom_map_to_pdes_init_pspace_H,
                                  simplified bit_simps])

lemma init_C_pte_array_relation:
  "cpspace_pte_array_relation init_pspace_H (init_C_hrs_upd tcb)"
  unfolding carray_map_relation_def
  apply (clarsimp simp: init_C_h_t_valid_tables objBits_simps bit_simps)
  apply (rename_tac p)
  apply (rule_tac x=p in exI)
  apply simp
  apply (erule is_aligned_weaken, simp)
  done

lemma init_C_cpspace_relation:
  "cpspace_relation (ksPSpace init_H_st) (underlying_memory (ksMachineState init_H_st))
                    (t_hrs_' init_C_globals)"
  unfolding cpspace_relation_def ksPSpace_init_H_st t_hrs_init_C_globals
  by (intro conjI;
      (rule init_C_cpspace_cte_relation init_C_cpspace_pml4e_relation
            init_C_cpspace_pdpte_relation init_C_cpspace_pde_relation
            init_C_pml4e_array_relation init_C_pdpte_array_relation init_C_pde_array_relation
            init_C_pte_array_relation)?)
     (simp_all add: cmap_relation_def[where as=Map.empty]
                    cmap_relation_def[where as="[p \<mapsto> v]" for p v] init_C_hrs_upd_clift_empty
                    map_to_tcbs_init_pspace_H init_C_hrs_upd_clift_tcb
                    ctcb_relation_init_idle_tcb)

lemma init_C_tcb_cte_array_relation:
  "tcb_cte_array_relation init_H_st init_C_globals"
  by (clarsimp simp: cvariable_array_map_relation_def ksPSpace_init_H_st
                     map_to_tcbs_init_pspace_H
                     init_C_h_t_array_valid_tcb_ctes[simplified tcb_cnode_entries_val]
               split: if_split_asm)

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
  "hrs_htd (t_hrs_' init_C_globals) \<Turnstile>\<^sub>t x64KSSKIMPML4_Ptr"
  by (simp_all add: init_irq_node_symbol init_global_pml4_symbol init_C_h_t_valid_irq_array
                    init_C_h_t_valid_tables)

lemma init_C_spans_global_refs':
  "ptr_span (pml4_Ptr init_global_pml4) \<subseteq> init_global_refs'"
  "{init_irq_node_ptr ..+ CARD(intState_array_size) * size_of TYPE(cte_C)} \<subseteq> init_global_refs'"
  unfolding init_C_regions_global_refs'[symmetric] init_C_table_array_spans init_C_irq_span
  by blast+

lemma init_C_ptr_span_globals:
  "ptr_span intStateIRQNode_array_Ptr \<subseteq> kernel_data_refs"
  "ptr_span x64KSSKIMPML4_Ptr \<subseteq> kernel_data_refs"
  using init_C_spans_global_refs' init_global_refs'_kernel_data_refs
  by (auto simp: init_irq_node_symbol init_global_pml4_symbol)

lemma init_C_htd_safe_domain:
  "htd_safe domain (hrs_htd (t_hrs_' init_C_globals))"
  by (simp add: init_C_htd_safe)

(* The non-trivial parts of the architecture state relation: IO port bitmap, IRQ state, and
   IOAPIC line counts. *)
lemma init_C_ioport_bitmap_relation:
  "global_ioport_bitmap_relation (clift (t_hrs_' init_C_globals))
                                 (x64KSAllocatedIOPorts (ksArchState init_H_st))"
  using init_ioports_kernel_data
  by (simp add: global_ioport_bitmap_relation_def init_C_hrs_upd_clift_ioports
                cioport_bitmap_to_H_def init_arch_state_def index_fcp_const)

lemma init_C_irq_state_relation:
  "array_relation x64_irq_state_relation maxIRQ (x64KSIRQState (ksArchState init_H_st))
                  (x86KSIRQState_' init_C_globals)"
  by (simp add: array_relation_def init_C_globals_def x64_irq_state_relation_def index_fcp_const
                x86_irq_state_lift_def x86_irq_state_get_tag_def x86_irq_state_irq_free_def)

lemma init_C_ioapic_nirqs_relation:
  "array_relation (=) (of_nat Kernel_Config.maxNumIOAPIC - 1)
                  (x64KSIOAPICnIRQs (ksArchState init_H_st)) (ioapic_nirqs_' init_C_globals)"
proof -
  have "ioapic < of_nat Kernel_Config.maxNumIOAPIC"
    if "ioapic \<le> of_nat Kernel_Config.maxNumIOAPIC - 1" for ioapic :: machine_word
    using maxNumIOAPIC_not_zero that
    by - (rule word_leq_minus_one_le; clarsimp)
  then show ?thesis
    by (simp add: array_relation_def init_C_globals_def init_arch_state_def index_fcp_const)
qed

lemma init_C_arch_state_relation:
  "carch_state_relation (ksArchState init_H_st) init_C_globals"
  unfolding carch_state_relation_def
  apply (intro conjI;
         (rule init_C_ioport_bitmap_relation init_C_irq_state_relation
               init_C_ioapic_nirqs_relation)?)
  apply (simp_all add: init_C_globals_def init_kernel_vspace array_relation_def
                       option_to_ptr_def option_to_0_def carch_globals_def
                       init_global_pml4_symbol init_global_pdpt_symbol init_global_pd_symbol
                       ccr3_relation_def fpu_null_state_relation_def cur_fpu_relation_def
                       mask_def init_arch_state_def index_fcp_const)
  done

lemma init_C_cstate_relation:
  "cstate_relation init_H_st init_C_globals"
  unfolding cstate_relation_def Let_def
  apply (intro conjI;
         (rule init_C_cpspace_relation init_C_ready_queues_relation init_C_bitmap_L1_relation
               init_C_bitmap_L2_relation init_C_interrupt_relation
               init_C_scheduler_action_relation init_C_machine_state_relation
               init_C_cte_array_relation init_C_tcb_cte_array_relation init_C_ghost_size_rel
               init_C_h_t_valid_globals init_C_ptr_span_globals init_C_htd_safe_domain
               init_domain_kernel_data init_globals_list_distinct
               init_C_dom_schedule_relation init_C_arch_state_relation)?)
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

(* An example symbol table *)

instance x86_irq_state_C :: array_outer_packed ..

context begin interpretation Arch .

definition init_kernel_globals_slot :: nat where
  "init_kernel_globals_slot \<equiv> 2 ^ 23"

definition init_symbol_table :: "string \<Rightarrow> addr" where
  "init_symbol_table \<equiv>
     (slot_symbol_table init_kernel_globals_ptr init_kernel_globals_slot
                        kernel_all_global_addresses.global_data_list)
       (''intStateIRQNode'' := init_irq_node_ptr,
        ''x64KSSKIMPML4'' := init_global_pml4,
        ''x64KSSKIMPDPT'' := init_global_pdpt,
        ''x64KSSKIMPD'' := init_global_pd,
        ''x86KSAllocatedIOPorts'' := init_ioport_table_ptr)"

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
     global_data_name gd \<notin> {''intStateIRQNode'', ''x64KSSKIMPML4'', ''x64KSSKIMPDPT'',
                             ''x64KSSKIMPD'', ''x86KSAllocatedIOPorts''}"
  by (simp only: init_globals_list_defs list.set ball_simps global_data_size_simps
                 global_data_name_simps)
     simp

lemma init_kernel_globals_ptr_aligned:
  "is_aligned init_kernel_globals_ptr init_kernel_globals_bits"
  by (simp add: init_kernel_globals_ptr_def init_kernel_globals_bits_def pptr_base_def pptrBase_def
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
  "init_C_layout_assms init_symbol_table UNIV (x64_kernel_vspace init_arch_state)"
  by unfold_locales
     (simp_all add: init_symbol_table_globals_list_distinct, simp_all add: init_symbol_table_def)

end (* Arch *)

end
