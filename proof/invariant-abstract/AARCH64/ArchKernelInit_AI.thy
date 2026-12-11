(*
 * Copyright 2022, Proofcraft Pty Ltd
 * Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

theory ArchKernelInit_AI
imports
  ADT_AI
  Tcb_AI
  Arch_AI
begin

context Arch begin arch_global_naming

text \<open>
  Showing that there is a state that satisfies the abstract invariants.
\<close>

lemmas ptr_defs = idle_thread_ptr_def idle_sc_ptr_def init_irq_node_ptr_def arm_global_pt_ptr_def
lemmas state_defs = init_A_st_def init_kheap_defs init_arch_state_def
                    init_vspace_uses_def ptr_defs global_pt_obj_def

lemma is_tcb_TCB[simp]: "is_tcb (TCB t)" by (simp add: is_tcb_def)

lemma ran_empty_cnode[simp]: "ran (empty_cnode n) = {NullCap}"
  apply (rule equalityI; clarsimp simp: ran_def empty_cnode_def)
  apply (rule_tac x="replicate n False" in exI)
  apply simp
  done

lemma empty_cnode_apply[simp]:
  "(empty_cnode n xs = Some cap) = (length xs = n \<and> cap = NullCap)"
  by (auto simp add: empty_cnode_def)

lemma valid_cs_size_empty[simp]:
  "valid_cs_size n (empty_cnode n) = (n < word_bits - cte_level_bits)"
  using wf_empty_bits [of n] by (simp add: valid_cs_size_def)

lemma init_cdt [simp]:
  "cdt init_A_st = init_cdt"
  by (simp add: state_defs)

lemma mdp_parent_empty[simp]:
  "\<not>Map.empty \<Turnstile> x \<rightarrow> y"
  by (auto simp: cdt_parent_of_def dest: tranclD)

lemma descendants_empty[simp]:
  "descendants_of x Map.empty = {}"
  by (clarsimp simp: descendants_of_def)

lemma is_reply_cap_NullCap[simp]: "\<not>is_reply_cap NullCap"
  by (simp add: is_reply_cap_def)

declare cap_range_NullCap [simp]

schematic_goal pptr_base_num:
  "pptr_base = ?val"
  by (simp add: pptr_base_def pptrBase_def canonical_bit_def)

schematic_goal kernel_elf_base_num:
  "kernel_elf_base = ?val"
  by (simp add: kernel_elf_base_def kernelELFBase_def)

schematic_goal kdev_base_num:
  "kdev_base = ?val"
  by (simp add: kdev_base_def kdevBase_def)

definition irq_node_bits :: nat where
  "irq_node_bits = cte_level_bits + LENGTH(irq_len)"

lemmas irq_node_bits_num = irq_node_bits_def[unfolded cte_level_bits_def, simplified]

lemma is_aligned_init_irq_node_ptr:
  "is_aligned init_irq_node_ptr irq_node_bits"
  by (simp add: is_aligned_def init_irq_node_ptr_def kernel_elf_base_num irq_node_bits_num)

lemma irq_node_offset_less:
  "(ucast (irq::irq) << cte_level_bits :: machine_word) < 2 ^ irq_node_bits"
  by (simp add: irq_node_bits_def cte_level_bits_def)
     word_bitwise

(* Some other architectures need to prove more here, but if the init_irq_node is the last object
   in the init state, we only need info about  init_irq_node_ptr, and not about
   init_irq_node_ptr + mask irq_node bits *)
lemma init_irq_ptrs_ineqs:
  "init_irq_node_ptr + (ucast (irq :: irq) << cte_level_bits) \<ge> init_irq_node_ptr"
  by (rule is_aligned_no_wrap'[OF is_aligned_init_irq_node_ptr irq_node_offset_less])

lemmas init_irq_ptrs_less_ineqs
   = init_irq_ptrs_ineqs(1)[THEN order_less_le_trans[rotated]]

lemmas init_irq_ptrs_all_ineqs[unfolded init_irq_node_ptr_def cte_level_bits_def]
   = init_irq_ptrs_ineqs(1)[THEN order_trans[rotated]]
     init_irq_ptrs_less_ineqs
     init_irq_ptrs_less_ineqs[THEN less_imp_neq]
     init_irq_ptrs_less_ineqs[THEN less_imp_neq, THEN not_sym]

lemma init_irq_ptrs_eq:
  "((ucast irq << cte_level_bits) = (ucast (irq' :: irq) << cte_level_bits :: machine_word))
   = (irq = irq')"
  by word_bitwise (clarsimp simp: cte_level_bits_def)

lemma pspace_aligned_init_A:
  "pspace_aligned init_A_st"
  apply (clarsimp simp: pspace_aligned_def state_defs wf_obj_bits [OF wf_empty_bits]
                        dom_if_Some cte_level_bits_def bit_simps kernel_elf_base_num
                        min_sched_context_bits_def)
  apply (safe intro!: aligned_add_aligned[OF _ is_aligned_shiftl_self order_refl],
           simp_all add: is_aligned_def word_bits_def)[1]
  done

lemma pspace_distinct_init_A:
  notes ineqs = kernel_elf_base_num
                init_irq_ptrs_all_ineqs[simplified kernel_elf_base_num mask_def, simplified]
  shows "pspace_distinct init_A_st"
  unfolding pspace_distinct_def
  apply (clarsimp simp: state_defs empty_cnode_bits cte_level_bits_def linorder_not_le
                  split del: if_split cong: if_cong)
  apply (clarsimp simp: ineqs split: if_split_asm)
        apply (simp add: bit_simps min_sched_context_bits_def ineqs split: if_splits)
       apply (simp add: bit_simps ineqs)
      apply (simp add: bit_simps ineqs min_sched_context_bits_def split: if_splits)
     apply (simp add: bit_simps ineqs)
    apply (simp add: bit_simps min_sched_context_bits_def ineqs)
   apply (simp add: bit_simps min_sched_context_bits_def ineqs)
  apply (cut_tac x="init_irq_node_ptr + (ucast irq << cte_level_bits)"
             and y="init_irq_node_ptr + (ucast irqa << cte_level_bits)"
             and sz=cte_level_bits in aligned_neq_into_no_overlap;
         simp add: init_irq_node_ptr_def kernel_elf_base_num cte_level_bits_def)
    apply (rule aligned_add_aligned[OF _ is_aligned_shiftl_self order_refl])
    apply (simp add: is_aligned_def)
   apply (rule aligned_add_aligned[OF _ is_aligned_shiftl_self order_refl])
   apply (simp add: is_aligned_def)
  apply (simp add: linorder_not_le)
  done

lemma caps_of_state_init_A_st_Null:
  "caps_of_state (init_A_st::'z::state_ext state) x
     = (if cte_at x (init_A_st::'z::state_ext state) then Some NullCap else None)"
  apply (subgoal_tac "\<not> cte_wp_at ((\<noteq>) NullCap) x init_A_st")
   apply (auto simp add: cte_wp_at_caps_of_state)[1]
  apply (clarsimp, erule cte_wp_atE)
   apply (auto simp add: state_defs tcb_cap_cases_def split: if_split_asm)
  done

lemma cte_wp_at_init_A_st_Null:
  "cte_wp_at P p init_A_st \<Longrightarrow> P cap.NullCap"
  apply (subst(asm) cte_wp_at_caps_of_state)
  apply (simp add:caps_of_state_init_A_st_Null split: if_splits)
  done

lemmas cte_wp_at_caps_of_state_eq
    = cte_wp_at_caps_of_state[where P="(=) cap" for cap]

lemma pspace_respects_device_region_init[simp]:
  "pspace_respects_device_region init_A_st"
   apply (clarsimp simp: pspace_respects_device_region_def state_defs init_machine_state_def
                         device_mem_def in_device_frame_def obj_at_def a_type_def)
   apply (rule ext)
   apply clarsimp
   done

lemma cap_refs_respects_device_region_init[simp]:
  "cap_refs_respects_device_region init_A_st"
   apply (clarsimp simp: cap_refs_respects_device_region_def)
   apply (frule cte_wp_at_caps_of_state[THEN iffD1])
   apply clarsimp
   apply (subst(asm) caps_of_state_init_A_st_Null)
   apply (clarsimp simp: cte_wp_at_caps_of_state cap_range_respects_device_region_def)
   done

lemma pool_for_asid_init_A_st[simp]:
  "pool_for_asid asid init_A_st = None"
  by (simp add: pool_for_asid_def state_defs)

lemma vspace_for_asid_init_A_st[simp]:
  "vspace_for_asid asid init_A_st = None"
  by (simp add: vspace_for_asid_def entry_for_asid_def obind_def)

lemma global_pt_init_A_st[simp]:
  "global_pt init_A_st = arm_global_pt_ptr"
  by (simp add: state_defs)

lemma is_alignedarm_global_pt_ptr[simp]:
  "is_aligned arm_global_pt_ptr (pt_bits VSRootPT_T)"
  by (simp add: arm_global_pt_ptr_def kernel_elf_base_num bit_simps is_aligned_def)

lemma ptes_of_init_A_st_global:
  "ptes_of init_A_st =
   (\<lambda>pt_t p. if pt_t = VSRootPT_T \<and> table_base VSRootPT_T p = arm_global_pt_ptr \<and>
             is_aligned p pte_bits then Some InvalidPTE else None)"
  by (rule ext)+ (auto simp: state_defs level_pte_of_def obind_def opt_map_def split: option.splits)

lemma pt_walk_init_A_st[simp]:
  "pt_walk max_pt_level level arm_global_pt_ptr vref (ptes_of init_A_st) =
   Some (max_pt_level, arm_global_pt_ptr)"
  apply (subst pt_walk.simps)
  apply (simp add: in_omonad ptes_of_init_A_st_global
                   table_base_pt_slot_offset[where level=max_pt_level, simplified]
                   is_aligned_pt_slot_offset_pte[where pt_t=VSRootPT_T])
  done

lemma kernel_window_init_st:
  "kernel_window init_A_st = kernel_window_range"
  by (auto simp: state_defs kernel_window_def kernel_window_range_def)

lemma kernel_elf_window_init_st:
  "kernel_elf_window init_A_st = kernel_elf_window_range"
  using kernel_window_range_elf_window_range_disjoint
  by (auto simp: state_defs kernel_elf_window_def kernel_window_range_def
                 kernel_elf_window_range_def)

lemma kheap_init_A_st:
  "kheap init_A_st = init_kheap"
  by (simp add: init_A_st_def)

lemma global_refs_init_A_st:
  "global_refs init_A_st = dom init_kheap"
  by (auto simp: global_refs_def state_defs split: if_split_asm)

lemma valid_global_vspace_mappings_init_A_st[simp]:
  "valid_global_vspace_mappings init_A_st"
  unfolding valid_global_vspace_mappings_def
  by simp

lemma valid_uses_init_A_st[simp]:
  "valid_uses_2 init_vspace_uses"
  unfolding valid_uses_2_def init_vspace_uses_def window_defs
            kernel_window_range_def[symmetric] kernel_elf_window_range_def[symmetric]
  using kernel_window_range_elf_window_range_disjoint
        kernel_window_ranges_not_kdev kernel_window_ranges_canonical
  apply (clarsimp simp: pptr_base_in_kernel_window_range)
  apply blast
  done

lemma valid_global_arch_objs_init_A_st[simp]:
  "valid_global_arch_objs init_A_st"
  by (simp add: valid_global_arch_objs_def state_defs level_defs obj_at_def)

lemma vspace_for_pool_init_A_st[simp]:
  "vspace_for_pool ap asid (asid_pools_of init_A_st) = None"
  by (clarsimp simp: vspace_for_pool_def obind_def in_opt_map_eq state_defs entry_for_pool_def
               split: option.splits)

lemma user_region_vs_lookup_target_init_A_st[simp]:
  "vref \<in> user_region \<Longrightarrow> vs_lookup_target bot_level asid vref init_A_st = None"
  by (clarsimp simp: vs_lookup_target_def obind_def vs_lookup_slot_def vs_lookup_table_def
               split: option.splits)

lemma valid_vs_lookup_init_A_st[simp]:
  "valid_vs_lookup init_A_st"
  by (clarsimp simp: valid_vs_lookup_def)

lemma valid_vspace_objs_init_A_st[simp]:
  "valid_vspace_objs init_A_st"
  by (clarsimp simp: valid_vspace_objs_def in_omonad vs_lookup_table_def)

lemmas init_elf_window_simps =
  kernel_elf_window_init_st kernel_elf_window_range_def kernel_elf_base_num kdev_base_num mask_def
  atLeastAtMost_subseteq_atLeastLessThan_iff

lemma idle_thread_in_kernel_elf_window_init_st:
  "mask_range idle_thread_ptr tcb_bits \<subseteq> kernel_elf_window init_A_st"
  by (simp add: init_elf_window_simps idle_thread_ptr_def)

lemma idle_sc_in_kernel_elf_window_init_st:
  "mask_range idle_sc_ptr min_sched_context_bits \<subseteq> kernel_elf_window init_A_st"
  by (simp add: init_elf_window_simps idle_sc_ptr_def min_sched_context_bits_def)

lemma global_pt_in_kernel_elf_window_init_st:
  "mask_range arm_global_pt_ptr (pt_bits VSRootPT_T) \<subseteq> kernel_elf_window init_A_st"
  by (simp add: init_elf_window_simps arm_global_pt_ptr_def bit_simps)

lemma irq_node_in_kernel_elf_window_init_st:
  "mask_range (init_irq_node_ptr + (ucast (irq::irq) << cte_level_bits)) cte_level_bits \<subseteq>
   kernel_elf_window init_A_st"
  apply (rule order_trans)
   apply (rule aligned_mask_range_offset_subset[OF is_aligned_init_irq_node_ptr
                                                   is_aligned_shiftl_self _
                                                   irq_node_offset_less])
   apply (simp add: irq_node_bits_def)
  apply (simp add: init_elf_window_simps init_irq_node_ptr_def irq_node_bits_num)
  done

lemma tcb_vcpu_init_arch_tcb_None[simp]:
  "tcb_vcpu init_arch_tcb = None"
  by (simp add: init_arch_tcb_def)

lemma tcb_cur_fpu_init_arch_tcb_False[simp]:
  "tcb_cur_fpu init_arch_tcb = False"
  by (simp add: init_arch_tcb_def)

lemma init_kheap_obj_addrs_kernel_elf_window:
  "init_kheap p = Some ko \<Longrightarrow> obj_addrs ko p \<subseteq> kernel_elf_window init_A_st"
  using idle_thread_in_kernel_elf_window_init_st idle_sc_in_kernel_elf_window_init_st
        global_pt_in_kernel_elf_window_init_st irq_node_in_kernel_elf_window_init_st
  by (fastforce simp: init_kheap_defs global_pt_obj_def add_mask_fold pt_bits_def
                simp del: atLeastAtMost_iff
                split: if_split_asm)

lemmas init_kheap_aligned =
  pspace_alignedD[OF _ pspace_aligned_init_A, unfolded kheap_init_A_st]

lemma dom_init_kheap_kernel_elf_window:
  "dom init_kheap \<subseteq> kernel_elf_window init_A_st"
  apply clarsimp
  apply (frule init_kheap_obj_addrs_kernel_elf_window)
  apply (drule init_kheap_aligned)
  apply (fastforce dest: is_aligned_no_overflow)
  done

lemma replies_with_sc_init_A_st:
  "replies_with_sc init_A_st = {}"
  by (clarsimp simp: state_defs replies_with_sc_def sc_at_pred_n_def obj_at_def
                     default_sched_context_def)

lemma starting_cur_thread_not_live:
  "\<lbrakk>tcb_bound_notification tcb = None; tcb_yield_to tcb = None;
    tcb_state tcb = Inactive \<or> tcb_state tcb = IdleThreadState;
    tcb_sched_context tcb = Some idle_sc_ptr; tcb_vcpu (tcb_arch tcb) = None;
    \<not> tcb_cur_fpu (tcb_arch tcb)\<rbrakk>
   \<Longrightarrow> live (TCB tcb) = False"
  by (clarsimp simp: live_def hyp_live_def arch_tcb_live_def)

lemma starting_cur_sc_not_live:
  "\<lbrakk>sc_yield_from sc = None; sc_ntfn sc = None; sc_replies sc = []; sc_tcb sc = Some idle_thread_ptr\<rbrakk>
   \<Longrightarrow> live_sc sc = False"
  by (clarsimp simp: live_sc_def)

lemma init_kheap_global_pt:
  "init_kheap arm_global_pt_ptr = Some (ArchObj global_pt_obj)"
  by (simp add: init_kheap_def init_arch_kheap_def)

lemma arm_global_pt_ptr_kernel_elf_window:
  "arm_global_pt_ptr \<in> kernel_elf_window_range"
  using dom_init_kheap_kernel_elf_window init_kheap_global_pt
  by (auto simp: kernel_elf_window_init_st)

lemma pspace_in_kernel_window_init_A_st:
  "pspace_in_kernel_window init_A_st"
  unfolding pspace_in_kernel_window_def global_refs_init_A_st
  using dom_init_kheap_kernel_elf_window
  by (fastforce simp: kheap_init_A_st dest: init_kheap_obj_addrs_kernel_elf_window)

(* interface lemma *)
lemma ct_idle_init_A_st:
  "ct_idle init_A_st"
  unfolding init_A_st_def ct_in_state_def
  by (clarsimp simp: pred_tcb_at_def obj_at_def state_defs)

(* interface lemma *)
lemma invs_A:
  "invs init_A_st"
  supply is_aligned_def[THEN iffD2, simp]
  supply image_cong_simp [cong del]
  supply kernel_elf_base_num[simp]
  apply (simp add: invs_def)
  apply (rule conjI)
   prefer 2
   apply (simp add: cur_tcb_def cur_sc_tcb_def sc_tcb_sc_at_def state_defs obj_at_def)
  apply (simp add: valid_state_def)
  apply (rule conjI)
   apply (simp add: valid_pspace_def)
   apply (rule conjI)
    apply (clarsimp simp: valid_objs_def state_defs
                          valid_obj_def valid_vm_rights_def vm_kernel_only_def
                          dom_if_Some cte_level_bits_def
                          valid_sched_context_def default_sched_context_def obj_at_def
                          valid_sched_context_size_def min_sched_context_bits_def
                          untyped_max_bits_def  wellformed_pte_def valid_pt_range_def)
    apply (rule conjI)
     apply (clarsimp simp: valid_tcb_def tcb_cap_cases_def is_sc_obj_def
                           valid_sched_context_size_def min_sched_context_bits_def
                           untyped_max_bits_def
                           valid_cap_def obj_at_def valid_tcb_state_def valid_arch_tcb_def
                           cap_aligned_def word_bits_def valid_ipc_buffer_cap_simps)+
    apply (clarsimp simp: valid_cs_def word_bits_def cte_level_bits_def
                          init_irq_ptrs_all_ineqs valid_tcb_def
                   split: if_split_asm)
   apply (simp add: pspace_aligned_init_A pspace_distinct_init_A)
   apply (rule conjI)
    apply (clarsimp simp: if_live_then_nonz_cap_def obj_at_def state_defs)
    apply (rule conjI)
     apply (rule impI)
     apply (erule exE)
     apply (rule conjI)
      apply (rule impI)
      apply (subgoal_tac "init_irq_node_ptr + (UCAST(irq_len \<rightarrow> machine_word_len) irq << cte_level_bits) \<noteq> ptr")
       apply (clarsimp simp: init_irq_node_ptr_def cte_level_bits_def pptr_base_def)
      apply (simp only: cte_level_bits_def init_irq_node_ptr_def)
      apply (rule init_irq_ptrs_all_ineqs(4))
      apply (clarsimp simp: pptr_base_def)
     apply (rule impI)
     apply (rule conjI)
      apply (rule impI)
      apply (subgoal_tac "init_irq_node_ptr + (UCAST(irq_len \<rightarrow> machine_word_len) irq << cte_level_bits) \<noteq> ptr")
       apply (clarsimp simp: init_irq_node_ptr_def cte_level_bits_def pptr_base_def)
      apply (simp only: cte_level_bits_def init_irq_node_ptr_def)
      apply (rule init_irq_ptrs_all_ineqs(4))
      apply (clarsimp simp: pptr_base_def)
     apply (rule impI)
     apply (rule conjI)
      apply (rule impI)
      apply (subgoal_tac "init_irq_node_ptr + (UCAST(irq_len \<rightarrow> machine_word_len) irq << cte_level_bits) \<noteq> ptr")
       apply (clarsimp simp: init_irq_node_ptr_def cte_level_bits_def pptr_base_def)
      apply (simp only: cte_level_bits_def init_irq_node_ptr_def)
      apply (rule init_irq_ptrs_all_ineqs(4))
      apply (clarsimp simp: pptr_base_def)
     apply (rule impI)
      apply (rule impI)
      apply (subgoal_tac "init_irq_node_ptr + (UCAST(irq_len \<rightarrow> machine_word_len) irq << cte_level_bits) \<noteq> ptr")
       apply (clarsimp simp: init_irq_node_ptr_def cte_level_bits_def pptr_base_def)
      apply (simp only: cte_level_bits_def init_irq_node_ptr_def)
      apply (rule init_irq_ptrs_all_ineqs(4))
      apply (clarsimp simp: idle_sc_ptr_def pptr_base_def)
     apply (clarsimp simp: live_def)
    apply (rule impI, rule conjI)+
     apply (clarsimp simp: idle_sc_ptr_def starting_cur_thread_not_live starting_cur_sc_not_live)
    apply (clarsimp simp: live_def hyp_live_def arch_live_def default_sched_context_def
                          starting_cur_sc_not_live[simplified idle_thread_ptr_def])
   apply (rule conjI)
   apply (clarsimp simp: zombies_final_def cte_wp_at_cases state_defs ex_nonz_cap_to_def
                         tcb_cap_cases_def is_zombie_def)
   apply (rule conjI)
    apply (clarsimp simp: valid_replies_2_def replies_with_sc_init_A_st)
   apply (rule conjI)
    apply (clarsimp simp: fault_tcbs_valid_states_def pred_tcb_at_def obj_at_def
                          init_A_st_def init_kheap_defs)
   apply (rule conjI)
    apply (clarsimp simp: sym_refs_def state_refs_of_def state_defs default_sched_context_def)
   apply (clarsimp simp: sym_refs_def state_hyp_refs_of_def state_defs default_sched_context_def)
  apply (rule conjI)
   apply (clarsimp simp: valid_mdb_def valid_arch_mdb_def init_cdt_def no_mloop_def
                         mdb_cte_at_def untyped_mdb_def caps_of_state_init_A_st_Null
                         untyped_inc_def ut_revocable_def
                         irq_revocable_def descendants_inc_def)
  apply (rule conjI)
   apply (simp add: valid_ioc_def init_A_st_def init_ioc_def cte_wp_at_cases2)
   apply (intro allI impI, elim exE conjE)
   apply (case_tac obj, simp_all add: cap_of_def)
   apply (clarsimp simp: init_kheap_defs split: if_split_asm)
  apply (rule conjI)
   apply (clarsimp simp: valid_idle_def pred_tcb_at_def obj_at_def state_defs
                         default_sched_context_def valid_arch_idle_def)
  apply (rule conjI)
   apply (clarsimp simp: only_idle_def pred_tcb_at_def obj_at_def state_defs)
  apply (rule conjI)
   apply (clarsimp simp: if_unsafe_then_cap_def caps_of_state_init_A_st_Null)
  apply (rule conjI)
   apply (clarsimp simp: valid_global_refs_def valid_refs_def[unfolded cte_wp_at_caps_of_state]
                         caps_of_state_init_A_st_Null)
  apply (rule conjI)
   apply (clarsimp simp: valid_arch_state_def)
   apply (rule conjI)
    apply (clarsimp simp: valid_asid_table_def state_defs asid_entry_def)
   apply (simp add: valid_arch_state_def vmid_inv_def valid_vmid_table_def
                    valid_global_tables_2_def valid_numlistregs_def cur_vcpu_2_def is_inv_def
                    state_defs obj_at_def a_type_def word_bits_def obind_def empty_pt_def)
  apply (rule conjI, clarsimp simp: valid_cur_fpu_def is_tcb_cur_fpu_def obj_at_def state_defs)
  apply (rule conjI)
   apply (clarsimp simp: valid_irq_node_def obj_at_def state_defs
                         is_cap_table_def wf_empty_bits
                         init_irq_ptrs_all_ineqs cte_level_bits_def
                         init_irq_ptrs_eq[unfolded cte_level_bits_def])
   apply (intro conjI)
    apply (rule inj_onI)
    apply (simp add: init_irq_ptrs_eq[unfolded cte_level_bits_def])
   apply (intro conjI impI allI; word_bitwise)
  apply (simp add: valid_irq_handlers_def caps_of_state_init_A_st_Null
                   ran_def cong: rev_conj_cong)
  apply (rule conjI)
   apply (clarsimp simp: valid_irq_states_def state_defs init_machine_state_def
                         valid_irq_masks_def init_irq_masks_def)
  apply (rule conjI)
   apply (clarsimp simp: valid_machine_state_def state_defs
                         init_machine_state_def init_underlying_memory_def)
  apply (rule conjI)
   apply (clarsimp simp: valid_arch_caps_def valid_asid_pool_caps_def unique_table_caps_def
                         caps_of_state_init_A_st_Null valid_table_caps_def unique_table_refs_def)
   apply (clarsimp simp: state_defs)
  apply (clarsimp simp: valid_global_objs_def valid_kernel_mappings_def)
  apply (rule conjI)
   apply (clarsimp simp: equal_kernel_mappings_def)
  apply (rule conjI)
   apply (clarsimp simp: valid_asid_map_def entry_for_asid_def init_A_st_def init_arch_state_def
                         obind_def pool_for_asid_def)
  apply (simp add: pspace_in_kernel_window_init_A_st cap_refs_in_kernel_window_def
                   caps_of_state_init_A_st_Null valid_refs_def[unfolded cte_wp_at_caps_of_state])
  done


lemma valid_machine_time_init_A_st:
  "valid_machine_time init_A_st"
  by (simp add: init_A_st_simps valid_machine_time_def init_machine_state_def)


(* Lemmas used in Refine *)

lemma init_arch_kheap_ArchObj:
  "init_arch_kheap p = Some ko \<Longrightarrow> is_ArchObj ko"
  by (auto simp: init_arch_kheap_def split: if_split_asm)

lemma init_kheap_0:
  "init_kheap 0 = None"
  apply (clarsimp simp: init_kheap_defs idle_thread_ptr_def idle_sc_ptr_def arm_global_pt_ptr_def
                        kernel_elf_base_num)
  apply (rename_tac irq)
  apply (cut_tac irq=irq in init_irq_ptrs_ineqs)
  apply (simp add: init_irq_node_ptr_def kernel_elf_base_num)
  done

end

end
