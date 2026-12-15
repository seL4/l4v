(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

theory ArchInit_R
imports
  Init_R
begin

section \<open>Kernel data\<close>

context Arch begin arch_global_naming

(* The table of allocated IO ports is a global object in C that has no object in ksPSpace.
   It is at a fixed address here so that it can be part of the kernel data region of the
   example state. *)
definition init_ioport_table_ptr :: obj_ref where
  "init_ioport_table_ptr = kernel_base + 0x8000"

(* Size of the IO port table. 2^16 bits, with 8=2^3 bits per entry. *)
definition init_ioport_table_bits :: nat where
  "init_ioport_table_bits \<equiv> 16 - 3"

(* Memory of the global objects the formalisation cares about *)
definition init_global_refs' :: "obj_ref set" where
  "init_global_refs' \<equiv>
     mask_range idle_thread_ptr tcbBlockSizeBits \<union>
     mask_range init_global_pml4 pml4Bits \<union>
     mask_range init_global_pdpt pdptBits \<union> mask_range init_global_pd pdBits \<union>
     mask_range init_irq_node_ptr (LENGTH(irq_len) + cteSizeBits) \<union>
     mask_range init_ioport_table_ptr init_ioport_table_bits"

(* Memory for the global variables of the C kernel. These have no counterpart in the design spec.
   The region is outside the range for user objects below. *)
definition init_kernel_globals_ptr :: obj_ref where
  "init_kernel_globals_ptr = pptr_base + 0x100000000"

definition init_kernel_globals_bits :: nat where
  "init_kernel_globals_bits \<equiv> 30"

(* Example init state range of memory for user objects. Must not include the global objects. *)
definition init_user_obj_range' :: "obj_ref set" where
  "init_user_obj_range' \<equiv>
     {pptr_base ..< pptr_base + (1 << pdpt_shift_bits)} - init_global_refs'"

lemma init_kernel_globals_user_obj_range':
  "mask_range init_kernel_globals_ptr init_kernel_globals_bits \<inter> init_user_obj_range' = {}"
  apply (clarsimp simp: init_user_obj_range'_def init_kernel_globals_ptr_def
                        init_kernel_globals_bits_def pptr_base_def pptrBase_def pdpt_shift_bits_def
                        bit_simps
                        mask_def disjoint_iff)
  apply unat_arith
  done

end (* Arch *)

(* Avoid fully defining kernel_data_refs here, because the C level has additional requirements.
   Instead, provide only the necessary conditions via "specification", using the definitions above
   as witnesses. *)
qualify X64 (in Arch)

specification (X64.kernel_data_refs)
  init_global_refs'_kernel_data_refs:
    "X64.init_global_refs' \<subseteq> X64.kernel_data_refs"
  kernel_data_refs_init_user_obj_range':
    "X64.kernel_data_refs \<inter> X64.init_user_obj_range' = {}"
  init_kernel_globals_kernel_data_refs:
    "mask_range X64.init_kernel_globals_ptr X64.init_kernel_globals_bits
     \<subseteq> X64.kernel_data_refs"
  using X64.init_kernel_globals_user_obj_range'
  by (intro exI[of _ "X64.init_global_refs' \<union>
                      mask_range X64.init_kernel_globals_ptr
                                 X64.init_kernel_globals_bits"])
     (auto simp: X64.init_user_obj_range'_def)

end_qualify

context Arch begin arch_global_naming

lemma kernel_data_refs_disj_init_user_obj_range':
  "S \<subseteq> init_user_obj_range' \<Longrightarrow> kernel_data_refs \<inter> S = {}"
  using kernel_data_refs_init_user_obj_range'
  by blast

end


section \<open>Initial state\<close>

context Arch begin arch_global_naming

(* The state relation already defines these as relation, but we need functions below. *)
definition init_pml4e_to_H :: "X64_A.pml4e \<Rightarrow> pml4e" where
  "init_pml4e_to_H pml4e \<equiv>
     case pml4e of
         X64_A.InvalidPML4E \<Rightarrow> InvalidPML4E
       | X64_A.PDPointerTablePML4E ptr attrs rights \<Rightarrow>
           PDPointerTablePML4E ptr (Accessed \<in> attrs) (CacheDisabled \<in> attrs)
                               (WriteThrough \<in> attrs) (ExecuteDisable \<in> attrs)
                               (vmrights_map rights)"

definition init_pdpte_to_H :: "X64_A.pdpte \<Rightarrow> pdpte" where
  "init_pdpte_to_H pdpte \<equiv>
     case pdpte of
         X64_A.InvalidPDPTE \<Rightarrow> InvalidPDPTE
       | X64_A.PageDirectoryPDPTE ptr attrs rights \<Rightarrow>
           PageDirectoryPDPTE ptr (Accessed \<in> attrs) (CacheDisabled \<in> attrs)
                              (WriteThrough \<in> attrs) (ExecuteDisable \<in> attrs)
                              (vmrights_map rights)
       | X64_A.HugePagePDPTE ptr attrs rights \<Rightarrow>
           HugePagePDPTE ptr (Global \<in> attrs) (PAT \<in> attrs) (Dirty \<in> attrs)
                         (PTAttr Accessed \<in> attrs) (PTAttr CacheDisabled \<in> attrs)
                         (PTAttr WriteThrough \<in> attrs) (PTAttr ExecuteDisable \<in> attrs)
                         (vmrights_map rights)"

definition init_pde_to_H :: "X64_A.pde \<Rightarrow> pde" where
  "init_pde_to_H pde \<equiv>
     case pde of
         X64_A.InvalidPDE \<Rightarrow> InvalidPDE
       | X64_A.PageTablePDE ptr attrs rights \<Rightarrow>
           PageTablePDE ptr (Accessed \<in> attrs) (CacheDisabled \<in> attrs)
                        (WriteThrough \<in> attrs) (ExecuteDisable \<in> attrs)
                        (vmrights_map rights)
       | X64_A.LargePagePDE ptr attrs rights \<Rightarrow>
           LargePagePDE ptr (Global \<in> attrs) (PAT \<in> attrs) (Dirty \<in> attrs)
                        (PTAttr Accessed \<in> attrs) (PTAttr CacheDisabled \<in> attrs)
                        (PTAttr WriteThrough \<in> attrs) (PTAttr ExecuteDisable \<in> attrs)
                        (vmrights_map rights)"

definition init_table_slot :: "obj_ref \<Rightarrow> pt_index \<Rightarrow> obj_ref" where
  "init_table_slot base idx \<equiv> base + (ucast idx << word_size_bits)"

definition init_table_objs_H ::
  "obj_ref \<Rightarrow> (pt_index \<Rightarrow> arch_kernel_object) \<Rightarrow> obj_ref \<rightharpoonup> kernel_object"
  where
  "init_table_objs_H base entry \<equiv>
     \<lambda>p. if p \<in> range (init_table_slot base)
         then Some (KOArch (entry (inv (init_table_slot base) p)))
         else None"

definition init_arch_objs_H :: "obj_ref \<rightharpoonup> kernel_object" where
  "init_arch_objs_H \<equiv>
     init_table_objs_H init_global_pml4 (KOPML4E \<circ> init_pml4e_to_H \<circ> global_pml4) ++
     init_table_objs_H init_global_pdpt (KOPDPTE \<circ> init_pdpte_to_H \<circ> global_pdpt) ++
     init_table_objs_H init_global_pd (KOPDE \<circ> init_pde_to_H \<circ> global_pd)"

definition init_user_pages_H :: "obj_ref \<rightharpoonup> vmpage_size" where
  "init_user_pages_H \<equiv> Map.empty"

definition init_arch_tcb_H :: arch_tcb where
  "init_arch_tcb_H \<equiv> atcbContextSet empty_context newArchTCB"

definition init_arch_state_H :: Arch.kernel_state where
  "init_arch_state_H \<equiv>
     X64KernelState
       Map.empty                                \<comment> \<open>x64KSASIDTable\<close>
       init_global_pml4                         \<comment> \<open>x64KSSKIMPML4\<close>
       [init_global_pdpt]                       \<comment> \<open>x64KSSKIMPDPTs\<close>
       [init_global_pd]                         \<comment> \<open>x64KSSKIMPDs\<close>
       []                                       \<comment> \<open>x64KSSKIMPTs\<close>
       (CR3 0 0)                                \<comment> \<open>x64KSCurrentUserCR3\<close>
       (x64_kernel_vspace init_arch_state)      \<comment> \<open>x64KSKernelVSpace\<close>
       (x64_allocated_io_ports init_arch_state) \<comment> \<open>x64KSAllocatedIOPorts\<close>
       (x64_num_ioapics init_arch_state)        \<comment> \<open>x64KSNumIOAPICs\<close>
       (x64_ioapic_nirqs init_arch_state)       \<comment> \<open>x64KSIOAPICnIRQs\<close>
       (K X64IRQFree)                           \<comment> \<open>x64KSIRQState\<close>
       None                                     \<comment> \<open>x64KSCurFPUOwner\<close>"

end (* Arch *)

interpretation Init_R?: Init_R X64.init_arch_objs_H X64.init_user_pages_H
                               X64.init_arch_tcb_H X64.init_arch_state_H .

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Init_R_2 locale *)

context
  notes [simp del] = global_pml4_def global_pdpt_def global_pd_def
begin

lemmas [Arch_assms] = init_arch_kheap_ArchObj init_kheap_0

lemma init_irq_node_ptr_aligned[Arch_assms]:
  "is_aligned init_irq_node_ptr (size (0::irq) + cteSizeBits)"
  using is_aligned_init_irq_node_ptr
  by (simp add: cteSizeBits_cte_level_bits word_size add.commute)

lemma init_global_tables_aligned:
  "is_aligned init_global_pml4 table_size"
  "is_aligned init_global_pdpt table_size"
  "is_aligned init_global_pd table_size"
  using init_kheap_global_tables[THEN init_kheap_aligned]
  by (simp_all add: pml4_bits_def pdpt_bits_def pd_bits_def)

lemma init_table_slot_range:
  "is_aligned base table_size \<Longrightarrow> init_table_slot base idx \<in> mask_range base table_size"
  unfolding init_table_slot_def
  using ucast_shiftl_le_mask[where x=idx and n=word_size_bits]
  by (intro is_aligned_add_mask_range)
     (simp_all add: bit_simps)

lemma init_table_slot_base:
  "is_aligned base table_size \<Longrightarrow> init_table_slot base idx && ~~ mask table_size = base"
  by (simp only: mask_in_range add_mask_fold init_table_slot_range)

lemma init_table_slot_neq:
  "\<lbrakk> is_aligned base table_size; is_aligned base' table_size; base \<noteq> base' \<rbrakk>
   \<Longrightarrow> init_table_slot base idx \<noteq> init_table_slot base' idx'"
  using init_table_slot_base[of base idx] init_table_slot_base[of base' idx']
  by auto

lemma inj_init_table_slot:
  "inj (init_table_slot base)"
  unfolding inj_def init_table_slot_def
  by (clarsimp simp: bit_simps)
     word_bitwise

lemma init_table_objs_H_slot:
  "init_table_objs_H base entry (init_table_slot base idx) = Some (KOArch (entry idx))"
  by (simp add: init_table_objs_H_def inj_init_table_slot)

lemma init_table_objs_H_other_slot:
  "\<lbrakk> is_aligned base table_size; is_aligned base' table_size; base \<noteq> base' \<rbrakk>
   \<Longrightarrow> init_table_objs_H base entry (init_table_slot base' idx) = None"
  by (auto simp: init_table_objs_H_def dest: init_table_slot_neq[THEN not_sym])

lemma dom_init_table_objs_H:
  "dom (init_table_objs_H base entry) = range (init_table_slot base)"
  by (auto simp: init_table_objs_H_def split: if_splits)

lemma init_arch_objs_H_slots:
  "init_arch_objs_H (init_table_slot init_global_pml4 idx) =
   Some (KOArch (KOPML4E (init_pml4e_to_H (global_pml4 idx))))"
  "init_arch_objs_H (init_table_slot init_global_pdpt idx) =
   Some (KOArch (KOPDPTE (init_pdpte_to_H (global_pdpt idx))))"
  "init_arch_objs_H (init_table_slot init_global_pd idx) =
   Some (KOArch (KOPDE (init_pde_to_H (global_pd idx))))"
  by (simp_all add: init_arch_objs_H_def map_add_def init_table_objs_H_slot
                    init_table_objs_H_other_slot init_global_tables_aligned
                    init_global_tables_distinct init_global_tables_distinct[symmetric])

lemma dom_init_arch_objs_H:
  "dom init_arch_objs_H =
   range (init_table_slot init_global_pml4) \<union> range (init_table_slot init_global_pdpt) \<union>
   range (init_table_slot init_global_pd)"
  by (auto simp: init_arch_objs_H_def dom_init_table_objs_H)

lemma init_table_entry_relations:
  "pml4e_relation idx (ArchObj (PageMapL4 pm)) (KOArch (KOPML4E (init_pml4e_to_H (pm idx))))"
  "pdpte_relation idx (ArchObj (PDPointerTable pdpt))
                  (KOArch (KOPDPTE (init_pdpte_to_H (pdpt idx))))"
  "pde_relation idx (ArchObj (PageDirectory pd)) (KOArch (KOPDE (init_pde_to_H (pd idx))))"
  by (auto simp: pml4e_relation_def pdpte_relation_def pde_relation_def init_pml4e_to_H_def
                 init_pdpte_to_H_def init_pde_to_H_def
           split: X64_A.pml4e.splits X64_A.pdpte.splits X64_A.pde.splits)

lemma init_table_cuts:
  "obj_relation_cuts (ArchObj (PageMapL4 pm)) p =
   (\<lambda>idx. (init_table_slot p idx, pml4e_relation idx)) ` UNIV"
  "obj_relation_cuts (ArchObj (PDPointerTable pdpt)) p =
   (\<lambda>idx. (init_table_slot p idx, pdpte_relation idx)) ` UNIV"
  "obj_relation_cuts (ArchObj (PageDirectory pd)) p =
   (\<lambda>idx. (init_table_slot p idx, pde_relation idx)) ` UNIV"
  by (simp_all add: init_table_slot_def)

lemma init_arch_pspace_relation[Arch_assms]:
  "pspace_relation init_arch_kheap init_arch_objs_H"
  by (auto simp: init_arch_kheap_def pspace_relation_def pspace_dom_def dom_init_arch_objs_H
                 init_table_cuts init_arch_objs_H_slots init_table_entry_relations image_image
                 init_global_tables_distinct
           simp del: obj_relation_cuts.simps)

lemma init_arch_objs_H_type[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> (\<exists>ako. ko = KOArch ako) \<or> ko = KOUserData"
  by (auto simp: init_arch_objs_H_def init_table_objs_H_def map_add_Some_iff split: if_split_asm)

lemma init_arch_tcb_relation[Arch_assms]:
  "arch_tcb_relation init_arch_tcb init_arch_tcb_H"
  by (simp add: arch_tcb_relation_def init_arch_tcb_H_def atcbContextSet_def init_arch_tcb_def)

lemma init_arch_state_relation[Arch_assms]:
  "(init_arch_state, init_arch_state_H) \<in> arch_state_relation (aobjs_of' init_H_st)"
  by (simp add: arch_state_relation_def init_arch_state_def init_arch_state_H_def
                cr3_relation_def x64_irq_relation_def comp_def)

end

lemmas Init_R_2_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

interpretation Init_R_2?: Init_R_2 X64.init_arch_objs_H X64.init_user_pages_H
                                   X64.init_arch_tcb_H X64.init_arch_state_H
proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; (fact X64.Init_R_2_assms)?)?)
qed

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Init_R_3 locale *)

context
  notes [simp del] = global_pml4_def global_pdpt_def global_pd_def
begin

lemma init_global_pml4e_pdpte_valid:
  "valid_pml4e' (init_pml4e_to_H (global_pml4 idx))"
  "valid_pdpte' (init_pdpte_to_H (global_pdpt idx))"
  using ucast_shiftl_le_mask[where x=idx and n=pdpt_shift_bits and 'b=machine_word_len]
        init_global_tables_aligned
  by (simp_all add: global_pml4_def global_pdpt_def init_pml4e_to_H_def init_pdpte_to_H_def
                    valid_mapping'_def is_aligned_addrFromPPtr_n is_aligned_shift
                    ptrFromPAddr_pml4_shift_neq_0 bit_simps)

lemma init_global_pde_valid:
  "valid_pde' (init_pde_to_H (global_pd idx))"
  apply (simp add: global_pd_def init_pde_to_H_def valid_mapping'_def is_aligned_shift bit_simps)
  apply (rule ptrFromPAddr_pml4_shift_neq_0)
  apply (simp add: bit_simps mask_def)
  apply word_bitwise
  done

lemma init_arch_objs_H_valid[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> valid_obj' ko init_H_st"
  by (auto simp: init_arch_objs_H_def init_table_objs_H_def map_add_Some_iff valid_obj'_def
                 init_global_pml4e_pdpte_valid init_global_pde_valid
           split: if_split_asm)

lemma init_arch_objs_H_not_live[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> \<not> live' ko"
  by (auto simp: init_arch_objs_H_def init_table_objs_H_def map_add_Some_iff live'_def
                 arch_live'_def hyp_live'_def
           split: if_split_asm)

lemma init_arch_objs_H_hyp_refs[Arch_assms]:
  "init_arch_objs_H p = Some ko \<Longrightarrow> hyp_refs_of' ko = {}"
  by (auto simp: init_arch_objs_H_def init_table_objs_H_def map_add_Some_iff split: if_split_asm)

lemma init_arch_tcb_H_valid[Arch_assms]:
  "valid_arch_tcb' init_arch_tcb_H init_H_st"
  by (simp add: valid_arch_tcb'_def)

lemma init_idle_tcb_H_not_hyp_live[Arch_assms]:
  "\<not> hyp_live' (KOTCB init_idle_tcb_H)"
  by (simp add: hyp_live'_def)

lemma init_arch_tcb_H_hyp_refs[Arch_assms]:
  "tcb_hyp_refs' init_arch_tcb_H = {}"
  by (simp add: tcb_hyp_refs'_def)

lemma init_table_slot_ucast:
  "y < 2 ^ ptTranslationBits \<Longrightarrow> base + (y << word_size_bits) = init_table_slot base (ucast y)"
  by (simp add: init_table_slot_def ucast_ucast_mask less_mask_eq bit_simps)

lemma init_global_tables_at':
  "page_map_l4_at' init_global_pml4 init_H_st"
  "pd_pointer_table_at' init_global_pdpt init_H_st"
  "page_directory_at' init_global_pd init_H_st"
  using init_arch_objs_H_slots[THEN init_pspace_H_arch, THEN init_ko_wp_at'I]
        init_global_tables_aligned
  by (simp_all add: vspace_table_at'_defs typ_at'_def init_table_slot_ucast pml4_bits_def
                    pdpt_bits_def pd_bits_def)

lemma init_arch_state_H_simps[simp]:
  "x64KSASIDTable init_arch_state_H = Map.empty"
  "x64KSSKIMPML4 init_arch_state_H = init_global_pml4"
  "x64KSSKIMPDPTs init_arch_state_H = [init_global_pdpt]"
  "x64KSSKIMPDs init_arch_state_H = [init_global_pd]"
  "x64KSSKIMPTs init_arch_state_H = []"
  "x64KSCurrentUserCR3 init_arch_state_H = CR3 0 0"
  "x64KSKernelVSpace init_arch_state_H = x64_kernel_vspace init_arch_state"
  "x64KSAllocatedIOPorts init_arch_state_H = x64_allocated_io_ports init_arch_state"
  "x64KSNumIOAPICs init_arch_state_H = x64_num_ioapics init_arch_state"
  "x64KSIOAPICnIRQs init_arch_state_H = x64_ioapic_nirqs init_arch_state"
  "x64KSIRQState init_arch_state_H = K X64IRQFree"
  "x64KSCurFPUOwner init_arch_state_H = None"
  by (simp_all add: init_arch_state_H_def)

(* In the form that init_arch_state_H_simps produces for valid_ioapic init_H_st *)
lemma init_valid_ioapic:
  "valid_ioapic_2 (x64_num_ioapics init_arch_state) (x64_ioapic_nirqs init_arch_state)"
  using maxNumIOAPIC_not_zero
  by (auto simp: valid_ioapic_def init_arch_state_def ioapicIRQLines_def word_gt_0)

lemma init_valid_arch_state'[Arch_assms]:
  "valid_arch_state' init_H_st"
  by (simp add: valid_arch_state'_def init_global_tables_at' init_valid_ioapic
                valid_asid_table'_def valid_global_pts'_def valid_global_pds'_def
                valid_global_pdpts'_def valid_x64_irq_state'_def asid_wf_0)

(* Cross over from abstract init state: all objects of the initial state are in the kernel
   window. *)
lemma init_pspace_H_pptr_base:
  "init_pspace_H p = Some ko' \<Longrightarrow> pptr_base \<le> p"
  apply (drule pspace_relation_mask_range[OF init_pspace_relation, rotated])
   apply (erule init_kheap_aligned)
  apply (insert invs_pspace_in_kernel_window[OF invs_A])
  apply (clarsimp simp: pspace_in_kernel_window_def init_A_st_simps init_arch_state_def
                        add_mask_fold)
  apply (fastforce split: if_split_asm)
  done

lemma init_pspace_canonical'[Arch_assms]:
  "pspace_canonical' init_H_st"
  by (auto simp: pspace_canonical'_def ksPSpace_init_H_st
           dest!: init_pspace_H_pptr_base
           intro: above_pptr_base_canonical)

lemma init_pspace_in_kernel_mappings'[Arch_assms]:
  "pspace_in_kernel_mappings' init_H_st"
  by (auto simp: pspace_in_kernel_mappings'_def kernel_mappings_def ksPSpace_init_H_st
           dest!: init_pspace_H_pptr_base)

lemma init_H_st_global_refs'[Arch_assms]:
  "global_refs' init_H_st \<subseteq> kernel_data_refs"
  apply (rule order_trans[OF _ init_global_refs'_kernel_data_refs])
  apply (insert init_idle_thread_range init_irq_node_slot_range
                init_global_tables_aligned[THEN table_refs'_mask_range])
  apply (simp add: global_refs'_def init_global_refs'_def word_size bit_simps shiftl_t2n
                   cteSizeBits_def
              del: atLeastAtMost_iff)
  apply blast
  done

lemma init_underlying_memory[Arch_assms]:
  "underlying_memory init_machine_state p = 0"
  by (simp add: init_machine_state_def init_underlying_memory_def)

lemma init_H_st_vs_valid_duplicates'[Arch_assms]:
  "vs_valid_duplicates' (ksPSpace init_H_st)"
  by simp

end

lemma init_ghost_relation[Arch_assms]:
  "ghost_relation_wrapper_2 init_kheap init_user_pages_H init_cnodes_H init_arch_state_H"
  unfolding ghost_relation_wrapper_def ghost_relation_def init_user_pages_H_def init_cnodes_H_def
  by (auto simp: init_kheap_irq_node cteSizeBits_cte_level_bits well_formed_cnode_n_def
                 empty_cnode_def dom_def init_arch_kheap_def
           dest!: init_kheap_cases
           split: if_split_asm)

lemmas Init_R_3_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

interpretation Init_R_3?: Init_R_3 X64.init_arch_objs_H X64.init_user_pages_H
                                   X64.init_arch_tcb_H X64.init_arch_state_H
proof goal_cases
  case 1 show ?case by (intro_locales; (unfold_locales; (fact X64.Init_R_3_assms)?)?)
qed

section \<open>Further facts about the example state\<close>

(* For use in the C-level example state proofs. *)

context Arch begin arch_global_naming

lemma init_arch_objs_H_cases:
  "init_arch_objs_H p = Some ko \<Longrightarrow>
   (\<exists>idx. p = init_table_slot init_global_pml4 idx \<and>
          ko = KOArch (KOPML4E (init_pml4e_to_H (global_pml4 idx)))) \<or>
   (\<exists>idx. p = init_table_slot init_global_pdpt idx \<and>
          ko = KOArch (KOPDPTE (init_pdpte_to_H (global_pdpt idx)))) \<or>
   (\<exists>idx. p = init_table_slot init_global_pd idx \<and>
          ko = KOArch (KOPDE (init_pde_to_H (global_pd idx))))"
  apply (prop_tac "p \<in> dom init_arch_objs_H", fastforce)
  apply (simp only: dom_init_arch_objs_H)
  apply (elim UnE rangeE;
         fastforce simp: init_arch_objs_H_slots
                   simp del: global_pml4_def global_pdpt_def global_pd_def)
  done

lemma init_pspace_H_obj_cases:
  "init_pspace_H p = Some ko \<Longrightarrow>
   ko = KOCTE makeObject \<or> ko = KOTCB init_idle_tcb_H \<or> (\<exists>pml4e. ko = KOArch (KOPML4E pml4e)) \<or>
   (\<exists>pdpte. ko = KOArch (KOPDPTE pdpte)) \<or> (\<exists>pde. ko = KOArch (KOPDE pde))"
  by (auto dest!: init_pspace_H_cases init_arch_objs_H_cases)

lemma init_pspace_H_arch_iff:
  "(init_pspace_H p = Some (KOArch ako)) = (init_arch_objs_H p = Some (KOArch ako))"
  by (auto dest!: init_pspace_H_cases simp: init_pspace_H_arch)

lemma init_table_slot_of_nat:
  "k < 2 ^ ptTranslationBits \<Longrightarrow>
   init_table_slot base (of_nat k) = base + of_nat k * 2 ^ word_size_bits"
  by (simp add: init_table_slot_def word_size_bits_def ptTranslationBits_def shiftl_t2n
                ucast_of_nat_small mult.commute)

lemma range_init_table_slot:
  "range (init_table_slot base) =
   (\<lambda>k. base + of_nat k * 2 ^ word_size_bits) ` {k. k < 2 ^ ptTranslationBits}"
  apply (rule set_eqI, rule iffI; clarsimp)
   apply (rename_tac idx)
   apply (rule_tac x="unat idx" in image_eqI)
    apply (simp add: init_table_slot_def word_size_bits_def shiftl_t2n ucast_nat_def mult.commute)
   apply (simp add: ptTranslationBits_def unat_lt2p[where 'a=pt_index_len, simplified])
  apply (rename_tac k)
  apply (rule_tac x="of_nat k" in range_eqI)
  apply (simp add: init_table_slot_of_nat)
  done

lemma init_table_slot_cover:
  assumes p_base: "p && ~~ mask table_size = base"
  assumes p_al: "is_aligned p word_size_bits"
  shows "p \<in> range (init_table_slot base)"
proof -
  have "p = init_table_slot base (ucast (p >> word_size_bits))"
    using p_base p_al
    apply (clarsimp simp: init_table_slot_def bit_simps is_aligned_mask mask_def)
    apply word_bitwise
    done
  then show ?thesis
    by (rule range_eqI)
qed

lemma init_irq_node_slots:
  "range (\<lambda>irq::irq. init_irq_node_ptr + (ucast irq << cteSizeBits)) =
   (\<lambda>k. init_irq_node_ptr + of_nat k * 2 ^ cteSizeBits) ` {k. k < 2 ^ LENGTH(irq_len)}"
  apply (rule set_eqI, rule iffI; clarsimp simp: shiftl_t2n mult.commute)
   apply (rename_tac irq)
   apply (rule_tac x="unat irq" in image_eqI; simp add: ucast_nat_def)
   apply (rule unat_lt2p[where 'a=irq_len, simplified])
  apply (rename_tac k)
  apply (rule_tac x="of_nat k" in range_eqI)
  apply (simp add: ucast_of_nat_small)
  done

lemma init_cte_at'_iff:
  "cte_at' p init_H_st =
   (p \<in> (\<lambda>k. init_irq_node_ptr + of_nat k * 2 ^ cteSizeBits) ` {k. k < 2 ^ LENGTH(irq_len)} \<union>
        (\<lambda>k. idle_thread_ptr + of_nat k * 2 ^ cteSizeBits) ` {k. k < tcb_cte_slots})"
  by (simp add: init_cte_at'_range_iff init_irq_node_slots dom_tcb_cte_cases_of_nat image_image)

lemma map_to_ctes_init_pspace_H:
  "map_to_ctes init_pspace_H =
   (\<lambda>p. if p \<in> (\<lambda>k. init_irq_node_ptr + of_nat k * 2 ^ cteSizeBits) `
                  {k. k < 2 ^ LENGTH(irq_len)} \<union>
                (\<lambda>k. idle_thread_ptr + of_nat k * 2 ^ cteSizeBits) ` {k. k < tcb_cte_slots}
        then Some (CTE NullCap nullMDBNode)
        else None)"
  unfolding init_cte_at'_iff[symmetric]
  by (auto simp: fun_eq_iff cte_wp_at_ctes_of ksPSpace_init_H_st
           dest: init_ctes_of_Null[simplified ksPSpace_init_H_st])

lemma init_global_tables_aligned_bits:
  "is_aligned init_global_pml4 pml4Bits"
  "is_aligned init_global_pdpt pdptBits"
  "is_aligned init_global_pd pdBits"
  using init_global_tables_aligned
  by (simp_all add: bit_simps)

lemma init_ioport_table_ptr_aligned:
  "is_aligned init_ioport_table_ptr init_ioport_table_bits"
  by (simp add: init_ioport_table_ptr_def init_ioport_table_bits_def kernel_base_def
                is_aligned_def)

lemma init_global_tables_neq_0:
  "init_global_pml4 \<noteq> 0"
  "init_global_pdpt \<noteq> 0"
  "init_global_pd \<noteq> 0"
  by (simp_all add: init_global_pml4_def init_global_pdpt_def init_global_pd_def kernel_base_def)

end (* Arch *)

end
