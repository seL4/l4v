(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(* A boot state for ExampleSpec_SI that satisfies the precondition valid_boot_info of the system
   initialiser correctness theorem sys_init. This shows that the precondition is satisfiable and
   that the theorem can be applied. *)

theory ExampleBoot_SI
  imports
    SysInit.Proof_SI
    SysInit.SepIntro_SI
    ExampleSpec_SI
begin

section \<open>Boot data\<close>

(* One untyped of 1MiB that all objects of the spec are created from. *)
definition example_ut_paddr :: cdl_object_id where
  "example_ut_paddr \<equiv> 0x10000000"

definition example_ut_range :: "cdl_object_id set" where
  "example_ut_range \<equiv> {example_ut_paddr .. example_ut_paddr + mask 20}"

definition example_ut_cap :: cdl_cap where
  "example_ut_cap \<equiv> UntypedCap False example_ut_range example_ut_range"

definition example_ut_desc :: bi_untyped_desc where
  "example_ut_desc \<equiv> \<lparr> bi_ut_paddr = example_ut_paddr, bi_ut_is_device = False \<rparr>"

(* A device untyped that the initialiser does not use. *)
definition example_dev_paddr :: cdl_object_id where
  "example_dev_paddr \<equiv> 0x40000000"

definition example_dev_range :: "cdl_object_id set" where
  "example_dev_range \<equiv> {example_dev_paddr .. example_dev_paddr + mask 12}"

definition example_dev_cap :: cdl_cap where
  "example_dev_cap \<equiv> UntypedCap True example_dev_range example_dev_range"

definition example_dev_desc :: bi_untyped_desc where
  "example_dev_desc \<equiv> \<lparr> bi_ut_paddr = example_dev_paddr, bi_ut_is_device = True \<rparr>"

(* Largest object first, so that no padding is needed for alignment. *)
definition example_children :: "cdl_object_id list" where
  "example_children \<equiv> [pd_id, frame_id, tcb_id, cnode_id]"

definition example_derivations :: "(cdl_object_id \<times> cdl_object_id list) list" where
  "example_derivations \<equiv> [(example_ut_paddr, example_children)]"

(* Where the objects of the spec end up in the kernel state. *)
definition example_t :: "cdl_object_id \<Rightarrow> cdl_object_id option" where
  "example_t \<equiv> aligned_allocations example_spec example_ut_paddr example_children"

(* The untyped caps follow the initial caps in the root CNode; the rest of the CNode is free. *)
definition example_ustart :: cdl_cptr where
  "example_ustart \<equiv> 16"

definition example_fstart :: cdl_cptr where
  "example_fstart \<equiv> 18"

definition example_fend :: cdl_cptr where
  "example_fend \<equiv> 2 ^ si_cnode_size"

definition example_bootinfo :: cdl_bootinfo where
  "example_bootinfo \<equiv>
     \<lparr> bi_free_slots = (example_fstart, example_fend),
       bi_untypeds = (example_ustart, example_fstart),
       bi_untyped_information = [example_ut_desc, example_dev_desc] \<rparr>"


section \<open>Boot state\<close>

definition example_root_tcb :: cdl_object where
  "example_root_tcb \<equiv>
     Tcb ((default_tcb minBound)
            \<lparr> cdl_tcb_caps := (cdl_tcb_caps (default_tcb minBound))
                                 (tcb_cspace_slot \<mapsto> si_cspace_cap,
                                  tcb_pending_op_slot \<mapsto> RunningCap) \<rparr>)"

definition example_root_cnode_caps :: cdl_cap_map where
  "example_root_cnode_caps \<equiv>
     (empty_cap_map si_cnode_size)
       (unat seL4_CapInitThreadCNode \<mapsto> si_cnode_cap,
        unat seL4_CapIRQControl \<mapsto> IrqControlCap,
        unat seL4_CapInitThreadASIDPool \<mapsto> AsidPoolCap si_asidpool_id si_asidpool_base,
        unat example_ustart \<mapsto> example_ut_cap,
        unat example_ustart + 1 \<mapsto> example_dev_cap)"

definition example_root_cnode :: cdl_object where
  "example_root_cnode \<equiv>
     CNode \<lparr> cdl_cnode_caps = example_root_cnode_caps, cdl_cnode_size_bits = si_cnode_size \<rparr>"

definition example_boot_objects :: cdl_heap where
  "example_boot_objects \<equiv>
     (\<lambda>p. if p \<in> example_ut_range then Some Untyped else None)
       (si_tcb_id \<mapsto> example_root_tcb,
        si_cnode_id \<mapsto> example_root_cnode,
        si_asidpool_id \<mapsto> AsidPool empty_asid)"

definition example_boot_cdl_state :: cdl_state where
  "example_boot_cdl_state \<equiv>
     \<lparr> cdl_arch = ARM11,
       cdl_objects = example_boot_objects,
       cdl_cdt = Map.empty,
       cdl_current_thread = Some si_tcb_id,
       cdl_irq_node = example_irq_node,
       cdl_asid_table = Map.empty,
       cdl_current_domain = minBound,
       cdl_dom_schedule = undefined,
       cdl_dom_start = undefined \<rparr>"

definition example_boot_state :: user_state where
  "example_boot_state \<equiv> \<lparr> kernel_state = example_boot_cdl_state \<rparr>"

context begin interpretation Arch .

section \<open>Allocation\<close>

(* The size of a page directory depends on the architecture: 14 on ARM and 13 on ARM_HYP. *)
lemma example_pd_bits:
  "pt_type_bits PD = 13 \<or> pt_type_bits PD = 14"
  by (simp add: pt_type_bits_def pt_type_index_bits_def pte_bits_def word_bits_def)

lemma example_spec_object_size:
  "spec_object_size example_spec pd_id = pt_type_bits PD"
  "spec_object_size example_spec frame_id = 12"
  "spec_object_size example_spec tcb_id = 9"
  "spec_object_size example_spec cnode_id = 6"
  by (simp_all add: spec_object_size_def example_spec_def object_id_defs obj_bits_cdl_def
                    object_size_bits_def object_type_def small_frame_size_def
                    tcb_bits_cdl_def slot_bits_cdl_def pd_size_def word_size_bits_def)

lemma example_allocate:
  "allocate example_ut_paddr example_spec example_children =
   [pd_id \<mapsto> 0x10000000, frame_id \<mapsto> 0x10000000 + 2 ^ pt_type_bits PD,
    tcb_id \<mapsto> 0x10001000 + 2 ^ pt_type_bits PD, cnode_id \<mapsto> 0x10001200 + 2 ^ pt_type_bits PD]"
  using example_pd_bits
  apply (simp add: example_children_def allocate.simps next_allocation_def
                   example_spec_object_size example_ut_paddr_def alignUp_def2 mask_def)
  apply (rule ext)
  apply (auto simp: plus_fun_def plus_option_def object_id_defs)
  done

lemma example_t_eq:
  "example_t =
   [pd_id \<mapsto> 0x10000000, frame_id \<mapsto> 0x10000000 + 2 ^ pt_type_bits PD,
    tcb_id \<mapsto> 0x10001000 + 2 ^ pt_type_bits PD, cnode_id \<mapsto> 0x10001200 + 2 ^ pt_type_bits PD]"
  using example_pd_bits
  apply (simp add: example_t_def aligned_allocations_def example_allocate)
  apply (rule ext)
  apply (auto simp: mapp_def example_spec_object_size[unfolded object_id_defs] alignUp_def2 mask_def
                    object_id_defs)
  done


section \<open>Slot regions\<close>

(* The slots the initialiser uses for the caps to the new objects, to IRQ handlers, for the
   duplicated CNode and TCB caps, for shared frame caps, and the unused rest. *)
definition example_real_slots :: bi_slot_region where
  "example_real_slots \<equiv> (example_fstart, example_fstart + 4)"

definition example_irq_slots :: bi_slot_region where
  "example_irq_slots \<equiv> (example_fstart + 4, example_fstart + 4)"

definition example_dup_slots :: bi_slot_region where
  "example_dup_slots \<equiv> (example_fstart + 4, example_fstart + 6)"

definition example_shared_slots :: bi_slot_region where
  "example_shared_slots \<equiv> (example_fstart + 6, example_fstart + 6)"

definition example_remaining_slots :: bi_slot_region where
  "example_remaining_slots \<equiv> (example_fstart + 6, example_fend)"

lemmas example_slots_defs =
  example_real_slots_def example_irq_slots_def example_dup_slots_def example_shared_slots_def
  example_remaining_slots_def example_fstart_def example_ustart_def

lemma si_cnode_size_ge_page:
  "8 \<le> si_cnode_size"
  using CONFIG_ROOT_CNODE_SIZE_BITS_ge_page
  by (simp add: si_cnode_size_def min_root_cnode_size_def)

lemma example_fend_ge:
  "0x100 \<le> example_fend"
  unfolding example_fend_def
  apply (rule order_trans[OF _ two_power_increasing[where n=8]])
    apply simp
   apply (rule si_cnode_size_ge_page)
  apply (rule si_cnode_size_less_than_word_size[unfolded word_bits_def])
  done

lemma example_fend_bounds:
  "x \<le> 0x100 \<Longrightarrow> x \<le> example_fend"
  "x < 0x100 \<Longrightarrow> x < example_fend"
  using example_fend_ge
  by auto

lemma example_regions:
  "(example_fstart, example_fend) =
     example_real_slots @2 example_irq_slots @2 example_dup_slots @2 example_shared_slots @2
     example_remaining_slots"
  "valid_slot_region example_real_slots"
  "valid_slot_region example_irq_slots"
  "valid_slot_region example_dup_slots"
  "valid_slot_region example_shared_slots"
  "valid_slot_region example_remaining_slots"
  "valid_concat_regions example_real_slots example_irq_slots"
  "valid_concat_regions example_irq_slots example_dup_slots"
  "valid_concat_regions example_dup_slots example_shared_slots"
  "valid_concat_regions example_shared_slots example_remaining_slots"
  "length_region example_real_slots = 4"
  "length_region example_irq_slots = 0"
  "length_region example_dup_slots = 2"
  "length_region example_shared_slots = 0"
  by (auto simp: example_slots_defs append_region_def valid_slot_region_def valid_region_def
                 valid_concat_regions_def length_region_def example_fend_def[symmetric]
                 example_fend_bounds)

lemma unat_example_fend:
  "unat example_fend = 2 ^ si_cnode_size"
  by (simp add: example_fend_def si_cnode_size_less_than_word_size[unfolded word_bits_def])

lemma example_boot_info_sizes:
  "valid_boot_info_sizes example_ustart example_fstart example_fstart example_fend"
proof -
  have size: "(0x100::nat) \<le> 2 ^ si_cnode_size"
    using power_increasing[OF si_cnode_size_ge_page, where a="2::nat"]
    by simp
  have "example_fend \<noteq> 0"
    using example_fend_ge
    by auto
  then show ?thesis
    using size
    by (simp add: valid_boot_info_sizes_def example_slots_defs unat_minus_one unat_example_fend)
qed


section \<open>Untypeds and derivations\<close>

(* Only the non-device untyped is in the list of untypeds that the initialiser uses. *)
lemma example_used_untypeds:
  "used_untypeds (zip [example_ustart .e. example_fstart - 1]
                      (bi_untyped_information example_bootinfo))
                 example_derivations =
   [(example_ustart, example_ut_desc)]"
  by (simp add: used_untypeds_def example_bootinfo_def example_derivations_def
                example_slots_defs example_ut_desc_def example_dev_desc_def example_ut_paddr_def
                example_dev_paddr_def upto_enum_word)

lemma example_ut_range_Min:
  "Min example_ut_range = example_ut_paddr"
  by (rule Min_eqI) (simp_all add: example_ut_range_def example_ut_paddr_def mask_def)

lemma example_ut_range_not_empty:
  "example_ut_range \<noteq> {}"
  by (simp add: example_ut_range_def example_ut_paddr_def mask_def)

lemma example_valid_untypeds:
  "valid_untypeds (map fst example_derivations) [example_ustart] [example_ut_desc]
                  [example_ut_cap]"
  by (simp add: valid_untypeds_def example_derivations_def matching_paddrs_def
                example_ut_desc_def example_ut_cap_def is_full_untyped_cap_def
                well_formed_untyped_cap_def is_device_cap_def distinct_sets_def
                example_ut_range_not_empty)

definition example_untyped_map :: "cdl_object_id \<Rightarrow> (cdl_cptr \<times> bi_untyped_desc \<times> cdl_cap) option"
  where
  "example_untyped_map \<equiv>
     make_untyped_map [example_ut_paddr] [example_ustart] [example_ut_desc] [example_ut_cap]"

lemma example_untyped_map_paddr:
  "example_untyped_map example_ut_paddr = Some (example_ustart, example_ut_desc, example_ut_cap)"
  by (simp add: example_untyped_map_def make_untyped_map_def example_ut_desc_def)

lemma example_spec_objects:
  "cdl_objects example_spec pd_id = Some (PageTable PD (empty_cap_map pd_size))"
  "cdl_objects example_spec frame_id =
     Some (Frame \<lparr>cdl_frame_size_bits = small_frame_size,
                   cdl_frame_fills = default_frame_fill_data\<rparr>)"
  "cdl_objects example_spec tcb_id = Some (Tcb example_tcb)"
  "cdl_objects example_spec cnode_id =
     Some (CNode \<lparr>cdl_cnode_caps =
                     empty_cap_map 2 ++
                     [0 \<mapsto> TcbCap tcb_id,
                      1 \<mapsto> CNodeCap cnode_id 0 0 2,
                      2 \<mapsto> PageTableCap PD pd_id Real None,
                      3 \<mapsto> FrameCap False frame_id {AllowRead, AllowWrite} small_frame_size
                            Real None],
                   cdl_cnode_size_bits = 2\<rparr>)"
  by (simp_all add: example_spec_def object_id_defs)

lemma example_spec_ids_neq[simp]:
  "pd_id \<noteq> (frame_id :: cdl_object_id)"
  "pd_id \<noteq> (tcb_id :: cdl_object_id)"
  "pd_id \<noteq> (cnode_id :: cdl_object_id)"
  "frame_id \<noteq> (pd_id :: cdl_object_id)"
  "frame_id \<noteq> (tcb_id :: cdl_object_id)"
  "frame_id \<noteq> (cnode_id :: cdl_object_id)"
  "tcb_id \<noteq> (pd_id :: cdl_object_id)"
  "tcb_id \<noteq> (frame_id :: cdl_object_id)"
  "tcb_id \<noteq> (cnode_id :: cdl_object_id)"
  "cnode_id \<noteq> (pd_id :: cdl_object_id)"
  "cnode_id \<noteq> (frame_id :: cdl_object_id)"
  "cnode_id \<noteq> (tcb_id :: cdl_object_id)"
  by (simp_all add: object_id_defs)

lemma example_valid_derivations:
  "valid_derivations example_spec example_derivations example_untyped_map"
  unfolding valid_derivations_def example_derivations_def
  using example_pd_bits
  apply (simp add: example_untyped_map_paddr example_ut_cap_def example_ut_range_Min
                   distinct_sets_def Let_def example_allocate example_t_eq[unfolded example_t_def])
  apply (auto simp: example_children_def example_spec_object_size example_spec_objects
                    example_ut_paddr_def example_ut_range_def mask_def word_bits_def
                    is_aligned_mask)
  done


section \<open>Facts about the example spec\<close>

lemma example_spec_dom:
  "dom (cdl_objects example_spec) = {tcb_id, cnode_id, pd_id, frame_id}"
  by (auto simp: example_spec_def)

lemma example_used_irqs[simp]:
  "used_irqs example_spec = {}"
  using irqhandler_cap_at_example_spec[unfolded cap_at_def]
  by (fastforce simp: used_irqs_def all_caps_def simp del: irqhandler_cap_at_example_spec)

lemma example_real_objects:
  "{obj_id. real_object_at obj_id example_spec} = set example_children"
  by (auto simp: real_object_at_def example_spec_dom example_children_def)

lemma example_cnode_or_tcb:
  "[obj \<leftarrow> example_children. cnode_or_tcb_at obj example_spec] = [tcb_id, cnode_id]"
  by (auto simp: example_children_def object_at_def example_spec_objects is_cnode_def is_tcb_def)

lemma example_spec_objectsD:
  "cdl_objects example_spec x = Some obj \<Longrightarrow> x \<in> {tcb_id, cnode_id, pd_id, frame_id}"
  by (drule domI) (simp only: example_spec_dom)

lemma example_pd_at:
  "{obj. pd_at obj example_spec} = {pd_id}"
  apply (rule set_eqI; clarsimp simp: object_at_def)
  apply (rule iffI)
   apply clarsimp
   apply (frule example_spec_objectsD)
   apply (auto simp: example_spec_objects is_pd_def)[1]
  apply (simp add: example_spec_objects is_pd_def)
  done

lemma example_get_frame_caps:
  "get_frame_caps example_spec pd_id = []"
  by (auto simp: get_frame_caps_def List.bind_def opt_cap_def slots_of_def example_spec_objects
                 object_slots_def empty_cap_map_def cap_has_object_def
          split: option.splits if_splits)

lemma example_si_irq_nodes:
  "si_irq_nodes example_spec = \<box>"
  by (simp add: si_irq_nodes_def)

lemma example_frame_duplicates_empty:
  "frame_duplicates_empty cptr_map pd_id example_spec = \<box>"
  by (simp add: frame_duplicates_empty_def cap_at_def opt_cap_def slots_of_def example_spec_objects
                object_slots_def empty_cap_map_def)

lemma example_t_valid:
  "((\<And>* map (\<lambda>(parent, children).
                  (=) (aligned_allocations example_spec
                         (Min (available_range (cap_of (example_untyped_map parent)))) children))
               example_derivations) \<and>*
    (=) (cdl_irq_map example_spec)) example_t"
  apply (simp add: example_derivations_def example_untyped_map_paddr example_ut_cap_def
                   example_ut_range_Min example_t_def[symmetric])
  apply (rule sep_conjI[where x=example_t and y="\<lambda>_. None"];
         simp add: sep_disj_fun_def plus_fun_def sep_disj_option_def plus_option_def
              split: option.splits)
  done

lemma example_bootinfo_simps:
  "bi_untypeds example_bootinfo = (example_ustart, example_fstart)"
  "bi_free_slots example_bootinfo = (example_fstart, example_fend)"
  "fst example_real_slots = example_fstart"
  by (simp_all add: example_bootinfo_def example_real_slots_def)

lemma example_frame_duplicates_empty_all:
  "(\<And>* pd \<in> {pd. pd_at pd example_spec}. frame_duplicates_empty cptr_map pd example_spec) = \<box>"
  by (simp add: example_pd_at example_frame_duplicates_empty)

lemma example_untyped_map_eq:
  "make_untyped_map (map fst example_derivations) [example_ustart] [example_ut_desc]
     [example_ut_cap] =
   example_untyped_map"
  by (simp add: example_untyped_map_def example_derivations_def)

end


section \<open>The boot state satisfies the precondition\<close>

(* The object ids of the root task's TCB, CNode and ASID pool are only specified to be distinct
   and to lie below si_object_id_bound. The example chooses this bound such that these objects
   do not lie inside the untyped that the example uses. *)
specification (si_object_id_bound)
  example_si_object_id_bound_ge: "of_nat si_num_objects \<le> si_object_id_bound"
  example_si_object_id_bound_le: "si_object_id_bound \<le> example_ut_paddr"
  by (rule exI[where x=example_ut_paddr]) (simp add: example_ut_paddr_def si_num_objects_def)

lemma example_si_ids_not_untyped:
  "si_tcb_id \<notin> example_ut_range"
  "si_cnode_id \<notin> example_ut_range"
  "si_asidpool_id \<notin> example_ut_range"
  using si_ids_bound[OF example_si_object_id_bound_ge] example_si_object_id_bound_le
  by (auto simp: example_ut_range_def)

lemma example_boot_si_objects:
  "cdl_objects example_boot_cdl_state si_tcb_id = Some example_root_tcb"
  "cdl_objects example_boot_cdl_state si_cnode_id = Some example_root_cnode"
  "cdl_objects example_boot_cdl_state si_asidpool_id = Some (AsidPool empty_asid)"
  using si_ids_distinct
  by (auto simp: example_boot_cdl_state_def example_boot_objects_def)

lemma example_boot_untyped:
  "p \<in> example_ut_range \<Longrightarrow> cdl_objects example_boot_cdl_state p = Some Untyped"
  using example_si_ids_not_untyped
  by (auto simp: example_boot_cdl_state_def example_boot_objects_def)

lemma example_boot_cnode_cap:
  "opt_cap (si_cnode_id, slot) example_boot_cdl_state = example_root_cnode_caps slot"
  by (simp add: opt_cap_def slots_of_def example_boot_si_objects example_root_cnode_def
                object_slots_def)

lemma example_boot_free_slot:
  "\<lbrakk> example_fstart \<le> cptr; cptr < example_fend \<rbrakk> \<Longrightarrow>
   opt_cap (si_cnode_id, unat cptr) example_boot_cdl_state = Some NullCap"
  by (simp add: example_boot_cnode_cap example_root_cnode_caps_def empty_cap_map_def
                seL4_CapInitThreadCNode_def seL4_CapIRQControl_def seL4_CapInitThreadASIDPool_def
                example_slots_defs word_le_nat_alt word_less_nat_alt unat_example_fend)

lemma example_boot_untyped_slot:
  "opt_cap (si_cnode_id, unat example_ustart) example_boot_cdl_state = Some example_ut_cap"
  by (simp add: example_boot_cnode_cap example_root_cnode_caps_def)

lemma example_region_sets:
  "set_region example_real_slots = {0x12 ..< 0x16}"
  "set_region example_irq_slots = {}"
  "set_region example_dup_slots = {0x16 ..< 0x18}"
  "set_region example_remaining_slots = {0x18 ..< example_fend}"
  by (simp_all add: set_region_set example_slots_defs)

lemma example_collect_children:
  "collect_children example_derivations = example_children"
  by (simp add: collect_children_def example_derivations_def)

lemma example_t_range:
  "obj_id \<in> set example_children \<Longrightarrow> the (example_t obj_id) \<in> example_ut_range"
  using example_pd_bits
  by (auto simp: example_children_def example_t_eq example_ut_range_def example_ut_paddr_def
                 mask_def)

lemma example_t_inj:
  "\<lbrakk> x \<in> set example_children; y \<in> set example_children; x \<noteq> y \<rbrakk> \<Longrightarrow>
   the (example_t x) \<noteq> the (example_t y)"
  using example_pd_bits
  by (auto simp: example_children_def example_t_eq)

lemma example_root_tcb_fields:
  "object_wipe_slots (object_clean example_root_tcb) = object_wipe_slots (object_clean root_tcb)"
  by (simp add: example_root_tcb_def root_tcb_def object_wipe_slots_def object_clean_def
                asid_reset_def intent_reset_def update_slots_def)

lemma example_boot_tcb_caps:
  "opt_cap (si_tcb_id, tcb_cspace_slot) example_boot_cdl_state = Some si_cspace_cap"
  "opt_cap (si_tcb_id, tcb_pending_op_slot) example_boot_cdl_state = Some RunningCap"
  by (simp_all add: opt_cap_def slots_of_def example_boot_si_objects example_root_tcb_def
                    object_slots_def tcb_cspace_slot_def tcb_pending_op_slot_def)

lemma example_boot_cnode_caps:
  "opt_cap (si_cnode_id, unat seL4_CapInitThreadCNode) example_boot_cdl_state = Some si_cnode_cap"
  "opt_cap (si_cnode_id, unat seL4_CapIRQControl) example_boot_cdl_state = Some IrqControlCap"
  "opt_cap (si_cnode_id, unat seL4_CapInitThreadASIDPool) example_boot_cdl_state =
     Some (AsidPoolCap si_asidpool_id si_asidpool_base)"
  by (simp_all add: example_boot_cnode_cap example_root_cnode_caps_def example_slots_defs
                    seL4_CapInitThreadCNode_def seL4_CapIRQControl_def
                    seL4_CapInitThreadASIDPool_def)

lemma example_boot_si_objects_sep:
  "si_objects (sep_state_restrict si_objects_footprint {}
                                  (sep_state_projection example_boot_cdl_state))"
  by (rule si_objects_restrictI[OF example_boot_si_objects(1)[unfolded example_root_tcb_def]
                                   example_root_tcb_fields[unfolded example_root_tcb_def]
                                   example_boot_tcb_caps
                                   example_boot_si_objects(2)[unfolded example_root_cnode_def] _
                                   example_boot_cnode_caps example_boot_si_objects(3)])
     (simp_all add: empty_asid_def empty_cap_map_def)

lemma example_t_not_si_id:
  "x \<in> set example_children \<Longrightarrow>
   the (example_t x) \<noteq> si_tcb_id \<and> the (example_t x) \<noteq> si_cnode_id \<and>
   the (example_t x) \<noteq> si_asidpool_id"
  using example_t_range[of x] example_si_ids_not_untyped
  by auto

lemma example_boot_slot_arrow:
  "\<lbrakk> example_fstart \<le> cptr; cptr < example_fend \<rbrakk> \<Longrightarrow>
   ((si_cnode_id, unat cptr) \<mapsto>c NullCap)
     (sep_state_restrict {(si_cnode_id, Slot (unat cptr))} {}
                         (sep_state_projection example_boot_cdl_state))"
  by (rule sep_map_c_restrictI[OF example_boot_free_slot refl])

(* All slot regions are in the free part of the root CNode. *)
lemma example_region_bounds:
  "cptr \<in> set_region example_real_slots \<Longrightarrow> example_fstart \<le> cptr \<and> cptr < example_fend"
  "cptr \<in> set_region example_irq_slots \<Longrightarrow> example_fstart \<le> cptr \<and> cptr < example_fend"
  "cptr \<in> set_region example_dup_slots \<Longrightarrow> example_fstart \<le> cptr \<and> cptr < example_fend"
  "cptr \<in> set_region example_remaining_slots \<Longrightarrow> example_fstart \<le> cptr \<and> cptr < example_fend"
  using example_fend_bounds(1)[of "0x16"] example_fend_bounds(1)[of "0x18"]
  by (auto simp: example_region_sets example_fstart_def elim: order_trans[rotated])

lemma example_boot_untyped_slot_arrow:
  "((si_cnode_id, unat example_ustart) \<mapsto>c example_ut_cap)
     (sep_state_restrict {(si_cnode_id, Slot (unat example_ustart))} {}
                         (sep_state_projection example_boot_cdl_state))"
  by (rule sep_map_c_restrictI[OF example_boot_untyped_slot refl])

lemma example_boot_untyped_arrows:
  "obj_id \<in> set (collect_children example_derivations) \<Longrightarrow>
   (the (example_t obj_id) \<mapsto>o Untyped)
     (sep_state_restrict ({the (example_t obj_id)} \<times> UNIV) {}
                         (sep_state_projection example_boot_cdl_state))"
  by (auto intro!: sep_map_o_restrictI[OF _ refl] example_boot_untyped example_t_range
           simp: example_collect_children)

(* The part of the heap that valid_boot_info describes for the example. Everything else, e.g.
   the device untyped cap and the unused part of the untyped, is in the frame. *)
definition example_footprint :: "(cdl_object_id \<times> cdl_component_id) set" where
  "example_footprint \<equiv>
     {(si_cnode_id, Slot (unat example_ustart))} \<union>
     (\<Union>cptr \<in> set_region example_real_slots. {(si_cnode_id, Slot (unat cptr))}) \<union>
     (\<Union>cptr \<in> set_region example_irq_slots. {(si_cnode_id, Slot (unat cptr))}) \<union>
     (\<Union>cptr \<in> set_region example_dup_slots. {(si_cnode_id, Slot (unat cptr))}) \<union>
     (\<Union>cptr \<in> set_region example_remaining_slots. {(si_cnode_id, Slot (unat cptr))}) \<union>
     (\<Union>obj_id \<in> set (collect_children example_derivations). {the (example_t obj_id)} \<times> UNIV) \<union>
     si_objects_footprint"

lemma example_boot_sep:
  "((si_cnode_id, unat example_ustart) \<mapsto>c example_ut_cap \<and>*
    (\<And>* cptr \<in> set_region example_real_slots. (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
    (\<And>* cptr \<in> set_region example_irq_slots. (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
    (\<And>* cptr \<in> set_region example_dup_slots. (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
    (\<And>* cptr \<in> set_region example_remaining_slots. (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
    (\<And>* obj_id \<in> set (collect_children example_derivations).
        the (example_t obj_id) \<mapsto>o Untyped) \<and>*
    si_objects)
     (sep_state_restrict example_footprint {} (sep_state_projection example_boot_cdl_state))"
  unfolding example_footprint_def Un_assoc
  apply (intro sep_conj_restrict_heapI sep_map_set_conj_restrict_heapI
               example_boot_si_objects_sep example_boot_slot_arrow
               example_boot_untyped_slot_arrow example_boot_untyped_arrows)
  apply (simp_all add: example_region_bounds)
  apply (auto simp: example_region_sets example_collect_children example_ustart_def
                    word_le_nat_alt word_less_nat_alt seL4_NumInitialCaps_def
              dest: example_t_inj example_t_not_si_id si_objects_footprint_ids
              dest!: si_objects_footprint_cnode_slots)
  done

lemma example_valid_boot_info_restrict:
  "valid_boot_info example_bootinfo example_spec example_derivations example_t
     (sep_state_restrict example_footprint {} (sep_state_projection example_boot_cdl_state))"
  unfolding valid_boot_info_def
  apply (rule exI[where x="[example_ut_cap]"])
  apply (rule exI[where x=example_untyped_map])
  apply (rule exI[where x=example_fstart])
  apply (rule exI[where x=example_fend])
  apply (rule exI[where x=example_ustart])
  apply (rule exI[where x=example_fstart])
  apply (rule exI[where x="[(example_ustart, example_ut_desc)]"])
  apply (rule exI[where x="sorted_list_of_set (dom (cdl_objects example_spec))"])
  apply (rule exI[where x=example_children])
  apply (rule exI[where x=example_real_slots])
  apply (rule exI[where x=example_irq_slots])
  apply (rule exI[where x=example_dup_slots])
  apply (rule exI[where x=example_shared_slots])
  apply (rule exI[where x=example_remaining_slots])
  apply (intro conjI)
                             apply (simp add: example_si_irq_nodes
                                              example_frame_duplicates_empty_all)
                             apply (rule example_boot_sep)
                            apply (simp_all add: example_boot_info_sizes example_used_untypeds
                                                 example_regions example_valid_untypeds
                                                 example_valid_derivations example_untyped_map_eq
                                                 example_t_valid[simplified]
                                                 example_collect_children
                                                 example_real_objects example_cnode_or_tcb
                                                 example_pd_at example_get_frame_caps
                                                 example_spec_dom example_bootinfo_simps)
   apply (simp_all add: example_children_def)
  done

(* Everything in the boot state that the initialiser does not touch. *)
definition example_frame :: sep_pred where
  "example_frame \<equiv>
     (=) (sep_state_restrict (- example_footprint) UNIV
                             (sep_state_projection example_boot_cdl_state))"

(* The precondition of sys_init holds in the example boot state. *)
lemma example_valid_boot_info:
  "\<guillemotleft>valid_boot_info example_bootinfo example_spec example_derivations example_t \<and>*
    example_frame\<guillemotright> example_boot_state"
  using sep_conj_restrict_frameI[where A=example_footprint and I="{}" and
                                       \<sigma>="sep_state_projection example_boot_cdl_state" and
                                       P="valid_boot_info example_bootinfo example_spec
                                                          example_derivations example_t",
                                 OF example_valid_boot_info_restrict]
  by (simp add: example_frame_def sep_state_projection2_def example_boot_state_def)

(* The system initialiser correctness theorem, applied to the example spec and boot state. *)
theorem example_sys_init:
  "\<lbrace>\<lambda>s. s = example_boot_state\<rbrace>
   init_system example_spec example_bootinfo example_derivations
   \<lbrace>\<lambda>_ s.
     \<guillemotleft>objects_initialised example_spec example_t {obj_id. real_object_at obj_id example_spec} \<and>*
      irqs_initialised example_spec example_t (used_irqs example_spec) \<and>*
      si_final_objects example_spec example_t \<and>*
      (EXS map. (SETSEPCONJ pd_id | pd_at pd_id example_spec.
                   frame_duplicates_copied map pd_id example_spec example_t)) \<and>*
      example_frame\<guillemotright> s\<rbrace>"
  by (rule hoare_weaken_pre, rule sys_init[OF well_formed_example refl refl])
     (simp add: example_valid_boot_info)

end
