(*
 * Copyright 2023, Proofcraft Pty Ltd
 * Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(*
   The refinement relation between abstract and concrete states - architecture-specific definitions.
*)

theory ArchStateRelation
imports StateRelationPre
begin

context Arch begin arch_global_naming

primrec arch_fault_map :: "Machine_A.AARCH64_A.arch_fault \<Rightarrow> arch_fault" where
  "arch_fault_map (Machine_A.AARCH64_A.VMFault ptr msg) = VMFault ptr msg"
| "arch_fault_map (Machine_A.AARCH64_A.VGICMaintenance datalist) = VGICMaintenance datalist "
| "arch_fault_map (Machine_A.AARCH64_A.VPPIEvent irq) = VPPIEvent irq"
| "arch_fault_map (Machine_A.AARCH64_A.VCPUFault data) = VCPUFault data"

definition vmrights_map :: "rights set \<Rightarrow> vmrights" where
  "vmrights_map S \<equiv> if AllowRead \<in> S
                    then (if AllowWrite \<in> S then VMReadWrite else VMReadOnly)
                    else VMKernelOnly"

definition mdata_map ::
  "(Machine_A.AARCH64_A.asid \<times> vspace_ref) option \<Rightarrow> (asid \<times> vspace_ref) option" where
  "mdata_map = map_option (\<lambda>(asid, ref). (ucast asid, ref))"

primrec acap_relation :: "arch_cap \<Rightarrow> arch_capability \<Rightarrow> bool" where
  "acap_relation (arch_cap.ASIDPoolCap p asid) c =
     (c = ASIDPoolCap p (ucast asid))"
| "acap_relation (arch_cap.ASIDControlCap) c =
     (c = ASIDControlCap)"
| "acap_relation (arch_cap.FrameCap p rghts sz dev data) c =
     (c = FrameCap p (vmrights_map rghts) sz dev (mdata_map data))"
| "acap_relation (arch_cap.PageTableCap p pt_t data) c =
     (c = PageTableCap p pt_t (mdata_map data))"
| "acap_relation (arch_cap.VCPUCap vcpu) c  = (c =
        arch_capability.VCPUCap vcpu)"
| "acap_relation (arch_cap.SGISignalCap irq target) c  = (c =
        arch_capability.SGISignalCap (ucast irq) (ucast target))"
| "acap_relation (arch_cap.SMCCap smc_badge) c  = (c =
        arch_capability.SMCCap smc_badge)"

(* The vmID component is handled in abs_asid_map *)
definition abs_asid_entry :: "asidpool_entry \<Rightarrow> asid_pool_entry" where
  "abs_asid_entry ap = AARCH64_A.ASIDPoolVSpace (apVSpace ap)"

definition asid_pool_relation :: "asid_pool \<Rightarrow> asidpool \<Rightarrow> bool" where
  "asid_pool_relation \<equiv> \<lambda>p p'. p = map_option abs_asid_entry \<circ> inv ASIDPool p' \<circ> ucast"

lemma inj_ASIDPool[simp]:
  "inj ASIDPool"
  by (auto intro: injI)

lemma asid_pool_relation_def':
  "asid_pool_relation ap (ASIDPool ap') =
    (\<forall>asid_low. ap asid_low = map_option abs_asid_entry (ap' (ucast asid_low)))"
  by (auto simp add: asid_pool_relation_def)

definition vgic_map :: "gic_vcpu_interface \<Rightarrow> gicvcpuinterface" where
  "vgic_map \<equiv> \<lambda>v. VGICInterface (vgic_hcr v) (vgic_vmcr v) (vgic_apr v) (vgic_lr v)"

definition vcpu_relation :: "AARCH64_A.vcpu \<Rightarrow> vcpu \<Rightarrow> bool" where
  "vcpu_relation \<equiv> \<lambda>v v'. vcpu_tcb v = vcpuTCBPtr v' \<and>
                           vgic_map (vcpu_vgic v) = vcpuVGIC v' \<and>
                           vcpu_regs v = vcpuRegs v' \<and>
                           vcpu_vppi_masked v = vcpuVPPIMasked v'"

definition arch_tcb_relation :: "Structures_A.arch_tcb \<Rightarrow> Structures_H.arch_tcb \<Rightarrow> bool" where
  "arch_tcb_relation \<equiv>
     \<lambda>atcb atcb'. tcb_context atcb = atcbContext atcb' \<and> tcb_vcpu atcb = atcbVCPUPtr atcb'"

primrec pte_relation' :: "AARCH64_A.pte \<Rightarrow> AARCH64_H.pte \<Rightarrow> bool" where
  "pte_relation' AARCH64_A.InvalidPTE x =
     (x = AARCH64_H.InvalidPTE)"
| "pte_relation' (AARCH64_A.PageTablePTE ppn) x =
     (x = AARCH64_H.PageTablePTE (ucast ppn))"
| "pte_relation' (AARCH64_A.PagePTE page_addr is_small attrs rights) x =
     (x = AARCH64_H.PagePTE page_addr is_small (Global \<in> attrs) (Execute \<notin> attrs) (Device \<in> attrs)
                            (vmrights_map rights))"

definition pte_relation :: "machine_word \<Rightarrow> Structures_A.kernel_object \<Rightarrow> kernel_object \<Rightarrow> bool" where
 "pte_relation y \<equiv> \<lambda>ko ko'. \<exists>pt pte. ko = ArchObj (PageTable pt) \<and> ko' = KOArch (KOPTE pte)
                                      \<and> pte_relation' (pt_apply pt y) pte"

(* this is the arch version of other_obj_relation *)
definition
  other_aobj_relation :: "Structures_A.kernel_object \<Rightarrow> Structures_H.kernel_object \<Rightarrow> bool"
where
  "other_aobj_relation obj obj' \<equiv>
   (case (obj, obj') of
      (ArchObj (AARCH64_A.ASIDPool ap), KOArch (KOASIDPool ap')) \<Rightarrow> asid_pool_relation ap ap'
    | (ArchObj (AARCH64_A.VCPU vcpu), KOArch (KOVCPU vcpu')) \<Rightarrow> vcpu_relation vcpu vcpu'
    | _ \<Rightarrow> False)"

primrec aobj_relation_cuts :: "AARCH64_A.arch_kernel_obj \<Rightarrow> machine_word \<Rightarrow> obj_relation_cuts" where
  "aobj_relation_cuts (DataPage dev sz) x =
     { (x + (n << pageBits), \<lambda>_ obj. obj = (if dev then KOUserDataDevice else KOUserData))
       | n. n < 2 ^ (pageBitsForSize sz - pageBits) }"
| "aobj_relation_cuts (AARCH64_A.ASIDPool pool) x =
     {(x, other_aobj_relation)}"
| "aobj_relation_cuts (PageTable pt) x =
     (\<lambda>y. (x + (y << pteBits), pte_relation y)) ` {0..mask (ptTranslationBits (pt_type pt))}"
| "aobj_relation_cuts (AARCH64_A.VCPU v) x =
     {(x, other_aobj_relation)}"

definition is_other_obj_relation_type :: "a_type \<Rightarrow> bool" where
 "is_other_obj_relation_type tp \<equiv>
    case tp of
      ACapTable n \<Rightarrow> False
    | ASchedContext n \<Rightarrow> False
    | AReply \<Rightarrow> False
    | ATCB \<Rightarrow> False
    | AEndpoint \<Rightarrow> False
    | ANTFN \<Rightarrow> False
    | AArch (APageTable _) \<Rightarrow> False
    | AArch (AUserData _) \<Rightarrow> False
    | AArch (ADeviceData _) \<Rightarrow> False
    | AGarbage _ \<Rightarrow> False
    | _ \<Rightarrow> True"

type_synonym asidpool_content = "asid \<rightharpoonup> asidpool_entry"

definition asid_pool_of' :: "arch_kernel_object \<rightharpoonup> asidpool_content" where
  "asid_pool_of' ako \<equiv> case ako of KOASIDPool ap \<Rightarrow> Some (inv ASIDPool ap) | _ \<Rightarrow> None"

lemmas asid_pool_of'_simps[simp] = asid_pool_of'_def[split_simps arch_kernel_object.split]

lemma inv_ASIDPool_eq:
  "(inv ASIDPool ako = pool) = (ako = ASIDPool pool)"
  by (cases ako, simp)

lemma asid_pool_of'_Some[iff]:
  "(asid_pool_of' a = Some pool) = (a = KOASIDPool (ASIDPool pool))"
  by (clarsimp simp: asid_pool_of'_def inv_ASIDPool_eq split: arch_kernel_object.splits)

locale_abbrev asid_pools_of' :: "kernel_state \<Rightarrow> obj_ref \<rightharpoonup> asidpool_content" where
  "asid_pools_of' \<equiv> \<lambda>s. aobjs_of' s |> asid_pool_of'"

definition vmids_of_pool' :: "asidpool_content \<Rightarrow> (asid \<rightharpoonup> vmid)" where
  "vmids_of_pool' pool \<equiv> pool |> apVMID"

locale_abbrev vmids_of' :: "kernel_state \<Rightarrow> obj_ref \<rightharpoonup> (asid \<rightharpoonup> vmid)" where
  "vmids_of' \<equiv> \<lambda>s. asid_pools_of' s ||> vmids_of_pool'"

definition vmid_for_asid_2' :: "asid \<Rightarrow> (asid \<rightharpoonup> obj_ref) \<Rightarrow> (obj_ref \<rightharpoonup> (asid \<rightharpoonup> vmid)) \<rightharpoonup> vmid"
  where
  "vmid_for_asid_2' asid asid_table' \<equiv> do {
     pool_ptr \<leftarrow> K $ asid_table' (asidHighBitsOf asid);
     vmids \<leftarrow> oapply pool_ptr;
     K $ vmids (asid && mask asidLowBits)
   }"

locale_abbrev vmid_for_asid' :: "kernel_state \<Rightarrow> asid \<rightharpoonup> vmid" where
  "vmid_for_asid' \<equiv>
    \<lambda>s asid. vmid_for_asid_2' asid (armKSASIDTable (ksArchState s)) (vmids_of' s)"

lemmas vmid_for_asid'_def = vmid_for_asid_2'_def

(* The definition of arch_state_relation works on arch states and aobjs_of' directly *)
locale_abbrev (input) armKSASIDMap' ::
  "Arch.kernel_state \<Rightarrow> (obj_ref \<rightharpoonup> arch_kernel_object) \<Rightarrow> AARCH64_A.asid \<rightharpoonup> vmid"
  where
  "armKSASIDMap' s aobjs \<equiv> \<lambda>asid. vmid_for_asid_2' (ucast (asid::AARCH64_A.asid))
                                                   (armKSASIDTable s)
                                                   (aobjs |> asid_pool_of' ||> vmids_of_pool')"

(* Short name for proof goals that work on the entire state *)
locale_abbrev armKSASIDMap :: "kernel_state \<Rightarrow> AARCH64_A.asid \<rightharpoonup> vmid" where
  "armKSASIDMap \<equiv> \<lambda>s. armKSASIDMap' (ksArchState s) (aobjs_of' s)"

definition ghost_relation ::
  "kheap \<Rightarrow> (machine_word \<rightharpoonup> vmpage_size) \<Rightarrow> (machine_word \<rightharpoonup> nat) \<Rightarrow> (machine_word \<rightharpoonup> pt_type) \<Rightarrow> bool"
  where
  "ghost_relation h ups cns pt_types \<equiv>
     (\<forall>a sz. (\<exists>dev. h a = Some (ArchObj (DataPage dev sz))) \<longleftrightarrow> ups a = Some sz) \<and>
     (\<forall>a n. (\<exists>cs. h a = Some (CNode n cs) \<and> well_formed_cnode_n n cs) \<longleftrightarrow> cns a = Some n) \<and>
     (\<forall>a pt_t. (\<exists>pt. h a = Some (ArchObj (PageTable pt)) \<and> pt_t = pt_type pt) \<longleftrightarrow> pt_types a = Some pt_t)"

(* provided only so that ghost_relation can be used within generic definition
   of state_relation (since arch_state_relation doesn't have access to kheap, and
   gsPTTypes on AARCH64 isn't generic) *)
definition ghost_relation_wrapper_2 ::
  "kheap \<Rightarrow> (machine_word \<rightharpoonup> vmpage_size) \<Rightarrow> (machine_word \<rightharpoonup> nat) \<Rightarrow> Arch.kernel_state \<Rightarrow> bool"
  where
  "ghost_relation_wrapper_2 h ups cns as \<equiv> ghost_relation h ups cns (gsPTTypes as)"

(* inside Arch locale, we have no need for the wrapper *)
lemmas ghost_relation_wrapper_def[simp] = ghost_relation_wrapper_2_def

definition arch_state_relation ::
  "(obj_ref \<rightharpoonup> arch_kernel_object) \<Rightarrow> (arch_state \<times> AARCH64_H.kernel_state) set" where
  "arch_state_relation aobjs' \<equiv> {(s, s') .
         arm_asid_table s = armKSASIDTable s' \<circ> ucast
         \<and> arm_us_global_vspace s = armKSGlobalUserVSpace s'
         \<and> arm_next_vmid s = armKSNextVMID s'
         \<and> map_option ucast \<circ> arm_vmid_table s = armKSVMIDTable s'
         \<and> arm_kernel_vspace s = armKSKernelVSpace s'
         \<and> arm_current_vcpu s = armHSCurVCPU s'
         \<and> arm_gicvcpu_numlistregs s = armKSGICVCPUNumListRegs s'
         \<and> arm_current_fpu_owner s = armKSCurFPUOwner s'
         \<and> arm_asid_map s = armKSASIDMap' s' aobjs'}"

locale_abbrev
  "pt_types_of s \<equiv> pts_of s ||> pt_type"

(* oldish-style, but still needed for the heap-only form below *)
definition pt_types_of_heap :: "(obj_ref \<rightharpoonup> Structures_A.kernel_object) \<Rightarrow> obj_ref \<rightharpoonup> pt_type" where
  "pt_types_of_heap h \<equiv> h |> aobj_of |> pt_of ||> pt_type"

lemma pt_types_of_heap_eq:
  "pt_types_of_heap (kheap s) = pt_types_of s"
  by (simp add: pt_types_of_heap_def)

lemma ghost_relation_of_heap:
  "ghost_relation h ups cns pt_types \<longleftrightarrow>
   ups_of_heap h = ups \<and> cns_of_heap h = cns \<and> pt_types_of_heap h = pt_types"
  apply (rule iffI)
   apply (rule conjI)
    apply (rule ext)
    apply (clarsimp simp add: ghost_relation_def ups_of_heap_def)
    apply (drule_tac x=x in spec)
    apply (auto simp: ghost_relation_def ups_of_heap_def
                split: option.splits Structures_A.kernel_object.splits
                       arch_kernel_obj.splits)[1]
   subgoal for x dev sz
     by (drule_tac x = sz in spec,simp)
   apply (rule conjI)
    apply (rule ext)
    apply (clarsimp simp add: ghost_relation_def cns_of_heap_def)
    apply (drule_tac x=x in spec)+
    apply (rule ccontr)
    apply (simp split: option.splits Structures_A.kernel_object.splits
                       arch_kernel_obj.splits)[1]
    apply (simp split: if_split_asm)
     apply force
    apply (drule not_sym)
    apply clarsimp
    apply (erule_tac x=y in allE)
    apply simp
   apply (rule ext)
   apply (clarsimp simp: ghost_relation_def cns_of_heap_def)
   apply (thin_tac P for P) \<comment> \<open>DataPages\<close>
   apply (thin_tac P for P) \<comment> \<open>CNodes\<close>
   apply (simp add: pt_types_of_heap_def)
   apply (clarsimp simp: opt_map_def split: option.splits)
   apply (clarsimp?, rule conjI, clarsimp, rule sym, rule ccontr, force)+
   apply force
  apply (auto simp: ghost_relation_def ups_of_heap_def cns_of_heap_def pt_types_of_heap_def in_omonad
              split: option.splits Structures_A.kernel_object.splits
                     arch_kernel_obj.splits if_split_asm)[1]
  done

end

end
