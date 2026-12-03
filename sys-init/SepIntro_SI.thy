(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(* Introducing separation logic assertions from a concrete capDL state.

   The lemmas in capDL-api and sys-init mostly go from a separation assertion to facts about the
   state. To show that such an assertion holds in a given state, e.g. to provide a witness for
   the precondition of the system initialiser, we need the other direction.

   The arrows of the capDL separation logic describe their footprint exactly. We therefore
   introduce them on the restriction of the projected state to that footprint
   (sep_state_restrict), compose these restrictions for separating conjunctions, and
   frame off the rest of the state at the end (sep_conj_restrict_frameI). *)

theory SepIntro_SI
  imports
    RootTask_SI
begin

(* The part of a sep_state that consists of the heap entries in A and the IRQ entries in I. *)
definition sep_state_restrict ::
  "(cdl_object_id \<times> cdl_component_id) set \<Rightarrow> cdl_irq set \<Rightarrow> sep_state \<Rightarrow> sep_state"
  where
  "sep_state_restrict A I \<sigma> \<equiv> SepState (sep_heap \<sigma> |` A) (sep_irq_node \<sigma> |` I)"

lemma sep_heap_sep_state_restrict[simp]:
  "sep_heap (sep_state_restrict A I \<sigma>) = sep_heap \<sigma> |` A"
  by (simp add: sep_state_restrict_def)

lemma sep_irq_node_sep_state_restrict[simp]:
  "sep_irq_node (sep_state_restrict A I \<sigma>) = sep_irq_node \<sigma> |` I"
  by (simp add: sep_state_restrict_def)

lemma sep_state_eqI:
  "\<lbrakk> sep_heap \<sigma> = sep_heap \<sigma>'; sep_irq_node \<sigma> = sep_irq_node \<sigma>' \<rbrakk> \<Longrightarrow> \<sigma> = \<sigma>'"
  by (cases \<sigma>, cases \<sigma>') simp

lemma sep_state_restrict_UNIV[simp]:
  "sep_state_restrict UNIV UNIV \<sigma> = \<sigma>"
  by (rule sep_state_eqI; simp)

lemma sep_state_restrict_empty[simp]:
  "sep_state_restrict {} {} \<sigma> = 0"
  by (simp add: sep_state_restrict_def zero_sep_state_def)

lemma sep_state_restrict_disj:
  "\<lbrakk> A \<inter> B = {}; I \<inter> J = {} \<rbrakk> \<Longrightarrow> sep_state_restrict A I \<sigma> ## sep_state_restrict B J \<sigma>"
  by (auto simp: sep_disj_sep_state_def sep_state_disj_def map_disj_def)

(* FIXME: replace restrict_map_remerge in Map_Extra with this lemma; the disjointness assumption
   there is not needed. *)
lemma restrict_map_add_Un:
  "m |` A ++ m |` B = m |` (A \<union> B)"
  by (rule ext) (simp add: map_add_def restrict_map_def split: option.splits)

lemma sep_state_restrict_add:
  "sep_state_restrict A I \<sigma> + sep_state_restrict B J \<sigma> = sep_state_restrict (A \<union> B) (I \<union> J) \<sigma>"
  by (rule sep_state_eqI; simp add: plus_sep_state_def sep_state_add_def restrict_map_add_Un)


section \<open>Separating conjunction\<close>

lemma sep_conj_restrictI:
  "\<lbrakk> P (sep_state_restrict A I \<sigma>); Q (sep_state_restrict B J \<sigma>); A \<inter> B = {}; I \<inter> J = {} \<rbrakk> \<Longrightarrow>
   (P \<and>* Q) (sep_state_restrict (A \<union> B) (I \<union> J) \<sigma>)"
  unfolding sep_state_restrict_add[symmetric]
  by (rule sep_conjI[OF _ _ sep_state_restrict_disj refl])

(* The final step: frame off everything outside the footprint. *)
lemma sep_conj_restrict_frameI:
  "P (sep_state_restrict A I \<sigma>) \<Longrightarrow> (P \<and>* (=) (sep_state_restrict (- A) (- I) \<sigma>)) \<sigma>"
  by (drule sep_conj_restrictI[where B="- A" and J="- I" and Q="(=) (sep_state_restrict _ _ \<sigma>)"];
      simp)

lemma sep_conj_restrict_sep_trueI:
  "P (sep_state_restrict A I \<sigma>) \<Longrightarrow> (P \<and>* sep_true) \<sigma>"
  by (drule sep_conj_restrict_frameI) (erule sep_conj_impl; simp)

lemma sep_map_set_conj_restrictI:
  "\<lbrakk> finite X; \<And>x. x \<in> X \<Longrightarrow> P x (sep_state_restrict (A x) (I x) \<sigma>);
     \<And>x y. \<lbrakk> x \<in> X; y \<in> X; x \<noteq> y \<rbrakk> \<Longrightarrow> A x \<inter> A y = {} \<and> I x \<inter> I y = {} \<rbrakk> \<Longrightarrow>
   sep_map_set_conj P X (sep_state_restrict (\<Union>x\<in>X. A x) (\<Union>x\<in>X. I x) \<sigma>)"
proof (induct rule: finite_induct)
  case empty
  then show ?case by (simp add: sep_empty_def)
next
  case (insert x F)
  then have "A x \<inter> (\<Union>y\<in>F. A y) = {}" "I x \<inter> (\<Union>y\<in>F. I y) = {}"
    by blast+
  with insert show ?case
    by (simp add: sep_conj_restrictI)
qed


(* sep_conj_restrict_heapI and its relatives build up the footprint in the same shape as the
   assertion: P \<and>* Q \<and>* R gets the footprint A \<union> (B \<union> C). Footprints that are written without
   this nesting can be brought into that form with Un_assoc.

   Most assertions do not mention IRQs. These variants keep the IRQ footprint empty. *)
lemma sep_conj_restrict_heapI:
  "\<lbrakk> P (sep_state_restrict A {} \<sigma>); Q (sep_state_restrict B {} \<sigma>); A \<inter> B = {} \<rbrakk> \<Longrightarrow>
   (P \<and>* Q) (sep_state_restrict (A \<union> B) {} \<sigma>)"
  by (drule (1) sep_conj_restrictI; simp)

lemma sep_map_set_conj_restrict_heapI:
  "\<lbrakk> finite X; \<And>x. x \<in> X \<Longrightarrow> P x (sep_state_restrict (A x) {} \<sigma>);
     \<And>x y. \<lbrakk> x \<in> X; y \<in> X; x \<noteq> y \<rbrakk> \<Longrightarrow> A x \<inter> A y = {} \<rbrakk> \<Longrightarrow>
   sep_map_set_conj P X (sep_state_restrict (\<Union>x\<in>X. A x) {} \<sigma>)"
  by (drule sep_map_set_conj_restrictI[where I="\<lambda>_. {}" and A=A and P=P and \<sigma>=\<sigma>]; simp)


section \<open>Arrows\<close>

lemma sep_heap_sep_state_projection:
  "sep_heap (sep_state_projection s) (p, c) = map_option (object_project c) (cdl_objects s p)"
  by (simp add: sep_state_projection_def)

lemma sep_irq_node_sep_state_projection:
  "sep_irq_node (sep_state_projection s) irq = Some (cdl_irq_node s irq)"
  by (simp add: sep_state_projection_def)

(* All other object arrows are instances of sep_map_general. The object in the state only has
   to agree with the object in the assertion on the components the arrow talks about. *)
lemma sep_map_general_restrictI:
  "\<lbrakk> cdl_objects s p = Some obj'; \<And>c. c \<in> cmps \<Longrightarrow> object_project c obj' = object_project c obj \<rbrakk> \<Longrightarrow>
   sep_map_general p obj cmps (sep_state_restrict ({p} \<times> cmps) {} (sep_state_projection s))"
  by (auto simp: sep_map_general_def object_to_sep_state_def restrict_map_def
                 sep_heap_sep_state_projection)

lemma sep_map_o_restrictI:
  "\<lbrakk> cdl_objects s p = Some obj'; object_clean obj' = object_clean obj \<rbrakk> \<Longrightarrow>
   (p \<mapsto>o obj) (sep_state_restrict ({p} \<times> UNIV) {} (sep_state_projection s))"
  unfolding sep_map_o_def
  by (erule sep_map_general_restrictI)
     (simp add: object_project_def split: cdl_component_id.splits)

lemma sep_map_f_restrictI:
  "\<lbrakk> cdl_objects s p = Some obj';
     object_wipe_slots (object_clean obj') = object_wipe_slots (object_clean obj) \<rbrakk> \<Longrightarrow>
   (p \<mapsto>f obj) (sep_state_restrict {(p, Fields)} {} (sep_state_projection s))"
  unfolding sep_map_f_def
  by (drule sep_map_general_restrictI[where cmps="{Fields}" and obj=obj])
     (auto simp: object_project_def)

lemma sep_map_S'_restrictI:
  "\<lbrakk> cdl_objects s p = Some obj';
     \<And>slot. slot \<in> slots \<Longrightarrow>
            object_slots (object_clean obj') slot = object_slots (object_clean obj) slot \<rbrakk> \<Longrightarrow>
   ((p, slots) \<mapsto>S' obj) (sep_state_restrict ({p} \<times> Slot ` slots) {} (sep_state_projection s))"
  unfolding sep_map_S'_def
  by (auto intro!: sep_map_general_restrictI simp: object_project_def)

lemma sep_map_E_restrictI:
  "\<lbrakk> cdl_objects s p = Some obj';
     \<And>slot. slot \<notin> dom (object_slots obj) \<Longrightarrow> object_slots obj' slot = None \<rbrakk> \<Longrightarrow>
   (p \<mapsto>E obj) (sep_state_restrict ({p} \<times> Slot ` (UNIV - dom (object_slots obj))) {}
                                    (sep_state_projection s))"
  unfolding sep_map_E_def
  by (erule sep_map_S'_restrictI) (auto simp: object_slots_object_clean split: option.splits)

(* The cap arrow compares caps up to reset_cap_asid. *)
lemma sep_map_c_restrictI:
  "\<lbrakk> opt_cap (p, slot) s = Some cap'; reset_cap_asid cap' = reset_cap_asid cap \<rbrakk> \<Longrightarrow>
   ((p, slot) \<mapsto>c cap) (sep_state_restrict {(p, Slot slot)} {} (sep_state_projection s))"
  by (auto simp: sep_map_c_def_alt cap_to_sep_state_def cap_project_def restrict_map_def
                 sep_heap_sep_state_projection opt_cap_def slots_of_def object_project_def
                 object_slots_object_clean
          split: option.splits)

lemma sep_any_map_c_restrictI:
  "opt_cap (p, slot) s = Some cap \<Longrightarrow>
   ((p, slot) \<mapsto>c -) (sep_state_restrict {(p, Slot slot)} {} (sep_state_projection s))"
  unfolding sep_any_def
  by (blast intro: sep_map_c_restrictI)

lemma sep_map_irq_restrictI:
  "cdl_irq_node s irq = n \<Longrightarrow>
   (irq \<mapsto>irq n) (sep_state_restrict {} {irq} (sep_state_projection s))"
  by (auto simp: sep_map_irq_def restrict_map_def sep_irq_node_sep_state_projection)


section \<open>The objects of the system initialiser\<close>

(* The part of the heap that si_objects describes. *)
definition si_objects_footprint :: "(cdl_object_id \<times> cdl_component_id) set" where
  "si_objects_footprint \<equiv>
     {(si_tcb_id, Fields)} \<union>
     {(si_cnode_id, Fields)} \<union>
     {(si_tcb_id, Slot tcb_cspace_slot)} \<union>
     {(si_tcb_id, Slot tcb_pending_op_slot)} \<union>
     {(si_cnode_id, Slot (unat seL4_CapInitThreadCNode))} \<union>
     {(si_cnode_id, Slot (unat seL4_CapIRQControl))} \<union>
     {(si_cnode_id, Slot (unat seL4_CapInitThreadASIDPool))} \<union>
     {(si_asidpool_id, Fields)} \<union>
     (\<Union>offset \<in> {offset. offset < 2 ^ asid_low_bits}. {(si_asidpool_id, Slot offset)})"

lemma si_objects_footprint_ids:
  "(p, c) \<in> si_objects_footprint \<Longrightarrow> p = si_tcb_id \<or> p = si_cnode_id \<or> p = si_asidpool_id"
  by (auto simp: si_objects_footprint_def)

(* The only root CNode slots that si_objects talks about are slots of initial caps. *)
lemma si_objects_footprint_cnode_slots:
  "(si_cnode_id, Slot n) \<in> si_objects_footprint \<Longrightarrow> n < seL4_NumInitialCaps"
  using si_ids_distinct
  by (auto simp: si_objects_footprint_def seL4_CapInitThreadCNode_def seL4_CapIRQControl_def
                 seL4_CapInitThreadASIDPool_def seL4_NumInitialCaps_def)

lemma si_objects_restrictI:
  assumes tcb:
    "cdl_objects s si_tcb_id = Some (Tcb tcb)"
    "object_wipe_slots (object_clean (Tcb tcb)) = object_wipe_slots (object_clean root_tcb)"
    "opt_cap (si_tcb_id, tcb_cspace_slot) s = Some si_cspace_cap"
    "opt_cap (si_tcb_id, tcb_pending_op_slot) s = Some RunningCap"
  assumes cnode:
    "cdl_objects s si_cnode_id = Some (CNode cnode)"
    "cdl_cnode_size_bits cnode = si_cnode_size"
    "opt_cap (si_cnode_id, unat seL4_CapInitThreadCNode) s = Some si_cnode_cap"
    "opt_cap (si_cnode_id, unat seL4_CapIRQControl) s = Some IrqControlCap"
    "opt_cap (si_cnode_id, unat seL4_CapInitThreadASIDPool) s =
     Some (AsidPoolCap si_asidpool_id si_asidpool_base)"
  assumes asidpool:
    "cdl_objects s si_asidpool_id = Some (AsidPool pool)"
    "\<And>offset. offset < 2 ^ asid_low_bits \<Longrightarrow> cdl_asid_pool_caps pool offset \<noteq> None"
  shows
    "si_objects (sep_state_restrict si_objects_footprint {} (sep_state_projection s))"
proof -
  have ids: "si_tcb_id \<noteq> si_cnode_id" "si_tcb_id \<noteq> si_asidpool_id" "si_cnode_id \<noteq> si_asidpool_id"
    using tcb(1) cnode(1) asidpool(1)
    by auto
  have slots:
    "tcb_cspace_slot \<noteq> tcb_pending_op_slot"
    "seL4_CapIRQControl \<noteq> seL4_CapInitThreadCNode"
    "seL4_CapInitThreadASIDPool \<noteq> seL4_CapInitThreadCNode"
    "seL4_CapInitThreadASIDPool \<noteq> seL4_CapIRQControl"
    by (auto simp: tcb_cspace_slot_def tcb_pending_op_slot_def seL4_CapInitThreadCNode_def
                   seL4_CapIRQControl_def seL4_CapInitThreadASIDPool_def)
  have cnode_fields:
    "object_wipe_slots (object_clean (CNode cnode)) =
     object_wipe_slots (object_clean (CNode (empty_cnode si_cnode_size)))"
    using cnode(2)
    by (simp add: object_wipe_slots_def object_clean_def asid_reset_def intent_reset_def
                  update_slots_def empty_cnode_def)
  have pool_fields:
    "object_wipe_slots (object_clean (AsidPool pool)) =
     object_wipe_slots (object_clean (AsidPool empty_asid))"
    by (simp add: object_wipe_slots_def object_clean_def asid_reset_def intent_reset_def
                  update_slots_def)
  have pool_slots:
    "\<And>offset. offset < 2 ^ asid_low_bits \<Longrightarrow> \<exists>cap. opt_cap (si_asidpool_id, offset) s = Some cap"
    using asidpool
    by (auto simp: opt_cap_def slots_of_def object_slots_def)
  note fields =
    sep_map_f_restrictI[OF tcb(1,2)] sep_map_f_restrictI[OF cnode(1) cnode_fields]
    sep_map_f_restrictI[OF asidpool(1) pool_fields]
  note caps =
    tcb(3,4)[THEN sep_map_c_restrictI, OF refl]
    cnode(3,4,5)[THEN sep_map_c_restrictI, OF refl]
  show ?thesis
    unfolding si_objects_def si_asid_def si_objects_footprint_def Un_assoc
    by (intro sep_conj_restrict_heapI sep_map_set_conj_restrict_heapI fields caps)
       (auto simp: ids slots dest!: pool_slots intro: sep_any_map_c_restrictI)
qed

(* The part of the heap that si_irq_nodes describes. *)
definition si_irq_nodes_footprint ::
  "cdl_state \<Rightarrow> (cdl_object_id \<Rightarrow> cdl_object_id option) \<Rightarrow> (cdl_object_id \<times> cdl_component_id) set"
  where
  "si_irq_nodes_footprint spec t \<equiv>
     \<Union>irq \<in> used_irqs spec. {the (t (cdl_irq_node spec irq))} \<times> UNIV"

lemma si_irq_nodes_restrictI:
  assumes irqs:
    "\<And>irq. irq \<in> used_irqs spec \<Longrightarrow> cdl_irq_node s irq = the (t (cdl_irq_node spec irq))"
  assumes nodes:
    "\<And>irq. irq \<in> used_irqs spec \<Longrightarrow>
           cdl_objects s (the (t (cdl_irq_node spec irq))) = Some (IRQNode empty_irq_node)"
  assumes inj:
    "inj_on (\<lambda>irq. the (t (cdl_irq_node spec irq))) (used_irqs spec)"
  shows
    "si_irq_nodes spec t
       (sep_state_restrict (si_irq_nodes_footprint spec t) (used_irqs spec)
                           (sep_state_projection s))"
proof -
  have "si_irq_nodes spec t
          (sep_state_restrict
             (\<Union>irq \<in> used_irqs spec. {the (t (cdl_irq_node spec irq))} \<times> UNIV)
             (\<Union>irq \<in> used_irqs spec. {irq})
             (sep_state_projection s))"
    unfolding si_irq_nodes_def
    apply (rule sep_map_set_conj_restrictI)
      apply simp
     apply (rule sep_conj_restrictI[where A="{}" and J="{}", simplified])
      apply (rule sep_map_irq_restrictI)
      apply (erule irqs)
     apply (rule sep_map_o_restrictI[OF _ refl])
     apply (erule nodes)
    using inj
    apply (auto dest: inj_onD)
    done
  then show ?thesis
    by (simp add: si_irq_nodes_footprint_def)
qed

end
