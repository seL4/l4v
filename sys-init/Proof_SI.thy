(*
 * Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

theory Proof_SI
  imports
    CreateObjects_SI
    CreateIRQCaps_SI
    DuplicateCaps_SI
    InitVSpace_SI
    InitTCB_SI
    InitCSpace_SI
    InitIRQ_SI
    StartThreads_SI
begin

(* This isn't actually all the combinations, but enough of them for what I needed. *)
lemma object_types_distinct:
  "tcb_at x s     \<Longrightarrow> \<not> cnode_at x s"
  "table_at x s   \<Longrightarrow> \<not> cnode_at x s"
  "table_at x s   \<Longrightarrow> \<not> tcb_at x s"
  "capless_at x s \<Longrightarrow> \<not> cnode_at x s"
  "capless_at x s \<Longrightarrow> \<not> tcb_at x s"
  "capless_at x s \<Longrightarrow> \<not> table_at x s"
  "capless_at x s \<Longrightarrow> \<not> pt_at x s"
  "capless_at x s \<Longrightarrow> \<not> pd_at x s"
  "capless_at x s \<Longrightarrow> \<not> asidpool_at x s"
  by (clarsimp simp: object_at_def is_tcb_def is_cnode_def is_pd_def is_pt_def
                     is_ep_def is_ntfn_def is_asidpool_def is_frame_def is_vcpu_def
                     is_untyped_def | rule conjI |
      clarsimp split: cdl_object.splits)+

lemma real_objects_some_type:
  "well_formed spec \<Longrightarrow>
   {obj_id. real_object_at obj_id spec \<and>
       \<not> cnode_at obj_id spec \<and>
       \<not> tcb_at obj_id spec \<and>
       \<not> pt_at obj_id spec \<and>
       \<not> pd_at obj_id spec \<and>
       \<not> untyped_at obj_id spec \<and>
       \<not> ep_at obj_id spec \<and>
       \<not> ntfn_at obj_id spec \<and>
       \<not> frame_at obj_id spec \<and>
       \<not> vcpu_at obj_id spec} = {}"
  apply (clarsimp simp: real_object_at_def)
  apply (rename_tac p obj)
  apply (frule_tac obj_id=p in well_formed_asidpool_at)
  apply (rename_tac obj)
  apply (case_tac obj; clarsimp)
   apply (fastforce dest: well_formed_level_pt_cases)
  apply (clarsimp simp: object_at_def irq_nodes_def is_irq_node_def)
  done

lemma capdl_objects_by_parts:
  "well_formed spec \<Longrightarrow>
   (sep_map_set_conj P {obj_id. real_object_at obj_id spec}) =
   (sep_map_set_conj P {obj_id. cnode_at obj_id spec} \<and>*
    sep_map_set_conj P {obj_id. tcb_at obj_id spec} \<and>*
    sep_map_set_conj P {obj_id. table_at obj_id spec} \<and>*
    sep_map_set_conj P {obj_id. capless_at obj_id spec})"
  apply (rule sym)
  apply (subst (5) sep_map_set_conj_restrict [where t = "(\<lambda>obj. cnode_at obj spec)"], simp)
  apply (subst (6) sep_map_set_conj_restrict [where t = "(\<lambda>obj. tcb_at obj spec)"], simp)
  apply (subst (7) sep_map_set_conj_restrict [where t = "(\<lambda>obj. table_at obj spec)"], simp)
  apply (subst (8) sep_map_set_conj_restrict [where t = "(\<lambda>obj. capless_at obj spec)"], simp)
  apply (clarsimp simp: object_types_distinct real_object_not_irq_node real_objects_some_type
                  cong: rev_conj_cong)
  done

lemma objects_empty_by_parts:
  "well_formed spec \<Longrightarrow>
   (objects_empty spec t {obj_id. real_object_at obj_id spec}) =
   (objects_empty spec t {obj_id. cnode_at obj_id spec} \<and>*
    objects_empty spec t {obj_id. tcb_at obj_id spec} \<and>*
    objects_empty spec t {obj_id. table_at obj_id spec} \<and>*
    objects_empty spec t {obj_id. capless_at obj_id spec})"
  by (clarsimp simp: objects_empty_def capdl_objects_by_parts)

lemma objects_initialised_by_parts:
  "well_formed spec \<Longrightarrow>
   (objects_initialised spec t {obj_id. real_object_at obj_id spec}) =
   (objects_initialised spec t {obj_id. cnode_at obj_id spec} \<and>*
    objects_initialised spec t {obj_id. tcb_at obj_id spec} \<and>*
    objects_initialised spec t {obj_id. table_at obj_id spec} \<and>*
    objects_initialised spec t {obj_id. capless_at obj_id spec})"
  by (clarsimp simp: objects_initialised_def capdl_objects_by_parts)

lemma object_empty_object_initialised_capless:
  "capless_at obj_id spec \<Longrightarrow>
   object_empty spec t obj_id = object_initialised spec t obj_id"
  apply (rule ext)
  apply (clarsimp simp: object_empty_def object_initialised_def)
  apply (clarsimp simp: object_initialised_general_def object_default_state_def2)
  apply (fastforce simp: object_at_def update_slots_def object_initialised_state_def
                         object_default_state_def2 spec2s_def
                         is_ep_def is_ntfn_def is_asidpool_def
                         is_frame_def is_untyped_def is_vcpu_def cdl_frame.splits
                  split: cdl_object.splits)
  done

lemma objects_empty_objects_initialised_capless:
  "objects_empty spec t {obj_id. capless_at obj_id spec} =
   objects_initialised spec t {obj_id. capless_at obj_id spec}"
  apply (clarsimp simp: objects_empty_def objects_initialised_def)
  apply (rule sep.prod.cong, simp)
  apply (clarsimp simp: object_empty_object_initialised_capless)
  done

lemma valid_case_prod': (* FIXME: move to Monads *)
  "(\<And>x y. v = (x,y) \<Longrightarrow> \<lbrace>P x y\<rbrace> f x y \<lbrace>Q\<rbrace>) \<Longrightarrow> \<lbrace>P (fst v) (snd v)\<rbrace> case v of (x, y) \<Rightarrow> f x y \<lbrace>Q\<rbrace>"
  by (wpsimp | assumption)+

lemma le_list_all:
  "\<lbrakk>unat start < 2 ^ si_cnode_size; unat (end - 1) < 2 ^ si_cnode_size\<rbrakk>
   \<Longrightarrow> list_all (\<lambda>n. (n::32 word) < 2 ^ si_cnode_size) [start .e. end - 1]"
  apply (clarsimp simp: list_all_iff)
  apply (subst word_arith_power_alt)
  apply simp
  apply (metis (no_types) dual_order.strict_trans2 unat_less_2_si_cnode_size)
  done

lemma card_eq_lengthI: (* FIXME: move to Lib *)
  "\<lbrakk> set xs = ys; distinct xs \<rbrakk> \<Longrightarrow> length xs = card ys"
  by (induct xs arbitrary: ys; fastforce)

lemma length_filter_card: (* FIXME: move to Lib *)
  "\<lbrakk>s_list = sorted_list_of_set s; finite s\<rbrakk>
   \<Longrightarrow> length (filter P s_list) = card {x \<in> s. P x}"
  by (fastforce intro: card_eq_lengthI)

(* do not move to Lib, not a good interface *)
lemma the_map_of_zipE:
  "\<lbrakk> p \<in> set xs; length xs \<le> length ys; list_all P ys \<rbrakk> \<Longrightarrow> P (the (map_of (zip xs ys) p))"
  apply (induct xs arbitrary: ys; clarsimp)
  apply (metis (no_types, lifting) cons_set_intro length_Cons list.set_intros(2) list_all_spec
                                   the_map_of_zip_inR)
  done

(* do not move to Lib, not a good interface *)
lemma the_map_of_zipE':
  "\<lbrakk> p \<in> set xs; length xs \<le> length ys; list_all P (take (length xs) ys) \<rbrakk> \<Longrightarrow>
   P (the (map_of (zip xs ys) p))"
  apply (induct xs arbitrary: ys; clarsimp)
  apply (rename_tac ys, case_tac ys; clarsimp)
  done

lemma length_eq_set_eq: (* FIXME: move to Lib *)
  "\<lbrakk> set xs = set ys; distinct xs; distinct ys \<rbrakk> \<Longrightarrow> length xs = length ys"
  by (metis distinct_card)

lemma bij_betw_map_of':
  "\<lbrakk> set xs = S; distinct xs; distinct ys; length xs = length ys \<rbrakk> \<Longrightarrow>
  bij_betw (the \<circ> map_of (zip xs ys)) S  (set ys) "
  apply (clarsimp simp: comp_def bij_betw_def)
  apply (intro conjI)
   apply (rule map_of_zip_inj'; clarsimp)
  apply (clarsimp simp: image_def; rule set_eqI, rule iffI; clarsimp)
   apply (erule the_map_of_zipE'; clarsimp)
   apply (clarsimp simp: list_all_def)
  apply (metis Some_to_the distinct_Ex1 map_of_zip_nth nth_mem)
  done

lemma prod_bind_simp: (* FIXME: move to Lib *)
  "do (x, y) \<leftarrow> f; g x y od = do x \<leftarrow> f; g (fst x) (snd x) od"
  by monad_eq

lemma real_objects_are_objects[simp]:
  "{obj_id. real_object_at obj_id spec} \<subseteq> dom (cdl_objects spec)"
  by (metis (mono_tags) Collect_subset set_object_type(6))

lemma concat_snd_collect_children[simp]:
  "List.concat (map snd untyped_derivations) = collect_children untyped_derivations"
  by (induct untyped_derivations)
     (auto simp: collect_children_def)

definition
  "valid_boot_info_sizes ustart uend fstart fend \<equiv>
     unat ustart < 2 ^ si_cnode_size \<and>
     unat (uend - 1) < 2 ^ si_cnode_size \<and>
     unat fstart < 2 ^ si_cnode_size \<and>
     unat (fend - 1) < 2 ^ si_cnode_size \<and>
     uend \<noteq> 0 \<and> fend \<noteq> 0"

lemma valid_concat_regions_appends:
  "\<lbrakk>valid_concat_regions rg1 rg2; valid_concat_regions rg2 rg3;
    valid_concat_regions rg3 rg4; valid_concat_regions rg4 rg5\<rbrakk> \<Longrightarrow>
   valid_concat_regions rg1 (rg2 @2 rg3 @2 rg4 @2 rg5) \<and>
   valid_concat_regions rg2 (rg3 @2 rg4 @2 rg5) \<and> valid_concat_regions rg3 (rg4 @2 rg5) \<and>
   valid_region rg1 \<and> valid_region rg2 \<and> valid_region rg3 \<and> valid_region rg4 \<and> valid_region rg5"
  by auto

context begin

(* Name extraction is dodgy, does not work in local contexts/experiment *)
ML \<open>
fun unfold_head_const t ctxt  =
  let fun append s s' = s' ^ s;
      val fun_term = Term.head_of t;
  in
    if is_Const fun_term
    then
      (fun_term |> dest_Const |> fst |> append "_def" |>
       Proof_Context.get_thm ctxt |>
       single |>
       Method.unfold) ctxt
    else Method.fail
  end
\<close>

private method_setup unfold_head_const =
  \<open>Args.term >> unfold_head_const\<close>
  "Unfold const_def for terms of the form 'const args'"

private method no_k_bind_term for P = match (P) in "K_bind _" \<Rightarrow> \<open>fail\<close> \<bar> _ \<Rightarrow> \<open>succeed\<close>
private method no_k_bind = match conclusion in "g = g" for g \<Rightarrow> \<open>no_k_bind_term g, rule refl\<close>

private lemma prop_forward:
  "g = g \<Longrightarrow> \<lbrace>\<top>\<rbrace> f \<lbrace>\<lambda>rv s. rv = x\<rbrace> \<Longrightarrow> do x \<leftarrow> f; g x od = do f; g x od"
  using post_by_hoare
  by monad_eq fastforce

(*
  When a monad f returns a result x that is static (= does not depend on the state), then we can
  turn "do rv \<leftarrow> f; g rv od" into "do f; g x od" instead, where x is now a term that no longer
  depends on implicit monad state. This in turn means it can be simplified with assumptions without
  unfolding f in the overall goal.

  The following tactic attempts to find all such "bind" instances in the conclusion of the goal,
  unfolds the monad f locally, attempts to compute x by proving a Hoare triple that instantiates x,
  and substitutes the result back using the lemma "prop_forward" above.

  The construction "g = g" is the hook for preventing looping:
  The term "do f; g x od" stands for "bind f (K_bind (g x))". Using only "subst prop_forward" again
  would apply to the term we have just applied our method to. Extracting the second argument of the
  "bind" via "g = g" and checking "g" for the absence of "K_bind" as the head term allows us to
  fail in that case and skip that unification result for subst, moving on to the next matching
  instance in the overall conclusion. The check + unification backtrack is fast enough to work for
  larg-ish terms.

  Computing the result is done by trying wp (first without unfolding f, then with), then refl
  (resulting from the rv = x in the post condition of prop_forward), potentially after removing
  implications. This only finds relatively trivial static results, but is sufficient for here.
  wpsimp takes too long.

  We recurse the method into the unfolded f if wp itself was not successful, because multiple levels
  of unfolding might be needed.
*)
private method compute_result for f methods m =
  (* valid_case_prod' because we can't use wpsimp *)
  declaring valid_case_prod'[wp] in \<open>
    (wp | (unfold_head_const f, (wp | (m, wp)))),
    (intro impI)?\<close>

(* refl has to be outside "match", because "match" freezes schematics *)
private method extract_static_monad_result =
  changed \<open>
    subst prop_forward,
      no_k_bind,
      match conclusion in "valid _ f _" for f \<Rightarrow> \<open>compute_result f \<open>extract_static_monad_result+\<close>\<close>,
    rule refl\<close>

method extract_static_monad_results = (extract_static_monad_result+)[1]

end (* private method context *)

abbreviation
  "cdl_irq_map spec \<equiv> \<lambda>cdl_irq_id.
     if (\<exists>irq \<in> used_irqs spec. cdl_irq_node spec irq = cdl_irq_id) then Some cdl_irq_id else None"

lemma cdl_irq_map_triv_alloc':
  "\<lbrakk>((=) (cdl_irq_map spec) \<and>* R) t; irq \<in> used_irqs spec\<rbrakk> \<Longrightarrow>
   t (cdl_irq_node spec irq) = Some (cdl_irq_node spec irq)"
  apply (drule is_in_rangeD[where v="cdl_irq_node spec irq"])
   apply fastforce
  apply fastforce
  done

lemma cdl_irq_map_triv_alloc:
  "((=) (cdl_irq_map spec) \<and>* R) t \<Longrightarrow>
   \<forall>irq\<in>used_irqs spec. t (cdl_irq_node spec irq) = Some (cdl_irq_node spec irq)"
  by (clarsimp simp: cdl_irq_map_triv_alloc')

lemma sys_init_explicit:
  "\<lbrakk>well_formed spec;
    valid_untypeds (map fst untyped_derivations) untyped_cptrs ut_info untyped_caps;
    valid_derivations spec untyped_derivations untyped_map;
    obj_ids = sorted_list_of_set (dom (cdl_objects spec)); distinct obj_ids;
    real_ids = collect_children untyped_derivations;

    (\<And>* map (\<lambda>(parent, children).
                 (=) (aligned_allocations spec (Min (available_range (cap_of (untyped_map parent)))) children))
            untyped_derivations
     \<and>* (=) (cdl_irq_map spec)) t;
    set (collect_children untyped_derivations) = {obj_id . real_object_at obj_id spec};
    card (used_irqs spec) + length (collect_children untyped_derivations) = length obj_ids;

    bi_untypeds bootinfo = (ustart, uend);
    bi_free_slots bootinfo = (fstart, fend);
    valid_boot_info_sizes ustart uend fstart fend;

    untyped_list = used_untypeds (zip [ustart .e. uend - 1] (bi_untyped_information bootinfo))
                                 untyped_derivations;
    untyped_cptrs = map fst untyped_list; ut_info = map snd untyped_list;
    (fstart, fend) = free_cptrs;
    dup_caps = (map_of (zip_region [obj\<leftarrow>real_ids. cnode_or_tcb_at obj spec]
                                   (drop_region (length obj_ids) free_cptrs)));
    untyped_map = make_untyped_map (map fst untyped_derivations) untyped_cptrs
                                   ut_info untyped_caps;

    length_region real_free_cptrs = length real_ids;
    length_region irq_free_cptrs = card (used_irqs spec);
    length_region dup_cap_free_cptrs = length [obj\<leftarrow>real_ids. cnode_or_tcb_at obj spec];
    length_region shared_frame_cap_cptrs = card (\<Union>(set ` get_frame_caps spec ` {obj. pd_at obj spec}));
    valid_slot_region real_free_cptrs; fst real_free_cptrs = fst free_cptrs;
    valid_slot_region irq_free_cptrs; valid_concat_regions real_free_cptrs irq_free_cptrs;
    valid_slot_region dup_cap_free_cptrs; valid_concat_regions irq_free_cptrs dup_cap_free_cptrs;
    valid_slot_region shared_frame_cap_cptrs; valid_concat_regions dup_cap_free_cptrs shared_frame_cap_cptrs;
    valid_slot_region remaining_cptrs; valid_concat_regions shared_frame_cap_cptrs remaining_cptrs;
    free_cptrs =
      real_free_cptrs @2 irq_free_cptrs @2 dup_cap_free_cptrs @2 shared_frame_cap_cptrs @2
      remaining_cptrs
   \<rbrakk> \<Longrightarrow>
   \<lbrace>\<guillemotleft>(\<And>* (cptr, cap) \<in> set (zip untyped_cptrs untyped_caps). (si_cnode_id, unat cptr) \<mapsto>c cap) \<and>*
     (\<And>* cptr \<in> set_region real_free_cptrs. (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
     (\<And>* cptr \<in> set_region irq_free_cptrs. (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
     (\<And>* cptr \<in> set_region dup_cap_free_cptrs. (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
     (\<And>* cptr \<in> set_region remaining_cptrs. (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
     (SETSEPCONJ obj_id:set (collect_children untyped_derivations). the (t obj_id) \<mapsto>o Untyped) \<and>*
     si_objects \<and>*
     si_irq_nodes spec \<and>*
     (SETSEPCONJ pd_id | pd_at pd_id spec.
       frame_duplicates_empty (make_frame_cap_map real_ids (shared_frame_cap_cptrs @2 remaining_cptrs) spec)
                              pd_id spec) \<and>*
     R\<guillemotright>\<rbrace>
    init_system spec bootinfo untyped_derivations
    \<lbrace>\<lambda>_ s.
      \<guillemotleft>objects_initialised spec t {obj_id. real_object_at obj_id spec} \<and>*
       irqs_initialised spec t (used_irqs spec) \<and>*
       (\<And>* cptr\<in>set_region (real_free_cptrs @2 irq_free_cptrs).
         (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
       si_caps_at t dup_caps spec False {obj_id. cnode_or_tcb_at obj_id spec} \<and>*
       si_objects \<and>*
       (SETSEPCONJ cptr:set_region remaining_cptrs. (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
       (\<And>* map2 (\<lambda>slot. on_depleted_untyped_cap (sep_map_c (si_cnode_id, unat slot))) untyped_cptrs untyped_caps) \<and>*
       (SETSEPCONJ pd_id | pd_at pd_id spec.
         frame_duplicates_copied (make_frame_cap_map real_ids (shared_frame_cap_cptrs @2 remaining_cptrs) spec)
                                 pd_id spec t) \<and>*
       R\<guillemotright> s \<rbrace>"
  apply (clarsimp simp: valid_boot_info_sizes_def)
  apply (prop_tac "length (collect_children untyped_derivations) =
                   length (filter (\<lambda>obj. real_object_at obj spec) obj_ids)")
   apply (rule length_eq_set_eq; clarsimp simp: distinct_collection)
  apply (frule (1) le_list_all [where start = ustart])
  apply (frule (1) le_list_all [where start = fstart and ?end = fend])
  apply (frule well_formed_objects_card)
  apply (insert distinct_card [symmetric, where xs ="[obj\<leftarrow>obj_ids . cnode_or_tcb_at obj spec]"], simp)
  apply (clarsimp simp: init_system_def prod_bind_simp)
  apply (frule (3) valid_concat_regions_appends, (erule conjE)+)
  apply (frule cdl_irq_map_triv_alloc[simplified sep_conj_commute])
  apply extract_static_monad_results
  apply (clarsimp simp: well_formed_spec_used_irqs_compute parse_bootinfo_def)
  apply (subst create_objects_used_untypeds[symmetric])
  apply (wp sep_wp:
                 start_threads_sep[where t=t] init_cspace_sep[where t=t and free_cptrs=free_cptrs]
                 init_tcbs_sep[where t=t] init_vspace_sep[where t=t] init_pd_asids_sep[where t=t]
                 init_irqs_sep[where t=t and dev=False] duplicate_caps_sep'[where t=t and dev=False]
                 create_irq_caps_sep'[where t=t and spec = spec])
   apply (wp add: sep_lift_generic[OF
                  create_objects_sep'[where t=t and R'="(=) (cdl_irq_map spec)" and
                                            untyped_slots=untyped_cptrs and
                                            untyped_caps=untyped_caps and dev=False and
                                            untyped_map=untyped_map,
                                            simplified sep_wp_simp], simplified])+
  apply (clarsimp simp: objects_initialised_by_parts objects_empty_by_parts
                        objects_empty_objects_initialised_capless distinct_zipI1
                        sep_list_conj_sep_map_set_conj distinct_length_filter'
                        valid_untypeds_def distinct_collection valid_concat_regions_empty_first
                        drop_region_all)
  apply (intro conjI allI impI pred_conjI | sep_cancel+)+
     apply (erule list_all_fst_used_untypeds_zip)
    apply (fastforce simp: ran_def elim: well_formed_object_domain)
   apply (clarsimp simp: valid_slot_region_append)
  apply (intro conjI allI impI pred_conjI | sep_cancel+ | clarsimp)+
       apply (rule bij_betw_map_of'[simplified comp_def]; clarsimp simp: distinct_collection)
      apply blast
     apply (rule the_map_of_zipE)
       apply (metis pd_at_is_real)
      apply clarsimp
     apply clarsimp
    apply blast
   apply blast
  apply blast
  done

(**************************************************
 * The top level lemma for system initialisation. *
 **************************************************)

definition valid_boot_info where
  "valid_boot_info bootinfo spec untyped_derivations t \<equiv> \<lambda>s.
  \<exists>untyped_caps untyped_map fstart fend ustart uend untyped_list obj_ids real_obj_ids
   (real_free_cptrs :: bi_slot_region)
   (irq_free_cptrs :: bi_slot_region)
   (dup_cap_free_cptrs :: bi_slot_region)
   (shared_frame_cap_cptrs :: bi_slot_region)
   (remaining_cptrs :: bi_slot_region).
    ((\<And>* (cptr, cap) \<in> set (zip (map fst untyped_list) untyped_caps).
         (si_cnode_id, unat cptr) \<mapsto>c cap) \<and>*
     (\<And>* cptr \<in> set_region real_free_cptrs. (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
     (\<And>* cptr \<in> set_region irq_free_cptrs. (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
     (\<And>* cptr \<in> set_region dup_cap_free_cptrs. (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
     (\<And>* cptr \<in> set_region remaining_cptrs. (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
     (SETSEPCONJ obj_id:set (collect_children untyped_derivations). the (t obj_id) \<mapsto>o Untyped) \<and>*
     si_objects \<and>*
     si_irq_nodes spec \<and>*
     (SETSEPCONJ pd_id | pd_at pd_id spec.
       frame_duplicates_empty (make_frame_cap_map real_obj_ids (shared_frame_cap_cptrs @2 remaining_cptrs)
                                                  spec)
                              pd_id spec)) s \<and>
     obj_ids = sorted_list_of_set (dom (cdl_objects spec)) \<and>
     real_obj_ids = collect_children untyped_derivations \<and>
     bi_untypeds bootinfo = (ustart, uend) \<and>
     bi_free_slots bootinfo = (fstart, fend) \<and>
     valid_boot_info_sizes ustart uend fstart fend \<and>
     untyped_list = used_untypeds (zip [ustart .e. uend - 1] (bi_untyped_information bootinfo))
                                  untyped_derivations \<and>
     valid_untypeds (map fst untyped_derivations) (map fst untyped_list) (map snd untyped_list)
                    untyped_caps \<and>
     valid_derivations spec untyped_derivations untyped_map \<and>
     untyped_map = make_untyped_map (map fst untyped_derivations) (map fst untyped_list)
                                    (map snd untyped_list) untyped_caps \<and>
     ((\<And>* map (\<lambda>(parent, children).
                 (=) (aligned_allocations spec (Min (available_range (cap_of (untyped_map parent)))) children))
              untyped_derivations
       \<and>* (=) (cdl_irq_map spec)) t) \<and>
     set (collect_children untyped_derivations) = {obj_id . real_object_at obj_id spec} \<and>
     card (used_irqs spec) + length (collect_children untyped_derivations) = length obj_ids \<and>
     length_region real_free_cptrs = length real_obj_ids \<and>
     length_region irq_free_cptrs = card (used_irqs spec) \<and>
     length_region dup_cap_free_cptrs = length [obj\<leftarrow>real_obj_ids. cnode_or_tcb_at obj spec] \<and>
     length_region shared_frame_cap_cptrs = card (\<Union>(set ` get_frame_caps spec ` {obj. pd_at obj spec})) \<and>
     (fstart, fend) =
            real_free_cptrs @2
            irq_free_cptrs @2
            dup_cap_free_cptrs @2
            shared_frame_cap_cptrs @2 remaining_cptrs \<and>
     valid_slot_region real_free_cptrs \<and> fst real_free_cptrs = fstart \<and>
     valid_slot_region irq_free_cptrs \<and> valid_concat_regions real_free_cptrs irq_free_cptrs \<and>
     valid_slot_region dup_cap_free_cptrs \<and> valid_concat_regions irq_free_cptrs dup_cap_free_cptrs \<and>
     valid_slot_region shared_frame_cap_cptrs \<and> valid_concat_regions dup_cap_free_cptrs shared_frame_cap_cptrs \<and>
     valid_slot_region remaining_cptrs \<and> valid_concat_regions shared_frame_cap_cptrs remaining_cptrs"

definition si_final_objects ::
  "cdl_state \<Rightarrow> (cdl_object_id \<Rightarrow> cdl_object_id option) \<Rightarrow> sep_pred"
  where
  "si_final_objects spec t \<equiv> \<lambda>s.
   \<exists>dup_caps (untyped_cptrs::32 word list) (free_cptrs::32 word list) untyped_caps.
    ((\<And>*  cptr \<in> set (take (card (dom (cdl_objects spec))) free_cptrs).
          (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
     (\<And>*  cptr \<in> set (drop (card (dom (cdl_objects spec)) +
                             card ({obj_id. cnode_or_tcb_at obj_id spec}) +
                             card (\<Union>(set ` get_frame_caps spec ` {obj_id. pd_at obj_id spec})))
                            free_cptrs).
          (si_cnode_id, unat cptr) \<mapsto>c NullCap) \<and>*
     (\<And>* map2 (\<lambda>x. on_depleted_untyped_cap (sep_map_c (si_cnode_id, unat x))) untyped_cptrs untyped_caps) \<and>*
     (\<And>*  obj_id \<in> {obj_id. cnode_or_tcb_at obj_id spec}. (si_cap_at t dup_caps spec False obj_id)) \<and>*
      si_objects) s"

lemma sys_init:
  "\<lbrakk>well_formed spec;
    obj_ids = sorted_list_of_set (dom (cdl_objects spec));
    real_obj_ids = collect_children untyped_derivations\<rbrakk> \<Longrightarrow>
   \<lbrace>\<guillemotleft>valid_boot_info bootinfo spec untyped_derivations t \<and>* R\<guillemotright>\<rbrace>
   init_system spec bootinfo untyped_derivations
   \<lbrace>\<lambda>_ s.
    \<guillemotleft>objects_initialised spec t {obj_id. real_object_at obj_id spec} \<and>*
     irqs_initialised spec t (used_irqs spec) \<and>*
     si_final_objects spec t \<and>*
     (EXS map. (SETSEPCONJ pd_id | pd_at pd_id spec. frame_duplicates_copied map pd_id spec t)) \<and>*
     R\<guillemotright> s \<rbrace>"
  apply (insert distinct_card [where xs = "[obj\<leftarrow>real_obj_ids . cnode_or_tcb_at obj spec]"], simp)
  apply (clarsimp simp: valid_boot_info_def si_final_objects_def
                        sep_conj_exists sep_conj_assoc
              simp del: split_paired_Ex)
  apply (subst ex_conj_increase)+
  apply (rule hoare_ex_pre)+
  apply (rule hoare_grab_asm)+
  apply (rename_tac
           untyped_caps fend ustart uend real_free_cptrs irq_free_cptrs
           dup_cap_free_cptrs shared_frame_cap_cptrs remaining_cptrs)
  apply (rule hoare_chain)
    apply (rule sys_init_explicit[where obj_ids="sorted_list_of_set (dom (cdl_objects spec))"
                                        and t=t and R=R];
           assumption?)
              apply (solves \<open>simp\<close>)+
    apply (subst fst_conv)
    apply clarsimp
   apply (frule (3) valid_concat_regions_appends, (erule conjE)+)
   apply (simp add: length_filter_card)
  apply (simp add: si_objects_extra_caps_def si_caps_at_def distinct_collection
                   sep_conj_exists sep_conj_assoc)
  apply (rule_tac x="map_of (zip_region [obj \<leftarrow> real_obj_ids. cnode_or_tcb_at obj spec] dup_cap_free_cptrs)"
         in exI)
  apply (rule_tac x="map fst (used_untypeds (zip [ustart .e. uend - 1]
                                                 (bi_untyped_information bootinfo))
                                            untyped_derivations)"
                  in exI)
  apply (rule_tac x="list_region (fst real_free_cptrs, fend)" in exI)
  apply (rule_tac x=untyped_caps in exI)
  apply (rule_tac x="make_frame_cap_map real_obj_ids (shared_frame_cap_cptrs @2 remaining_cptrs) spec"
         in exI)
  apply (frule (3) valid_concat_regions_appends, (erule conjE)+)
  apply (clarsimp simp: sep_conj_ac)
  done

end
