(*
 * Copyright 2014, General Dynamics C4 Systems
 * Copyright 2026, Kry10
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

theory DeleteSimplified
imports AInvs.AInvsToplevel_AI
begin

section \<open>A simplified version of @{const rec_del}\<close>

text \<open>
  @{text rec_del_simplified} is @{const rec_del} with the following simplifications:
  \<^item> it has no check for cyclic Zombies in the finalisation loop;
  \<^item> the finalisation loop does not return a success flag and cleanup information to a caller that
    then empties the slot, but empties the slot itself when it finds that the cap is removable;
  \<^item> consequently, the finalisation loop does not need a separate function.

  This theory shows that the simplifications do not change behaviour:
  \<^item> unconditionally, every result of @{text rec_del_simplified} is a result of @{const rec_del},
    (see @{text rec_del_simplified_refines}), and
  \<^item> under the invariants, the two functions are equal (see @{text rec_del_rec_del_simplified}).

  The finalisation loop is the @{const CTEDeleteCall} case. @{const FinaliseSlotCall} is not used,
  and is covered by the final @{const fail} case.\<close>
function (sequential) rec_del_simplified :: "rec_del_call \<Rightarrow> (unit,'z::state_ext) p_monad" where
    "rec_del_simplified (CTEDeleteCall slot exposed) s =
       (doE
          cap \<leftarrow> without_preemption $ get_cap slot;
          if cap = NullCap
          then returnOk ()
          else (doE
            is_final \<leftarrow> without_preemption $ is_final_cap cap;
            (remainder, cleanup_info) \<leftarrow> without_preemption $ finalise_cap cap is_final;
            if cap_removeable remainder slot
            then without_preemption $ empty_slot slot cleanup_info
            else doE
              without_preemption $ set_cap remainder slot;
              rec_del_simplified (ReduceZombieCall remainder slot exposed);
              preemption_point;
              rec_del_simplified (CTEDeleteCall slot exposed)
            odE
          odE)
        odE) s"

  | "rec_del_simplified (ReduceZombieCall (Zombie ptr bits (Suc n)) slot False) s =
       (doE
          cn \<leftarrow> returnOk $ first_cslot_of (Zombie ptr bits (Suc n));
          assertE (cn \<noteq> slot);
          without_preemption $ cap_swap_for_delete cn slot
        odE) s"

  | "rec_del_simplified (ReduceZombieCall (Zombie ptr bits (Suc n)) slot True) s =
       (doE
          end_slot \<leftarrow> returnOk (ptr, nat_to_cref (zombie_cte_bits bits) n);
          rec_del_simplified (CTEDeleteCall end_slot False);
          new_cap \<leftarrow> without_preemption $ get_cap slot;
          if new_cap = Zombie ptr bits (Suc n)
          then without_preemption $ set_cap (Zombie ptr bits n) slot
          else assertE (new_cap = NullCap
                        \<or> is_zombie new_cap
                          \<and> first_cslot_of new_cap = slot
                          \<and> first_cslot_of (Zombie ptr bits (Suc n)) \<noteq> slot)
        odE) s"

  | "rec_del_simplified _ s = fail s"
  by pat_completeness auto

text \<open>
  Termination follows by the same argument as for @{const rec_del}
  (see @{thm rec_del_termination}).\<close>
termination rec_del_simplified
  apply (rule rec_del_simplified.termination[
                where R="inv_image rec_del_recset
                           (map_prod (case_rec_del_call FinaliseSlotCall FinaliseSlotCall
                                                        ReduceZombieCall) id)"])
     apply (rule wf_inv_image, rule rec_del_recset_wf)
    \<comment> \<open>CTEDeleteCall --> ReduceZombieCall\<close>
    apply (simp add: rec_del_recset_def wf_sum_def rdcall_finalise_ord_lift_def mlex_prod_def)
   \<comment> \<open>CTEDeleteCall --> CTEDeleteCall\<close>
   apply (case_tac exposed; simp)
    \<comment> \<open>exposed\<close>
    apply (simp add: rec_del_recset_def wf_sum_def rdcall_finalise_ord_lift_def mlex_prod_def)
    apply (rule disjI1, rule map_prod_split_imageI, clarsimp)
    apply (rename_tac oref cref exposed st1 fcap st2 is_final st3 pcap1 pcap2 st4 st5 st6 st7)
    apply (erule use_valid [OF _ preemption_point_caps_of_state])
    apply (case_tac pcap1; simp add: fail_def rec_del_simplified.psimps)
    apply (rename_tac word option nat)
    apply (case_tac nat; simp)
    apply (clarsimp simp: in_monad rec_del_simplified.psimps)
    apply (clarsimp simp: in_monad in_get_cap_cte_wp_at
                          cte_wp_at_caps_of_state rec_del_simplified.psimps
                   split: if_split_asm)
     apply (erule use_valid [OF _ set_cap_caps_of_state])+
     apply (case_tac fcap; clarsimp simp: fst_cte_ptrs_first_cte_of in_monad)
    apply (case_tac new_cap; simp add: is_cap_simps)
     apply (case_tac fcap; clarsimp simp: fst_cte_ptrs_first_cte_of)
    apply (case_tac fcap; clarsimp simp: fst_cte_ptrs_first_cte_of in_monad)
   \<comment> \<open>not exposed\<close>
   apply (simp add: rec_del_recset_def wf_sum_def rdcall_finalise_ord_lift_def mlex_prod_def)
   apply (rule disjI2, rule map_prod_split_imageI, clarsimp)
   apply (rename_tac oref cref exposed st1 fcap st2 is_final st3 pcap1 pcap2 st4 st5 st6 st7)
   apply (simp add: in_monad is_final_cap_def is_zombie_def)
   apply (erule use_valid [OF _ preemption_point_not_recursive_cspaces])
   apply (case_tac pcap1, simp_all add: fail_def rec_del_simplified.psimps)[1]
   apply (rename_tac word option nat)
   apply (case_tac nat, simp_all)
   apply (clarsimp simp: in_monad prod_eqI rec_del_simplified.psimps)
   apply (erule use_valid [OF _ cap_swap_fd_not_recursive])
   apply (frule use_valid [OF _ get_cap_cte_wp_at, simplified])
   apply (drule in_inv_by_hoareD [OF get_cap_inv], clarsimp)
   apply (erule use_valid[OF _ hoare_vcg_conj_lift[OF set_zombie_not_recursive
                                                      final_cap_still_at]])
   apply (frule use_valid [OF _ finalise_cap_cases])
    apply (fastforce simp add: cte_wp_at_eq_simp)
   apply clarsimp
   apply (case_tac fcap, simp_all add: fst_cte_ptrs_def)
     apply (clarsimp simp: in_monad cte_wp_at_caps_of_state fst_cte_ptrs_def
                    split: if_split_asm)
    apply (clarsimp simp: in_monad cte_wp_at_caps_of_state fst_cte_ptrs_def
                   split: if_split_asm)
    apply (frule(1) use_valid [OF _ unbind_notification_caps_of_state],
           frule(1) use_valid [OF _ suspend_thread_cap],
           frule(1) use_valid [OF _ prepare_thread_delete_thread_cap])
    apply clarsimp
    apply (erule use_valid [OF _ prepare_thread_delete_not_recursive])
    apply (erule use_valid [OF _ suspend_not_recursive])
    apply (erule use_valid [OF _ unbind_notification_not_recursive])
    apply simp
   apply (clarsimp simp: in_monad cte_wp_at_caps_of_state
                         fst_cte_ptrs_def zombie_cte_bits_def
                         tcb_cnode_index_def
                  split: option.split_asm)
  \<comment> \<open>ReduceZombieCall --> CTEDeleteCall\<close>
  apply (simp add: rec_del_recset_def wf_sum_def rdcall_finalise_ord_lift_def mlex_prod_def)
  done

lemmas rec_del_simplified_simps_ext = rec_del_simplified.simps[
                                        THEN ext[where f="rec_del_simplified args" for args]]

text \<open>The top-level delete operation, with @{const rec_del_simplified}.\<close>
definition cap_delete_simplified :: "cslot_ptr \<Rightarrow> (unit,'z::state_ext) p_monad" where
  "cap_delete_simplified slot \<equiv> rec_del_simplified (CTEDeleteCall slot True)"

subsection \<open>@{const rec_del_simplified} refines @{const rec_del}\<close>

text \<open>@{const empty_slot} does nothing if the slot is already empty.\<close>
lemma empty_slot_NullCap:
  assumes "cte_wp_at ((=) cap.NullCap) slot s"
  shows "liftE (empty_slot slot info) s = returnOk () s"
  using assms get_cap_det2[of cap.NullCap s slot s]
  by (simp add: in_get_cap_cte_wp_at empty_slot_def liftE_def returnOk_def bind_def return_def)

lemma bindE_results_mono:
  assumes "\<And>rv s'. (Inr rv, s') \<in> fst (f s) \<Longrightarrow> fst (g rv s') \<subseteq> fst (g' rv s')"
  shows "fst ((f >>=E g) s) \<subseteq> fst ((f >>=E g') s)"
  using assms
  by (fastforce simp: in_bindE)

lemma bindE_liftME_results_mono:
  assumes "fst (f s) \<subseteq> fst (liftME (\<lambda>_. ()) f' s)"
  assumes "\<And>s'. (Inr (), s') \<in> fst (f s) \<Longrightarrow> fst (g s') \<subseteq> fst (g' s')"
  shows "fst ((f >>=E (\<lambda>_. g)) s) \<subseteq> fst ((f' >>=E (\<lambda>_. g')) s)"
  using assms
  by (fastforce simp: in_bindE liftME_def in_returnOk)

text \<open>
  Every result of @{const rec_del_simplified} is a result of @{const rec_del}, in any state.
  The two functions have different result types, so this is modulo the result of @{const rec_del},
  which its callers ignore.

  The functions behave differently only when an unexposed call finds a cyclic Zombie that is not
  removeable.
  \<^item> @{const rec_del} leaves the Zombie in the slot and returns.
  \<^item> @{const rec_del_simplified} carries on to the unexposed @{const ReduceZombieCall}, which fails
    its assertion that the Zombie is not cyclic, and so has no results. The equivalence proof below
    (@{text unexposed_cyclic_zombie_removeable}) shows that this situation does not arise under the
    invariants.

  Everywhere else, the difference is only in where @{const empty_slot} is called:
  \<^item> Except at the cyclic Zombie exit, the success flag of @{const FinaliseSlotCall} is
    @{const True}, so @{const CTEDeleteCall} in @{const rec_del} always calls @{const empty_slot}.
  \<^item> The recursive call in the finalisation loop is a tail call, so @{const empty_slot} can instead
    be called where the loop exits. When the loop exits because the slot contains
    @{const cap.NullCap}, @{const empty_slot} does nothing, so it is only needed when the cap is
    removeable.\<close>
theorem rec_del_simplified_refines:
  "fst (rec_del_simplified call s) \<subseteq> fst (liftME (\<lambda>_. ()) (rec_del call) s)"
proof (induct rule: rec_del_simplified.induct)
  case (1 slot exposed s)
  \<comment> \<open>@{const CTEDeleteCall} in @{const rec_del}, without its result\<close>
  have delete:
    "liftME (\<lambda>_. ()) (rec_del (CTEDeleteCall slot exposed)) =
     (doE x \<leftarrow> rec_del (FinaliseSlotCall slot exposed);
          without_preemption $ when (exposed \<or> fst x) $ empty_slot slot (snd x)
      odE)"
    by (simp add: rec_del_simps_ext(1) liftME_def bindE_assoc split_def)
  \<comment> \<open>An unexposed @{const ReduceZombieCall} for a cyclic Zombie fails\<close>
  have cyclic_fail: "rec_del_simplified (ReduceZombieCall rem slot False) = fail"
    if "cap_cyclic_zombie rem slot" "\<not>cap_removeable rem slot" for rem
    using that
    by (cases rem; simp add: cap_cyclic_zombie_def)
       (rename_tac p zb n, case_tac n; simp add: rec_del_simplified_simps_ext assertE_def)
  note loop = "1.hyps"(2)[unfolded delete]
  show ?case
    apply (subst rec_del_simplified_simps_ext(1))
    apply (subst delete, subst rec_del_simps_ext(2))
    apply (simp only: split_def bindE_assoc)
    apply (rule bindE_results_mono, rename_tac cap s')
    apply (case_tac "cap = cap.NullCap")
     \<comment> \<open>the slot is empty, so @{const empty_slot} does nothing\<close>
     apply (clarsimp simp: in_get_cap_cte_wp_at empty_slot_NullCap)
    apply (simp (no_asm_simp) only: if_False bindE_assoc)
    apply (rule bindE_results_mono)
    apply (rule bindE_results_mono, rename_tac fin s')
    apply (case_tac "cap_removeable (fst fin) slot")
     apply (simp (no_asm_simp))
    apply (simp (no_asm_simp) only: if_False)
    apply (case_tac "cap_cyclic_zombie (fst fin) slot \<and> \<not> exposed")
     \<comment> \<open>@{const rec_del} takes the cyclic Zombie exit, but @{const rec_del_simplified} fails\<close>
     apply (clarsimp simp: cyclic_fail in_bindE in_monad)
    \<comment> \<open>around the loop\<close>
    apply (simp (no_asm_simp) only: if_False bindE_assoc returnOk_bindE K_bind_def)
    apply (rule bindE_results_mono)
    apply (rule bindE_liftME_results_mono)
     apply (rule "1.hyps"(1); assumption)
    apply (rule bindE_results_mono)
    apply (rule loop; assumption)
    done
next
  case (2 ptr bits n slot s)
  show ?case
    by (simp add: rec_del_simps_ext liftME_def bindE_assoc)
next
  case (3 ptr bits n slot s)
  show ?case
    apply (subst rec_del_simplified_simps_ext(3), subst rec_del_simps_ext(4))
    apply (simp only: liftME_def bindE_assoc returnOk_bindE K_bind_def)
    apply (rule bindE_liftME_results_mono)
     apply (rule "3.hyps")
     apply (simp add: in_returnOk)
    apply simp
    done
qed (simp_all add: fail_def)

theorem cap_delete_simplified_refines:
  "fst (cap_delete_simplified slot s) \<subseteq> fst (cap_delete slot s)"
  unfolding cap_delete_def cap_delete_simplified_def
  using rec_del_simplified_refines[of "CTEDeleteCall slot True" s]
  by (simp add: liftME_def)

subsection \<open>Size constraints on CNode and Zombie caps\<close>

text \<open>
  The equivalence proof only needs an invariant that CNode and Zombie caps in the cspace have
  sensible sizes. This is a simple consequence of @{const valid_objs}, but is much easier to
  propagate through the equivalence proof than the full invariants.\<close>
definition zombie_wf :: "cap \<Rightarrow> bool" where
  "zombie_wf cap \<equiv>
     case cap of
         cap.Zombie p zb n \<Rightarrow> zombie_cte_bits zb < word_bits \<and> n \<le> 2 ^ zombie_cte_bits zb
       | cap.CNodeCap p bits guard \<Rightarrow> bits < word_bits
       | _ \<Rightarrow> True"

definition zombies_wf :: "'z::state_ext state \<Rightarrow> bool" where
  "zombies_wf s \<equiv> \<forall>cap \<in> ran (caps_of_state s). zombie_wf cap"

lemma valid_cap_zombie_wf:
  "s \<turnstile> cap \<Longrightarrow> zombie_wf cap"
  apply (clarsimp simp: zombie_wf_def split: cap.splits)
  apply (auto simp: valid_cap_def cap_aligned_def word_bits_def split: option.splits)
  done

lemma valid_objs_zombies_wf:
  "valid_objs s \<Longrightarrow> zombies_wf s"
  by (auto simp: zombies_wf_def ran_def intro: valid_cap_zombie_wf caps_of_state_valid_cap)

lemma invs_zombies_wf:
  "invs s \<Longrightarrow> zombies_wf s"
  by (simp add: valid_objs_zombies_wf invs_valid_objs)

lemma zombies_wfD:
  "\<lbrakk> zombies_wf s; cte_wp_at ((=) cap) p s \<rbrakk> \<Longrightarrow> zombie_wf cap"
  by (clarsimp simp: zombies_wf_def cte_wp_at_caps_of_state) blast

lemma zombies_wf_cte_wp_at:
  "zombies_wf s = (\<forall>p. \<not> cte_wp_at (\<lambda>c. \<not> zombie_wf c) p s)"
  by (fastforce simp: zombies_wf_def cte_wp_at_caps_of_state ran_def)

lemma zombie_wf_ran_upd:
  "\<lbrakk> \<forall>c \<in> ran cs. zombie_wf c; zombie_wf cap \<rbrakk> \<Longrightarrow> \<forall>c \<in> ran (cs(p \<mapsto> cap)). zombie_wf c"
  by (auto simp: ran_def)

lemma zombie_wf_NullCap[simp]:
  "zombie_wf cap.NullCap"
  by (simp add: zombie_wf_def)

lemma ran_swap_slots:
  "ran (cs \<circ> id(a := b, b := a)) = ran cs" (is "ran (cs \<circ> ?f) = _")
proof -
  have inv: "\<And>p. ?f (?f p) = p"
    by simp
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix c
    assume "c \<in> ran (cs \<circ> ?f)"
    then obtain p where "cs (?f p) = Some c"
      unfolding ran_def by auto
    then show "c \<in> ran cs"
      by (rule ranI)
  next
    fix c
    assume "c \<in> ran cs"
    then obtain p where "cs p = Some c"
      unfolding ran_def by auto
    then have "(cs \<circ> ?f) (?f p) = Some c"
      by (simp only: o_apply inv)
    then show "c \<in> ran (cs \<circ> ?f)"
      by (rule ranI)
  qed
qed

lemma set_cap_zombies_wf:
  "\<lbrace>zombies_wf and K (zombie_wf cap)\<rbrace> set_cap cap p \<lbrace>\<lambda>_. zombies_wf\<rbrace>"
  unfolding zombies_wf_def
  apply (wp set_cap_caps_of_state)
  apply (simp only: pred_conj_def K_def)
  apply (blast intro: zombie_wf_ran_upd[rule_format])
  done

lemma empty_slot_zombies_wf[wp]:
  "empty_slot slot opt \<lbrace>zombies_wf\<rbrace>"
  unfolding zombies_wf_def
  apply (wp empty_slot_caps_of_state)
  apply (blast intro: zombie_wf_ran_upd[rule_format] zombie_wf_NullCap)
  done

lemma cap_swap_for_delete_zombies_wf[wp]:
  "cap_swap_for_delete a b \<lbrace>zombies_wf\<rbrace>"
  unfolding zombies_wf_def
  apply (wp cap_swap_fd_caps_of_state)
  apply (simp only: ran_swap_slots)
  done

lemma preemption_point_zombies_wf[wp]:
  "preemption_point \<lbrace>zombies_wf\<rbrace>"
  unfolding zombies_wf_def
  by (rule preemption_point_caps_of_state)

lemma cap_delete_one_zombies_wf[wp]:
  "cap_delete_one p \<lbrace>zombies_wf\<rbrace>"
  unfolding zombies_wf_def
  apply (wp cap_delete_one_caps_of_state)
  apply (blast intro: zombie_wf_ran_upd[rule_format] zombie_wf_NullCap)
  done

lemma suspend_zombies_wf[wp]:
  "suspend t \<lbrace>zombies_wf\<rbrace>"
  unfolding zombies_wf_def
  apply (wp suspend_caps_of_state)
  apply (blast intro: zombie_wf_ran_upd[rule_format] zombie_wf_NullCap)
  done

lemma zombies_wf_lift:
  assumes "\<And>P. f \<lbrace>\<lambda>s. P (caps_of_state s)\<rbrace>"
  shows "f \<lbrace>zombies_wf\<rbrace>"
  unfolding zombies_wf_def
  by (rule assms)

lemma finalise_cap_helpers_zombies_wf[wp]:
  "cancel_all_ipc p \<lbrace>zombies_wf\<rbrace>"
  "cancel_all_signals p \<lbrace>zombies_wf\<rbrace>"
  "unbind_maybe_notification p \<lbrace>zombies_wf\<rbrace>"
  "unbind_notification t \<lbrace>zombies_wf\<rbrace>"
  "prepare_thread_delete t \<lbrace>zombies_wf\<rbrace>"
  by (rule zombies_wf_lift, wp prepare_thread_delete_caps_of_state)+

lemma finalise_cap_zombies_wf[wp]:
  "finalise_cap cap fin \<lbrace>zombies_wf\<rbrace>"
proof (cases "is_arch_cap cap")
  case True
  then show ?thesis
    apply (clarsimp simp: is_cap_simps)
    apply (simp only: zombies_wf_cte_wp_at[abs_def])
    apply (wp hoare_vcg_all_lift arch_finalise_cap_cte_wp_at)
    done
next
  case False
  then show ?thesis
    apply (cases cap; simp add: is_cap_simps)
    apply (wpsimp simp: deleting_irq_handler_def)+
    done
qed

lemma finalise_cap_zombie_wf_result:
  "\<lbrace>\<lambda>s. zombie_wf cap \<and> (fin \<longrightarrow> is_final_cap' cap s \<and> cte_wp_at ((=) cap) slot s)\<rbrace>
   finalise_cap cap fin
   \<lbrace>\<lambda>rv s. zombie_wf (fst rv)\<rbrace>"
proof (cases "is_arch_cap cap")
  case True
  show ?thesis
    apply (rule hoare_strengthen_post)
     apply (rule hoare_weaken_pre, rule finalise_cap_cases[where slot=slot])
     apply simp
    using True
    apply (auto simp: is_cap_simps fst_cte_ptrs_def)
    done
next
  case False
  then show ?thesis
    apply (cases cap; cases fin; simp add: is_cap_simps)
    apply (wpsimp wp: hoare_vcg_prop simp: comp_def zombie_wf_def word_bits_def)+
    done
qed

lemma rec_del_zombies_wf':
  "s \<turnstile> \<lbrace>zombies_wf\<rbrace> rec_del call \<lbrace>\<lambda>_. zombies_wf\<rbrace>, \<lbrace>\<lambda>_. zombies_wf\<rbrace>"
proof (induct rule: rec_del.induct, simp_all only: rec_del_fails)
  case (1 slot exposed s)
  show ?case
    apply (subst rec_del.simps)
    apply (simp only: split_def)
    apply (wp spec_strengthen_postE[OF "1.hyps"])
    apply simp
    done
next
  case (2 slot exposed s)
  show ?case
    apply (subst rec_del.simps)
    apply (simp only: split_def)
    apply (wp "2.hyps")
        apply (wp set_cap_zombies_wf)[1]
       apply (wp "2.hyps")
         apply (wp)[1]
        apply (simp only: simp_thms)
        apply (rule "2.hyps", assumption+)
       apply (wp set_cap_zombies_wf)
      apply (wp hoare_strengthen_post[OF hoare_vcg_conj_lift[OF finalise_cap_zombies_wf
                                           finalise_cap_zombie_wf_result[where slot=slot]]])
      apply (simp add: pred_conj_def)
     apply (wp | simp add: is_final_cap_def)+
    apply (wp get_cap_wp)
    apply (clarsimp simp: zombies_wfD)
    done
next
  case 3
  show ?case
    apply (simp | wp)+
    done
next
  case (4 ptr bits n slot s)
  show ?case
    apply (subst rec_del.simps)
    apply (wp set_cap_zombies_wf)
      apply (wp get_cap_wp)[1]
     apply (rule spec_strengthen_postE[OF "4.hyps"], assumption)
     apply (clarsimp simp: pred_conj_def)
     apply (drule (1) zombies_wfD)
     apply (simp add: zombie_wf_def)
    apply (wp | simp)+
    done
qed

lemmas rec_del_zombies_wf = use_spec(2)[OF rec_del_zombies_wf']

subsection \<open>Unexposed calls\<close>

text \<open>
  Unexposed calls of @{const rec_del} only come from the exposed @{const ReduceZombieCall} case,
  which calls @{term "CTEDeleteCall end_slot False"} on the last slot covered by a zombie.

  The @{term zombie_end_slot} predicate asserts that the slot is the last slot of some zombie cap.
  The zombie can be moved during the unexposed loop (by @{const cap_swap_for_delete}), but it stays
  in the cspace unchanged.\<close>
definition zombie_end_slot :: "cslot_ptr \<Rightarrow> 'z::state_ext state \<Rightarrow> bool" where
  "zombie_end_slot slot s \<equiv>
     \<exists>p zb n. slot = (p, nat_to_cref (zombie_cte_bits zb) n)
              \<and> Zombie p zb (Suc n) \<in> ran (caps_of_state s)"

lemma zombie_end_slotI:
  "cte_wp_at ((=) (cap.Zombie p zb (Suc n))) sl s
   \<Longrightarrow> zombie_end_slot (p, nat_to_cref (zombie_cte_bits zb) n) s"
  unfolding zombie_end_slot_def
  by (fastforce simp: cte_wp_at_caps_of_state)

lemma zombie_end_slotE:
  assumes "zombie_end_slot slot s"
  obtains p zb n sl where
    "slot = (p, nat_to_cref (zombie_cte_bits zb) n)"
    "cte_wp_at ((=) (cap.Zombie p zb (Suc n))) sl s"
proof -
  from assms obtain p zb n
    where slot: "slot = (p, nat_to_cref (zombie_cte_bits zb) n)"
      and "cap.Zombie p zb (Suc n) \<in> ran (caps_of_state s)"
    unfolding zombie_end_slot_def by blast
  then obtain sl where "caps_of_state s sl = Some (cap.Zombie p zb (Suc n))"
    unfolding ran_def by blast
  then have "cte_wp_at ((=) (cap.Zombie p zb (Suc n))) sl s"
    by (simp add: cte_wp_at_caps_of_state)
  with slot show ?thesis
    by (rule that)
qed

lemma final_cap_unique_slot:
  assumes fin: "is_final_cap' cap s"
  assumes cap: "cte_wp_at ((=) cap) slot s"
  assumes cap': "cte_wp_at ((=) cap') sl s"
  assumes refs: "gen_obj_refs cap' = gen_obj_refs cap" "gen_obj_refs cap \<noteq> {}"
  shows "sl = slot"
proof -
  let ?P = "\<lambda>c. gen_obj_refs cap \<inter> gen_obj_refs c \<noteq> {}"
  from fin obtain cref where cref: "\<And>cref'. cte_wp_at ?P cref' s = (cref' = cref)"
    unfolding is_final_cap'_def2 by blast
  have "cte_wp_at ?P slot s" "cte_wp_at ?P sl s"
    using cap cap' refs by (auto simp: cte_wp_at_caps_of_state)
  then show ?thesis
    by (simp add: cref)
qed

lemma nat_to_cref_replicate_False:
  "\<lbrakk> nat_to_cref ln n = replicate ln False; n < 2 ^ ln; ln < word_bits \<rbrakk> \<Longrightarrow> n = 0"
  apply (drule (1) unat_of_bl_nat_to_cref)
  apply (simp add: of_bl_rep_False[where bs="[]", simplified])
  done

text \<open>
  In an unexposed call, @{term finalise_cap} is called on the end slot of some zombie Z1. If the
  result of that call is some cyclic zombie Z2, then Z1 and Z2 must be the same zombie cap in the
  same slot. This is because zombies are final, and the slot is covered by both Z1 and Z2. Because
  the slot is both the end slot of Z1 and the first slot of Z2, the zombie count is one, and the
  zombie is therefore removable.\<close>
lemma unexposed_cyclic_zombie_removeable:
  assumes wf: "zombies_wf s"
  assumes end_slot: "zombie_end_slot slot s"
  assumes cap: "cte_wp_at ((=) cap) slot s"
  assumes fin: "(rv, s') \<in> fst (finalise_cap cap (is_final_cap' cap s) s)"
  assumes cyclic: "cap_cyclic_zombie (fst rv) slot"
  shows "cap_removeable (fst rv) slot"
proof -
  from end_slot obtain p zb n sl
    where slot: "slot = (p, nat_to_cref (zombie_cte_bits zb) n)"
      and z: "cte_wp_at ((=) (cap.Zombie p zb (Suc n))) sl s"
    by (rule zombie_end_slotE)
  let ?z = "cap.Zombie p zb (Suc n)"
  from cyclic obtain zb' m
    where rv: "fst rv = cap.Zombie p zb' m"
      and slot': "slot = (p, replicate (zombie_cte_bits zb') False)"
    using slot by auto
  have fin': "is_final_cap' cap s'" and refs: "gen_obj_refs (fst rv) = gen_obj_refs cap"
    using use_valid[OF fin finalise_cap_cases[where slot=slot]] cap rv
    by (auto simp: is_cap_simps)
  have cap': "cte_wp_at ((=) cap) slot s'"
    using fin cap by (rule use_valid[OF _ finalise_cap_equal_cap])
  have "cte_wp_at (\<lambda>cp. is_zombie cp \<and> ?z = cp) sl s"
    using z by (auto simp: cte_wp_at_caps_of_state is_cap_simps)
  with fin have "cte_wp_at (\<lambda>cp. is_zombie cp \<and> ?z = cp) sl s'"
    by (rule use_valid[OF _ finalise_cap_zombie_cap])
  then have z': "cte_wp_at ((=) ?z) sl s'"
    by (auto simp: cte_wp_at_caps_of_state)
  have "sl = slot"
    using fin' cap' z'
  proof (rule final_cap_unique_slot)
    show "gen_obj_refs ?z = gen_obj_refs cap"
      using refs rv by (simp add: gen_obj_refs_def)
    show "gen_obj_refs cap \<noteq> {}"
      using refs rv by (auto simp: gen_obj_refs_def)
  qed
  with z' cap' have "cap = ?z"
    by (clarsimp simp: cte_wp_at_caps_of_state)
  with fin rv have zb': "zb' = zb" and m: "m = Suc n"
    by (auto simp: in_monad)
  from wf z have "zombie_cte_bits zb < word_bits" "n < 2 ^ zombie_cte_bits zb"
    by (auto dest!: zombies_wfD simp: zombie_wf_def)
  moreover
  have "nat_to_cref (zombie_cte_bits zb) n = replicate (zombie_cte_bits zb) False"
    using slot slot' zb' by simp
  ultimately
  have "n = 0"
    by - (rule nat_to_cref_replicate_False)
  then show ?thesis
    using rv slot' m by simp
qed

text \<open>The unexposed loop preserves @{term zombie_end_slot}\<close>
lemma zombie_end_slot_lift:
  assumes "\<And>P. f \<lbrace>\<lambda>s. P (caps_of_state s)\<rbrace>"
  shows "f \<lbrace>zombie_end_slot slot\<rbrace>"
  unfolding zombie_end_slot_def
  by (rule assms)

lemma preemption_point_zombie_end_slot[wp]:
  "preemption_point \<lbrace>zombie_end_slot slot\<rbrace>"
  by (rule zombie_end_slot_lift, wp)

lemma cap_swap_for_delete_zombie_end_slot[wp]:
  "cap_swap_for_delete a b \<lbrace>zombie_end_slot slot\<rbrace>"
  unfolding zombie_end_slot_def
  apply (wp cap_swap_fd_caps_of_state)
  apply (simp only: ran_swap_slots)
  done

lemma rec_del_ReduceZombie_unexposed_zombie_end_slot:
  "\<lbrace>zombie_end_slot sl\<rbrace> rec_del (ReduceZombieCall cap slot False) \<lbrace>\<lambda>_. zombie_end_slot sl\<rbrace>, -"
proof (cases "\<exists>p zb n. cap = cap.Zombie p zb (Suc n)")
  case True
  then show ?thesis
    by (clarsimp simp: rec_del_simps_ext) wpsimp
next
  case False
  then show ?thesis
    apply (cases cap; simp add: rec_del_simps_ext; (solves wp)?)
    apply (rename_tac p zb n, case_tac n; simp add: rec_del_simps_ext)
    apply wp
    done
qed

lemma finalise_cap_set_cap_zombie_end_slot:
  assumes end_slot: "zombie_end_slot slot s"
  assumes cap: "cte_wp_at ((=) cap) slot s"
  assumes fin: "(rv, s') \<in> fst (finalise_cap cap fin s)"
  assumes set: "((), s'') \<in> fst (set_cap (fst rv) slot s')"
  shows "zombie_end_slot slot s''"
proof -
  from end_slot obtain p zb n sl
    where slot: "slot = (p, nat_to_cref (zombie_cte_bits zb) n)"
      and z: "cte_wp_at ((=) (cap.Zombie p zb (Suc n))) sl s"
    by (rule zombie_end_slotE)
  let ?z = "cap.Zombie p zb (Suc n)"
  have cap': "cte_wp_at ((=) cap) slot s'"
    using fin cap by (rule use_valid[OF _ finalise_cap_equal_cap])
  have "cte_wp_at (\<lambda>cp. is_zombie cp \<and> ?z = cp) sl s"
    using z by (auto simp: cte_wp_at_caps_of_state is_cap_simps)
  with fin have "cte_wp_at (\<lambda>cp. is_zombie cp \<and> ?z = cp) sl s'"
    by (rule use_valid[OF _ finalise_cap_zombie_cap])
  then have z': "cte_wp_at ((=) ?z) sl s'"
    by (auto simp: cte_wp_at_caps_of_state)
  have "fst rv = ?z" if "sl = slot"
  proof -
    from that z cap have "cap = ?z"
      by (clarsimp simp: cte_wp_at_caps_of_state)
    with fin show ?thesis
      by (auto simp: in_monad)
  qed
  with z' cap' have "cte_wp_at ((=) ?z) sl s''"
    by - (rule use_valid[OF set set_cap_cte_wp_at], auto simp: cte_wp_at_caps_of_state)
  then have "?z \<in> ran (caps_of_state s'')"
    by (auto simp: cte_wp_at_caps_of_state)
  with slot show ?thesis
    unfolding zombie_end_slot_def by blast
qed

subsection \<open>Equivalence of @{const rec_del} and @{const rec_del_simplified}\<close>

text \<open>
  The precondition for the equivalence. In addition to the size constraints on caps:
  \<^item> unexposed @{const CTEDeleteCall} and @{const FinaliseSlotCall} calls must be for the last
    slot of some Zombie in the cspace, which is how @{const rec_del} calls them, and
  \<^item> exposed @{const ReduceZombieCall} calls must be for the cap in the slot, as usual.\<close>
primrec rec_del_simplified_pre :: "rec_del_call \<Rightarrow> 'z::state_ext state \<Rightarrow> bool" where
    "rec_del_simplified_pre (CTEDeleteCall slot exposed) =
       (\<lambda>s. zombies_wf s \<and> (\<not>exposed \<longrightarrow> zombie_end_slot slot s))"
  | "rec_del_simplified_pre (FinaliseSlotCall slot exposed) =
       (\<lambda>s. zombies_wf s \<and> (\<not>exposed \<longrightarrow> zombie_end_slot slot s))"
  | "rec_del_simplified_pre (ReduceZombieCall cap slot exposed) =
       (\<lambda>s. zombies_wf s \<and> (exposed \<longrightarrow> cte_wp_at ((=) cap) slot s))"

lemma bindE_returnOk_unit:
  "(m >>=E (\<lambda>_. returnOk ())) = m"
  by simp

lemma in_liftME:
  "((Inr u, st) \<in> fst (liftME h f s)) = (\<exists>rv. u = h rv \<and> (Inr rv, st) \<in> fst (f s))"
  by (auto simp: liftME_def in_bindE in_returnOk)

lemma bindE_liftME_unit_cong:
  assumes eq: "liftME (\<lambda>_. ()) f s = f' s"
  assumes g: "\<And>rv st. (Inr rv, st) \<in> fst (f s) \<Longrightarrow> g st = g' st"
  shows "(f >>=E (\<lambda>_. g)) s = (f' >>=E (\<lambda>_. g')) s"
proof -
  have "(f >>=E (\<lambda>_. g)) s = (liftME (\<lambda>_. ()) f >>=E (\<lambda>_. g)) s"
    by (simp add: liftME_def bindE_assoc)
  also have "\<dots> = (liftME (\<lambda>_. ()) f >>=E (\<lambda>_. g')) s"
    by (rule bindE_apply_cong[OF refl]) (auto simp: in_liftME intro: g)
  also have "\<dots> = (f' >>=E (\<lambda>_. g')) s"
    by (rule bindE_apply_cong, rule eq, rule refl)
  finally show ?thesis .
qed

text \<open>
  The two functions have different result types, so the equivalence is up to the result:
  \<^item> for @{const CTEDeleteCall} and @{const ReduceZombieCall}, the result of @{const rec_del}
    is @{const undefined}, and the two functions are equal when it is discarded;
  \<^item> @{const FinaliseSlotCall} in @{const rec_del}, followed by what @{const CTEDeleteCall}
    does with its result, is @{const CTEDeleteCall} in @{const rec_del_simplified}.

  The differences between the two functions disappear for the following reasons:
  \<^item> The cyclic Zombie check in @{const rec_del} never fires, by
    @{thm unexposed_cyclic_zombie_removeable}.
  \<^item> Consequently, the success flag is always @{const True}, and @{const CTEDeleteCall} in
    @{const rec_del} always calls @{const empty_slot}.
  \<^item> The recursive call in the finalisation loop is a tail call, so @{const empty_slot} can
    instead be called where the loop exits. There are two exits. When the slot contains
    @{const cap.NullCap}, @{const empty_slot} does nothing, so it is only needed when the cap
    is removeable.\<close>
lemma rec_del_rec_del_simplified':
  "rec_del_simplified_pre call s \<Longrightarrow>
   case call of
       CTEDeleteCall slot exposed \<Rightarrow>
         liftME (\<lambda>_. ()) (rec_del call) s = rec_del_simplified call s
     | FinaliseSlotCall slot exposed \<Rightarrow>
         (doE (success, cleanup_info) \<leftarrow> rec_del call;
              without_preemption $ when (exposed \<or> success) $ empty_slot slot cleanup_info
          odE) s
         = rec_del_simplified (CTEDeleteCall slot exposed) s
     | ReduceZombieCall cap slot exposed \<Rightarrow>
         liftME (\<lambda>_. ()) (rec_del call) s
         = rec_del_simplified call s"
proof (induct rule: rec_del.induct;
       (solves \<open>simp add: rec_del_simps_ext(3,5-) rec_del_simplified_simps_ext(2,4-) liftME_def
                          bindE_assoc\<close>)?)
  case (1 slot exposed s)
  from "1.prems" have "rec_del_simplified_pre (FinaliseSlotCall slot exposed) s"
    by simp
  note finalise = "1.hyps"[OF this, simplified rec_del_call.case]
  have "liftME (\<lambda>_. ()) (rec_del (CTEDeleteCall slot exposed)) s
        = rec_del_simplified (CTEDeleteCall slot exposed) s"
    apply (subst rec_del_simps_ext(1))
    apply (simp only: liftME_def bindE_assoc returnOk_bindE K_bind_def bindE_returnOk_unit
                      split_def)
    apply (rule finalise[unfolded split_def])
    done
  then show ?case
    by (simp only: rec_del_call.case)
next
  case (2 slot exposed s)
  from "2.prems" have wf: "zombies_wf s" and end_slot: "\<not>exposed \<Longrightarrow> zombie_end_slot slot s"
    by auto

  \<comment> \<open>The cyclic Zombie check never fires:\<close>
  have not_cyclic: "exposed"
    if "cte_wp_at ((=) cap) slot s"
       "((rem, cleanup), s') \<in> fst (finalise_cap cap (is_final_cap' cap s) s)"
       "cap_cyclic_zombie rem slot"
       "\<not>cap_removeable rem slot"
    for cap rem cleanup s'
    using unexposed_cyclic_zombie_removeable[OF wf end_slot, where rv="(rem, cleanup)"] that
    by auto

  \<comment> \<open>The rest of the loop body is the same by induction:\<close>
  have tail:
    "(doE liftE (set_cap rem slot);
          rec_del (ReduceZombieCall rem slot exposed);
          preemption_point;
          (success, cleanup_info) \<leftarrow> rec_del (FinaliseSlotCall slot exposed);
          without_preemption $ when (exposed \<or> success) $ empty_slot slot cleanup_info
      odE) s' =
     (doE liftE (set_cap rem slot);
          rec_del_simplified (ReduceZombieCall rem slot exposed);
          preemption_point;
          rec_del_simplified (CTEDeleteCall slot exposed)
      odE) s'"
    if cap: "cte_wp_at ((=) cap) slot s" and
       not_null: "cap \<noteq> cap.NullCap" and
       fin: "((rem, cleanup), s') \<in> fst (finalise_cap cap (is_final_cap' cap s) s)" and
       cyclic: "cap_cyclic_zombie rem slot \<longrightarrow> exposed" and
       not_rem: "\<not>cap_removeable rem slot"
    for cap rem cleanup s'
  proof (rule bindE_apply_cong[OF refl], goal_cases)
    case (1 u s'')
    then have set: "((), s'') \<in> fst (set_cap rem slot s')"
      by simp
    \<comment> \<open>The path to the recursive calls, in the form the induction hypotheses want it:\<close>
    have get_cap: "(Inr cap, s) \<in> fst ((without_preemption $ get_cap slot) s)"
      using cap by (simp add: in_get_cap_cte_wp_at)
    have is_final:
      "(Inr (is_final_cap' cap s), s) \<in> fst ((without_preemption $ is_final_cap cap) s)"
      by (simp add: is_final_cap_def in_monad)
    have finalise:
      "(Inr (rem, cleanup), s')
       \<in> fst ((without_preemption $ finalise_cap cap (is_final_cap' cap s)) s)"
      using fin by simp
    have set_cap: "(Inr (), s'') \<in> fst ((without_preemption $ set_cap rem slot) s')"
      using set by simp
    have not_cyclic: "\<not> (cap_cyclic_zombie rem slot \<and> \<not> exposed)"
      using cyclic by simp
    note hyps = "2.hyps"[OF get_cap not_null is_final finalise, simplified fst_conv,
                         OF not_rem not_cyclic set_cap, simplified rec_del_call.case]
    \<comment> \<open>The precondition holds for the @{const ReduceZombieCall}:\<close>
    have cap': "cte_wp_at ((=) cap) slot s'"
      using fin cap by (rule use_valid[OF _ finalise_cap_equal_cap])
    have wf': "zombies_wf s'"
      using fin wf by (rule use_valid[OF _ finalise_cap_zombies_wf])
    have rem_wf: "zombie_wf rem"
      using use_valid[OF fin finalise_cap_zombie_wf_result[where slot=slot]] wf cap
      by (auto dest: zombies_wfD)
    have wf'': "zombies_wf s''"
      using use_valid[OF set set_cap_zombies_wf] wf' rem_wf by simp
    have rem_at: "cte_wp_at ((=) rem) slot s''"
      using use_valid[OF set set_cap_cte_wp_at[where p=slot and P="(=) rem"]] cap'
      by (auto simp: cte_wp_at_caps_of_state)
    have end_slot'': "zombie_end_slot slot s''" if "\<not>exposed"
      using finalise_cap_set_cap_zombie_end_slot[OF end_slot[OF that] cap fin] set by simp
    have "rec_del_simplified_pre (ReduceZombieCall rem slot exposed) s''"
      using wf'' rem_at by simp
    then have reduce_zombie_eq:
      "liftME (\<lambda>_. ()) (rec_del (ReduceZombieCall rem slot exposed)) s''
       = rec_del_simplified (ReduceZombieCall rem slot exposed) s''"
      by (rule hyps(1))
    show ?case
      unfolding K_bind_def
    proof (rule bindE_liftME_unit_cong, rule reduce_zombie_eq, goal_cases)
      case (1 r s3)
      note reduce_zombie = this
      show ?case
      proof (rule bindE_apply_cong[OF refl], goal_cases)
        case (1 r' s4)
        note preempt = this
        \<comment> \<open>The precondition holds again for the next iteration:\<close>
        have wf3: "zombies_wf s3"
          using reduce_zombie rec_del_zombies_wf wf'' by (rule use_validE_norm)
        have wf4: "zombies_wf s4"
          using preempt wf3 by (rule use_valid[OF _ preemption_point_zombies_wf])
        have end_slot4: "zombie_end_slot slot s4" if "\<not>exposed"
        proof -
          from that reduce_zombie
          have "(Inr r, s3) \<in> fst (rec_del (ReduceZombieCall rem slot False) s'')"
            by simp
          then have "zombie_end_slot slot s3"
            using rec_del_ReduceZombie_unexposed_zombie_end_slot end_slot''[OF that]
            by (rule use_validE_R)
          with preempt show ?thesis
            by (rule use_valid[OF _ preemption_point_zombie_end_slot])
        qed
        have "rec_del_simplified_pre (FinaliseSlotCall slot exposed) s4"
          using wf4 end_slot4 by simp
        with reduce_zombie preempt
        show ?case
          by (rule hyps(2))
      qed
    qed
  qed

  have "(doE (success, cleanup_info) \<leftarrow> rec_del (FinaliseSlotCall slot exposed);
             without_preemption $ when (exposed \<or> success) $ empty_slot slot cleanup_info
         odE) s
        = rec_del_simplified (CTEDeleteCall slot exposed) s"
    apply (subst rec_del_simps_ext(2), subst rec_del_simplified_simps_ext(1))
    apply (simp only: bindE_assoc)
    apply (rule bindE_apply_cong[OF refl])
    apply (clarsimp simp: in_get_cap_cte_wp_at)
    apply (intro conjI impI)
     \<comment> \<open>the slot is empty: @{const empty_slot} does nothing\<close>
     apply (simp add: empty_slot_NullCap)
    apply (simp only: bindE_assoc)
    apply (rule bindE_apply_cong[OF refl])
    apply (clarsimp simp: is_final_cap_def in_monad)
    apply (rule bindE_apply_cong[OF refl])
    apply clarsimp
    apply (intro conjI impI)
     \<comment> \<open>the cyclic Zombie check\<close>
     apply (elim conjE)
     apply (drule (3) not_cyclic)
     apply simp
    \<comment> \<open>around the loop\<close>
    apply (simp only: bindE_assoc)
    apply (erule (4) tail[unfolded K_bind_def fun_app_def without_preemption_def])
    done
  then show ?case
    by (simp only: rec_del_call.case)
next
  case (4 ptr bits n slot s)
  let ?end_slot = "(ptr, nat_to_cref (zombie_cte_bits bits) n)"
  have "(Inr ?end_slot, s) \<in> fst (returnOk ?end_slot s)"
    by (simp add: returnOk_def return_def)
  moreover
  from "4.prems" have "rec_del_simplified_pre (CTEDeleteCall ?end_slot False) s"
    by (auto intro: zombie_end_slotI)
  ultimately
  have delete:
    "liftME (\<lambda>_. ()) (rec_del (CTEDeleteCall ?end_slot False)) s
     = rec_del_simplified (CTEDeleteCall ?end_slot False) s"
    by (rule "4.hyps"[simplified rec_del_call.case])
  have "liftME (\<lambda>_. ()) (rec_del (ReduceZombieCall (cap.Zombie ptr bits (Suc n)) slot True)) s
        = rec_del_simplified (ReduceZombieCall (cap.Zombie ptr bits (Suc n)) slot True) s"
    apply (subst rec_del_simps_ext(4), subst rec_del_simplified_simps_ext(3))
    apply (simp only: liftME_def bindE_assoc returnOk_bindE K_bind_def bindE_returnOk_unit)
    apply (rule bindE_liftME_unit_cong)
     apply (rule delete)
    apply (rule refl)
    done
  then show ?case
    by (simp only: rec_del_call.case)
qed

text \<open>
  Under the precondition, @{const rec_del} is equivalent to @{const rec_del_simplified}.
  The precondition follows from the invariants for all exposed calls, and for unexposed calls
  on the last slot of some zombie (see @{thm invs_zombies_wf} and @{thm zombie_end_slotI}).\<close>
theorem rec_del_rec_del_simplified:
  "rec_del_simplified_pre (CTEDeleteCall slot exposed) s
   \<Longrightarrow> liftME (\<lambda>_. ()) (rec_del (CTEDeleteCall slot exposed)) s
       = rec_del_simplified (CTEDeleteCall slot exposed) s"
  "rec_del_simplified_pre (ReduceZombieCall cap slot exposed) s
   \<Longrightarrow> liftME (\<lambda>_. ()) (rec_del (ReduceZombieCall cap slot exposed)) s
       = rec_del_simplified (ReduceZombieCall cap slot exposed) s"
  by (drule rec_del_rec_del_simplified', simp only: rec_del_call.case)+

theorem cap_delete_cap_delete_simplified:
  "invs s \<Longrightarrow> cap_delete slot s = cap_delete_simplified slot s"
  unfolding cap_delete_def cap_delete_simplified_def
  by (rule trans[OF _ rec_del_rec_del_simplified(1)]; simp add: liftME_def invs_zombies_wf)

end
