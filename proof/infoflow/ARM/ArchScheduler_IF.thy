(*
 * Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

theory ArchScheduler_IF
imports Scheduler_IF

begin

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Scheduler_IF locale *)

definition arch_globals_equiv_scheduler :: "kheap \<Rightarrow> kheap \<Rightarrow> arch_state \<Rightarrow> arch_state \<Rightarrow> bool" where
  "arch_globals_equiv_scheduler kh kh' as as' \<equiv>
     arm_global_pd as = arm_global_pd as' \<and> kh (arm_global_pd as) = kh' (arm_global_pd as)"

definition
  "arch_scheduler_affects_equiv s s' \<equiv> exclusive_state_equiv s s'"

lemma arch_globals_equiv_from_scheduler[Arch_assms]:
  "\<lbrakk> arch_globals_equiv_scheduler (kheap s) (kheap s') (arch_state s) (arch_state s');
     cur_thread s' \<noteq> idle_thread s \<longrightarrow> arch_scheduler_affects_equiv s s' \<rbrakk>
   \<Longrightarrow> arch_globals_equiv (cur_thread s') (idle_thread s) (kheap s) (kheap s')
                          (arch_state s) (arch_state s') (machine_state s) (machine_state s')"
  by (clarsimp simp: arch_globals_equiv_scheduler_def arch_scheduler_affects_equiv_def)

lemma arch_globals_equiv_scheduler_refl[Arch_assms]:
  "arch_globals_equiv_scheduler (kheap s) (kheap s) (arch_state s) (arch_state s)"
  by (simp add: idle_equiv_refl arch_globals_equiv_scheduler_def)

lemma arch_globals_equiv_scheduler_sym[Arch_assms]:
  "arch_globals_equiv_scheduler (kheap s) (kheap s') (arch_state s) (arch_state s')
   \<Longrightarrow> arch_globals_equiv_scheduler (kheap s') (kheap s) (arch_state s') (arch_state s)"
  by (auto simp: arch_globals_equiv_scheduler_def)

lemma arch_globals_equiv_scheduler_trans[Arch_assms]:
  "\<lbrakk> arch_globals_equiv_scheduler (kheap s) (kheap s') (arch_state s) (arch_state s');
     arch_globals_equiv_scheduler (kheap s') (kheap s'') (arch_state s') (arch_state s'') \<rbrakk>
   \<Longrightarrow> arch_globals_equiv_scheduler (kheap s) (kheap s'') (arch_state s) (arch_state s'')"
  by (clarsimp simp: arch_globals_equiv_scheduler_def)

lemma arch_scheduler_affects_equiv_trans[Arch_assms, elim]:
  "\<lbrakk> arch_scheduler_affects_equiv s s'; arch_scheduler_affects_equiv s' s'' \<rbrakk>
   \<Longrightarrow> arch_scheduler_affects_equiv s s''"
  by (simp add: arch_scheduler_affects_equiv_def)

lemma arch_scheduler_affects_equiv_sym[Arch_assms, elim]:
  "arch_scheduler_affects_equiv s s' \<Longrightarrow> arch_scheduler_affects_equiv s' s"
  by (simp add: arch_scheduler_affects_equiv_def)

lemma arch_scheduler_affects_equiv_sa_update[Arch_assms, simp]:
  "arch_scheduler_affects_equiv (scheduler_action_update f s) s' =
   arch_scheduler_affects_equiv s s'"
  "arch_scheduler_affects_equiv s (scheduler_action_update f s') =
   arch_scheduler_affects_equiv s s'"
  by (auto simp: arch_scheduler_affects_equiv_def)


lemma equiv_asid_cur_thread_update[Arch_assms, simp]:
  "equiv_asid asid (cur_thread_update f s) s' = equiv_asid asid s s'"
  "equiv_asid asid s (cur_thread_update f s') = equiv_asid asid s s'"
  by (auto simp: equiv_asid_def)

lemma arch_scheduler_affects_equiv_ready_queues_update[Arch_assms, simp]:
  "arch_scheduler_affects_equiv (ready_queues_update f s) s' = arch_scheduler_affects_equiv s s'"
  "arch_scheduler_affects_equiv s (ready_queues_update f s') = arch_scheduler_affects_equiv s s'"
  by (auto simp: arch_scheduler_affects_equiv_def)

crunch arch_switch_to_thread, arch_switch_to_idle_thread
  for idle_thread[Arch_assms, wp]: "\<lambda>s :: det_state. P (idle_thread s)"
  and kheap[Arch_assms, wp]: "\<lambda>s :: det_state. P (kheap s)"
  (wp: crunch_wps simp: crunch_simps)

crunch arch_switch_to_thread, arch_switch_to_idle_thread
  for cur_domain[Arch_assms, wp]: "\<lambda>s. P (cur_domain s)"
  and domain_fields[Arch_assms, wp]: "domain_fields P"

crunch arch_switch_to_idle_thread
  for globals_equiv[Arch_assms, wp]: "globals_equiv st"
  and states_equiv_for[Arch_assms, wp]: "states_equiv_for P Q R S st"
  and work_units_completed[Arch_assms, wp]: "\<lambda>s. P (work_units_completed s)"

crunch arch_activate_idle_thread
  for cur_domain[Arch_assms, wp]: "\<lambda>s. P (cur_domain s)"
  and idle_thread[Arch_assms, wp]: "\<lambda>s. P (idle_thread s)"
  and irq_state_of_state[Arch_assms, wp]: "\<lambda>s. P (irq_state_of_state s)"
  and domain_fields[Arch_assms, wp]: "domain_fields P"

lemma arch_scheduler_affects_equiv_cur_thread_update[Arch_assms, simp]:
  "arch_scheduler_affects_equiv (cur_thread_update f s) s' = arch_scheduler_affects_equiv s s'"
  "arch_scheduler_affects_equiv s (cur_thread_update f s') = arch_scheduler_affects_equiv s s'"
  by (auto simp: arch_scheduler_affects_equiv_def)

lemma equiv_asid_domain_time_update[Arch_assms, simp]:
  "equiv_asid asid (domain_time_update f s) s' = equiv_asid asid s s'"
  "equiv_asid asid s (domain_time_update f s') = equiv_asid asid s s'"
  by (auto simp: equiv_asid_def)

lemma arch_scheduler_affects_equiv_domain_time_update[Arch_assms, simp]:
  "arch_scheduler_affects_equiv (domain_time_update f s) s' = arch_scheduler_affects_equiv s s'"
  "arch_scheduler_affects_equiv s (domain_time_update f s') = arch_scheduler_affects_equiv s s'"
  by (auto simp: arch_scheduler_affects_equiv_def)

crunch ackInterrupt
  for irq_state[Arch_assms, wp]: "\<lambda>s. P (irq_state s)"

lemma thread_set_context_globals_equiv[Arch_assms]:
  "\<lbrace>(\<lambda>s. t = idle_thread s \<longrightarrow> tc = idle_context s) and invs and globals_equiv st\<rbrace>
   thread_set (tcb_arch_update (arch_tcb_context_set tc)) t
   \<lbrace>\<lambda>rv. globals_equiv st\<rbrace>"
  apply (clarsimp simp: thread_set_def)
  apply (wpsimp wp: set_object_wp)
  apply (subgoal_tac "t \<noteq> arm_global_pd (arch_state s)")
   apply (clarsimp simp: idle_equiv_def globals_equiv_def tcb_at_def2 get_tcb_def idle_context_def)
   apply (clarsimp split: option.splits kernel_object.splits)
  apply (drule arm_global_pd_not_tcb[OF invs_arch_state])
  apply clarsimp
  done

lemma arch_scheduler_affects_equiv_update[Arch_assms]:
  "arch_scheduler_affects_equiv st s
   \<Longrightarrow> arch_scheduler_affects_equiv st (s\<lparr>kheap := (kheap s)(x \<mapsto> TCB y')\<rparr>)"
  by (clarsimp simp: arch_scheduler_affects_equiv_def)

lemma equiv_asid_equiv_update[Arch_assms]:
  "\<lbrakk> get_tcb x s = Some y; equiv_asid asid st s \<rbrakk>
   \<Longrightarrow> equiv_asid asid st (s\<lparr>kheap := (kheap s)(x \<mapsto> TCB y')\<rparr>)"
  by (clarsimp simp: equiv_asid_def obj_at_def get_tcb_def)

(* use superset of arch_switch_to_idle_thread_globals_equiv preconditions across the architectures as interface *)
lemma arch_switch_to_idle_thread_globals_equiv_interface[Arch_assms]:
  "\<lbrace>valid_arch_state and globals_equiv st\<rbrace> arch_switch_to_idle_thread \<lbrace>\<lambda>_. globals_equiv st\<rbrace>"
  by wpsimp

lemmas [Arch_assms] =
  arch_prepare_next_domain_inv
  arch_activate_idle_thread_domain_fields_invs

lemmas Scheduler_IF_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

arch_requalify_consts
  arch_globals_equiv_scheduler
  arch_scheduler_affects_equiv

global_interpretation Scheduler_IF?:
  Scheduler_IF arch_globals_equiv_scheduler arch_scheduler_affects_equiv
proof goal_cases
  case 1 show ?case
    by (unfold_locales; (fact ARM.Scheduler_IF_assms)?)
qed

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for Scheduler_IF_2 locale *)

definition swap_things where
  "swap_things s t \<equiv>
     t\<lparr>machine_state := underlying_memory_update
                          (\<lambda>m a. if a \<in> scheduler_affects_globals_frame t
                                 then underlying_memory (machine_state s) a
                                 else m a)
                          (machine_state t)\<lparr>exclusive_state := exclusive_state (machine_state s)\<rparr>\<rparr>
      \<lparr>cur_thread := cur_thread s\<rparr>"

lemma globals_equiv_scheduler_inv'[Arch_assms]:
  "(\<And>st. \<lbrace>P and globals_equiv st\<rbrace> f \<lbrace>\<lambda>_. globals_equiv st\<rbrace>)
   \<Longrightarrow> \<lbrace>P and globals_equiv_scheduler s\<rbrace> f \<lbrace>\<lambda>_. globals_equiv_scheduler s\<rbrace>"
  apply atomize
  apply (rule use_spec)
  apply (simp add: spec_valid_def)
  apply (erule_tac x="(swap_things sa s)" in allE)
  apply (rule_tac Q'="\<lambda>r st. globals_equiv (swap_things sa s) st" in hoare_strengthen_post)
   apply (rule hoare_pre)
    apply assumption
   apply (clarsimp simp: globals_equiv_def swap_things_def globals_equiv_scheduler_def
                         arch_globals_equiv_scheduler_def arch_scheduler_affects_equiv_def)+
  done

lemma clearExMonitor_globals_equiv_scheduler[wp]:
  "do_machine_op clearExMonitor \<lbrace>globals_equiv_scheduler sta\<rbrace>"
  unfolding clearExMonitor_def including classic_wp_pre
  apply (wp dmo_no_mem_globals_equiv_scheduler)
   apply simp
  apply (simp add: simpler_modify_def valid_def)
  done

lemma arch_switch_to_thread_globals_equiv_scheduler[Arch_assms]:
  "\<lbrace>invs and globals_equiv_scheduler sta\<rbrace>
   arch_switch_to_thread thread
   \<lbrace>\<lambda>_. globals_equiv_scheduler sta\<rbrace>"
  unfolding arch_switch_to_thread_def storeWord_def
  by (wpsimp wp: clearExMonitor_globals_equiv_scheduler dmo_wp modify_wp thread_get_wp'
      | wp (once) globals_equiv_scheduler_inv'[where P="\<top>"])+

crunch arch_activate_idle_thread
  for silc_dom_equiv[Arch_assms, wp]: "silc_dom_equiv aag st"
  and scheduler_affects_equiv[Arch_assms, wp]: "scheduler_affects_equiv aag l st"

lemma dmo_mol_exclusive_state[wp]:
  "do_machine_op (machine_op_lift mop) \<lbrace>\<lambda>s. P (exclusive_state (machine_state s))\<rbrace>"
  by (wp mol_exclusive_state dmo_wp
      | simp add: split_def dmo_bind_valid writeTTBR0_def isb_def dsb_def)+

crunch set_vm_root
  for exclusive_state[wp]: "\<lambda>s. P (exclusive_state (machine_state s))"
  (ignore: do_machine_op
     simp: invalidateLocalTLB_ASID_def setHardwareASID_def write_ttbr0_ptr_def dsb_def isb_def
           writeTTBR0_def dmo_bind_valid crunch_simps)

lemma set_vm_root_arch_scheduler_affects_equiv[wp]:
  "set_vm_root tcb \<lbrace>arch_scheduler_affects_equiv st\<rbrace>"
  unfolding arch_scheduler_affects_equiv_def by wpsimp

lemmas set_vm_root_scheduler_affects_equiv[wp] =
  scheduler_affects_equiv_unobservable[OF set_vm_root_states_equiv_for
                                          set_vm_root_cur_domain _ _ _ set_vm_root_it
                                          set_vm_root_arch_scheduler_affects_equiv]

lemma set_vm_root_reads_respects_scheduler[wp]:
  "reads_respects_scheduler aag l \<top> (set_vm_root thread)"
  apply (rule reads_respects_scheduler_unobservable'[OF scheduler_equiv_lift'
                                                          [OF globals_equiv_scheduler_inv']])
  apply (wp silc_dom_equiv_states_equiv_lift set_vm_root_states_equiv_for | simp)+
  done

lemma ev_asahi_to_asahi_ex_dmo_clearExMonitor:
  "equiv_valid (scheduler_equiv aag) (midstrength_scheduler_affects_equiv aag l)
               (asahi_ex_scheduler_affects_equiv aag l) \<top> (do_machine_op clearExMonitor)"
  apply (simp add: clearExMonitor_def)
  apply (wp dmo_ev)
  apply (rule ev_modify)
  apply clarsimp
  apply (rule conjI)
   apply (clarsimp simp: scheduler_equiv_def domain_fields_equiv_def globals_equiv_scheduler_def
                         silc_dom_equiv_def equiv_for_def)
  apply (auto simp: midstrength_scheduler_affects_equiv_def asahi_scheduler_affects_equiv_def
                        asahi_ex_scheduler_affects_equiv_def states_equiv_for_def equiv_for_def
                        arch_scheduler_affects_equiv_def equiv_asids_def equiv_asid_def
                        scheduler_globals_frame_equiv_def
              simp del: split_paired_All)
  done

lemma store_cur_thread_fragment_midstrength_reads_respects:
  "equiv_valid (scheduler_equiv aag) (midstrength_scheduler_affects_equiv aag l)
               (scheduler_affects_equiv aag l) invs
               (do y \<leftarrow> do_machine_op clearExMonitor;
                   x \<leftarrow> modify (cur_thread_update (\<lambda>_. t));
                   set_scheduler_action resume_cur_thread
                od)"
  apply (rule equiv_valid_guard_imp)
   apply (rule bind_ev_general[OF ev_asahi_ex_to_full_fragement])
    apply (rule ev_asahi_to_asahi_ex_dmo_clearExMonitor)
   apply wp
  apply simp
  done

lemma set_vm_root_globals_equiv_scheduler:
  "\<lbrace>valid_arch_state and globals_equiv_scheduler sta\<rbrace>
   set_vm_root t
   \<lbrace>\<lambda>_. globals_equiv_scheduler sta\<rbrace>"
  by (rule globals_equiv_scheduler_inv', wpsimp)

lemma reads_respects_scheduler_clearExMonitor[wp]:
  "reads_respects_scheduler aag l \<top> (do_machine_op clearExMonitor)"
  apply (simp add: clearExMonitor_def)
  apply (wp dmo_ev)
  apply (rule ev_modify)
  apply clarsimp
  apply (rule conjI)
   apply (clarsimp simp: scheduler_equiv_def domain_fields_equiv_def globals_equiv_scheduler_def
                         silc_dom_equiv_def equiv_for_def)
  apply (auto simp: scheduler_affects_equiv_def arch_scheduler_affects_equiv_def
                        states_equiv_for_def equiv_for_def equiv_asids_def equiv_asid_def
                        scheduler_globals_frame_equiv_def
              simp del: split_paired_All)
  done

lemma arch_switch_to_thread_reads_respects_scheduler[wp]:
  "reads_respects_scheduler aag l
     ((\<lambda>s. pasObjectAbs aag t \<in> pasDomainAbs aag (cur_domain s)) and invs)
     (arch_switch_to_thread t)"
  apply (rule reads_respects_scheduler_cases)
     apply (simp add: arch_switch_to_thread_def)
     apply wp
    apply (clarsimp simp: scheduler_equiv_def globals_equiv_scheduler_def)
   apply (simp add: arch_switch_to_thread_def)
   apply wp
  apply simp
  done

lemmas globals_equiv_scheduler_inv = globals_equiv_scheduler_inv'[where P="\<top>",simplified]

lemma arch_switch_to_thread_midstrength_reads_respects_scheduler[Arch_assms]:
  assumes wellformed: "pas_wellformed_noninterference aag"
  notes domains_distinct[wp] = pas_wellformed_noninterference_domains_distinct[OF wellformed]
  shows "midstrength_reads_respects_scheduler aag l
           (invs and pas_refined aag and valid_silc_label aag
                 and cur_hyp_in_cur_domain and cur_fpu_in_cur_domain
                 and (\<lambda>s. pasObjectAbs aag t \<in> pasDomainAbs aag (cur_domain s)))
           (do _ <- arch_switch_to_thread t;
               _ <- modify (cur_thread_update (\<lambda>_. t));
               modify (scheduler_action_update (\<lambda>_. resume_cur_thread))
            od)"
  apply (rule equiv_valid_guard_imp)
   apply (rule midstrength_reads_respects_scheduler_cases[
                    where Q="(invs and pas_refined aag and
                                  (\<lambda>s. pasObjectAbs aag t \<in> pasDomainAbs aag (cur_domain s)))",
                    OF domains_distinct])
       apply (simp add: arch_switch_to_thread_def bind_assoc)
       apply (rule bind_ev_general)
         apply (fold set_scheduler_action_def)
         apply (rule store_cur_thread_fragment_midstrength_reads_respects)
        apply (rule_tac P="\<top>" and P'="\<top>" in equiv_valid_inv_unobservable)
            apply (rule hoare_pre)
             apply (rule scheduler_equiv_lift'[where P=\<top>])
                  apply (wp globals_equiv_scheduler_inv silc_dom_lift | simp)+
           apply (wp midstrength_scheduler_affects_equiv_unobservable set_vm_root_states_equiv_for
                  | simp)+
          apply (wp cur_thread_update_not_subject_reads_respects_scheduler | simp | fastforce)+
  done

lemma arch_switch_to_idle_thread_globals_equiv_scheduler[Arch_assms, wp]:
  "\<lbrace>valid_arch_state and globals_equiv_scheduler sta\<rbrace>
   arch_switch_to_idle_thread
   \<lbrace>\<lambda>_. globals_equiv_scheduler sta\<rbrace>"
  unfolding arch_switch_to_idle_thread_def storeWord_def
  by (wp dmo_wp modify_wp thread_get_wp' set_vm_root_globals_equiv_scheduler)

lemma arch_switch_to_idle_thread_unobservable[Arch_assms]:
  assumes "pas_wellformed_noninterference aag"
  shows
    "\<lbrace>(\<lambda>s. \<not> reads_scheduler_cur_domain aag l s)
      and scheduler_affects_equiv aag l st and (\<lambda>s. cur_domain st = cur_domain s)
      and invs and cur_hyp_in_cur_domain and valid_silc_label aag and pas_refined aag\<rbrace>
     arch_switch_to_idle_thread
     \<lbrace>\<lambda>_ s. scheduler_affects_equiv aag l st s\<rbrace>"
  apply (simp add: arch_switch_to_idle_thread_def)
  apply wp
  apply (clarsimp simp add: scheduler_equiv_def domain_fields_equiv_def invs_def valid_state_def)
  done

lemma clearExMonitor_unobservable:
  "\<lbrace>(\<lambda>s. pasDomainAbs aag (cur_domain s) \<inter> reads_scheduler aag l = {}) and
    scheduler_affects_equiv aag l st and (\<lambda>s. cur_domain s = cur_domain st)\<rbrace>
   do_machine_op clearExMonitor
   \<lbrace>\<lambda>_. scheduler_affects_equiv aag l st\<rbrace>"
  apply (simp add: clearExMonitor_def)
  apply (rule hoare_pre)
   apply (wp dmo_wp modify_wp)
  apply (auto simp: states_equiv_for_def scheduler_affects_equiv_def equiv_for_def equiv_asids_def
                    equiv_asid_def scheduler_globals_frame_equiv_def silc_dom_equiv_def)
  done

lemma arch_switch_to_thread_unobservable[Arch_assms]:
  assumes "pas_wellformed_noninterference aag"
  shows
    "\<lbrace>(\<lambda>s. \<not> reads_scheduler_cur_domain aag l s)
      and (\<lambda>s. pasObjectAbs aag t \<notin> reads_scheduler aag l)
      and scheduler_affects_equiv aag l st and (\<lambda>s. cur_domain st = cur_domain s)
      and invs and cur_hyp_in_cur_domain and cur_fpu_in_cur_domain
      and valid_silc_label aag and pas_refined aag\<rbrace>
     arch_switch_to_thread t
     \<lbrace>\<lambda>_ s. scheduler_affects_equiv aag l st s\<rbrace>"
  apply (simp add: arch_switch_to_thread_def)
  apply (wp set_vm_root_scheduler_affects_equiv clearExMonitor_unobservable | simp)+
  done

(* Can split, but probably more effort to generalise *)
lemma next_domain_midstrength_equiv_scheduler[Arch_assms]:
  "equiv_valid (scheduler_equiv aag) (weak_scheduler_affects_equiv aag l)
               (midstrength_scheduler_affects_equiv aag l) \<top> next_domain"
  apply (simp add: next_domain_def)
  apply (subst is_extended.dxo_eq)
   apply (clarsimp simp: is_extended_def is_extended'_def is_extended_axioms_def)
   apply wpsimp
  apply (clarsimp simp: modify_modify)
  apply (rule ev_modify)
  apply (clarsimp simp: equiv_for_def equiv_asid_def equiv_asids_def Let_def scheduler_equiv_def
                        globals_equiv_scheduler_def silc_dom_equiv_def domain_fields_equiv_def
                        weak_scheduler_affects_equiv_def midstrength_scheduler_affects_equiv_def
                        states_equiv_for_def idle_equiv_def)
  done

lemma arch_switch_to_idle_thread_midstrength_reads_respects[Arch_assms]:
  "equiv_valid_inv (scheduler_equiv aag) (midstrength_scheduler_affects_equiv aag l)
                   (valid_arch_state and valid_silc_label aag) arch_switch_to_idle_thread"
  apply (rule equiv_valid_inv_unobservable)
   apply (rule hoare_pre)
           apply (rule scheduler_equiv_lift')
            apply (wpsimp wp: silc_dom_lift)+
      apply assumption
 apply (wp midstrength_scheduler_affects_equiv_unobservable
                | simp | wps)+
    apply (auto simp: scheduler_equiv_sym midstrength_scheduler_affects_equiv_sym)
  done

lemma resetTimer_exclusive_state[wp]:
  "resetTimer \<lbrace>\<lambda>s. P (exclusive_state s)\<rbrace>"
  by (wpsimp simp: resetTimer_def wp: mol_exclusive_state)

lemma resetTimer_irq_state[wp]:
  "resetTimer \<lbrace>\<lambda>s. P (irq_state s)\<rbrace>"
  apply (simp add: resetTimer_def machine_op_lift_def machine_rest_lift_def)
  apply (wp | wpc| simp)+
  done

lemma dmo_resetTimer_reads_respects_scheduler[Arch_assms]:
  "reads_respects_scheduler aag l \<top> (do_machine_op resetTimer)"
  apply (rule reads_respects_scheduler_unobservable)
   apply (rule scheduler_equiv_lift)
        apply (simp add: globals_equiv_scheduler_def[abs_def] idle_equiv_def)
        apply (wpsimp wp: dmo_wp)
       apply ((wp silc_dom_lift dmo_wp | simp)+)[5]
  apply (rule scheduler_affects_equiv_unobservable)
        apply (simp add: states_equiv_for_def[abs_def] equiv_for_def equiv_asids_def equiv_asid_def)
        apply (rule hoare_pre)
         apply (wp | simp add: arch_scheduler_affects_equiv_def | wp dmo_wp)+
  done

lemma ackInterrupt_reads_respects_scheduler[Arch_assms]:
  "reads_respects_scheduler aag l \<top> (do_machine_op (ackInterrupt irq))"
  apply (rule reads_respects_scheduler_unobservable)
   apply (rule scheduler_equiv_lift)
        apply (simp add: globals_equiv_scheduler_def[abs_def] idle_equiv_def)
        apply (rule hoare_pre)
         apply wps
         apply (wp dmo_wp ackInterrupt_irq_masks | simp add: no_irq_def)+
        apply clarsimp
       apply ((wp silc_dom_lift dmo_wp | simp)+)[5]
  apply (rule scheduler_affects_equiv_unobservable)
        apply (simp add: states_equiv_for_def[abs_def] equiv_for_def equiv_asids_def equiv_asid_def)
        apply (rule hoare_pre)
         apply wps
         apply (wp dmo_wp | simp add: arch_scheduler_affects_equiv_def ackInterrupt_def)+
   apply (wp mol_exclusive_state)
  apply (simp add: arch_scheduler_affects_equiv_def)
  done

lemma thread_set_scheduler_affects_equiv[Arch_assms, wp]:
  "\<lbrace>(\<lambda>s. x \<noteq> idle_thread s \<longrightarrow> pasObjectAbs aag x \<notin> reads_scheduler aag l) and
    (\<lambda>s. x = idle_thread s \<longrightarrow> tc = idle_context s) and scheduler_affects_equiv aag l st\<rbrace>
   thread_set (tcb_arch_update (arch_tcb_context_set tc)) x
   \<lbrace>\<lambda>_. scheduler_affects_equiv aag l st\<rbrace>"
  apply (simp add: thread_set_def)
  apply (wp set_object_wp)
  apply (intro impI conjI)
  apply (case_tac "x \<noteq> idle_thread s",simp_all)
   apply (clarsimp simp: scheduler_affects_equiv_def get_tcb_def scheduler_globals_frame_equiv_def
                  split: option.splits kernel_object.splits)
   apply (clarsimp simp: arch_scheduler_affects_equiv_def)
   apply (elim states_equiv_forE equiv_forE)
   apply (rule states_equiv_forI,simp_all add: equiv_for_def equiv_asids_def equiv_asid_def)
   apply (clarsimp simp: obj_at_def)
  apply (clarsimp simp: idle_context_def get_tcb_def
                  split: option.splits kernel_object.splits)
  apply (subst arch_tcb_update_aux)
  apply simp
  apply (subgoal_tac "s = (s\<lparr>kheap := (kheap s)(idle_thread s \<mapsto> TCB y)\<rparr>)", simp)
  apply (rule state.equality)
            apply (rule ext)
            apply simp+
  done

lemma thread_set_reads_respects_scheduler[Arch_assms]:
  "reads_respects_scheduler aag l (valid_arch_state and K (valid_tcb_context_update f))
                                  (thread_set f t)"
  apply (rule gen_asm_ev)
  apply (clarsimp simp: equiv_valid_def2 equiv_valid_2_def)
  unfolding thread_set_def gets_the_def gets_def get_def return_def assert_opt_def fail_def set_object_def get_object_def assert_def put_def
  apply (clarsimp simp: bind_def split: option.splits if_splits)
  apply (clarsimp simp: get_tcb_ko_at obj_at_def)
  unfolding valid_tcb_context_update_def
  apply (rename_tac s' tcb tcb')
  apply (erule_tac x=tcb in allE)
  apply (erule_tac x=tcb' in allE)
  apply (rule conjI)
   apply (clarsimp simp: scheduler_equiv_def domain_fields_equiv_def globals_equiv_scheduler_def)
   apply (intro conjI)
     apply (clarsimp simp: arch_globals_equiv_scheduler_def)
    apply (clarsimp simp: idle_equiv_def tcb_at_def get_tcb_def arch_tcb_context_get_def)
   apply (clarsimp simp: silc_dom_equiv_def equiv_for_def)
  apply (clarsimp simp: scheduler_affects_equiv_def)
  apply (intro conjI)
  apply (clarsimp simp: states_equiv_for_def equiv_for_def)
  apply (intro conjI; clarsimp?)
    apply (clarsimp simp: equiv_asids_def equiv_asid_def obj_at_def)
  apply (clarsimp simp: scheduler_globals_frame_equiv_def arch_scheduler_affects_equiv_def)
  done

lemma set_object_reads_respects_scheduler[Arch_assms, wp]:
  "reads_respects_scheduler aag l \<top> (set_object ptr obj)"
  unfolding equiv_valid_def2 equiv_valid_2_def
  by (auto simp: set_object_def bind_def get_def put_def return_def get_object_def assert_def
                 fail_def gets_def scheduler_equiv_def domain_fields_equiv_def equiv_for_def
                 globals_equiv_scheduler_def arch_globals_equiv_scheduler_def silc_dom_equiv_def
                 scheduler_affects_equiv_def arch_scheduler_affects_equiv_def
                 scheduler_globals_frame_equiv_def identical_kheap_updates_def
          intro: states_equiv_for_identical_kheap_updates idle_equiv_identical_kheap_updates)

lemma arch_activate_idle_thread_reads_respects_scheduler[Arch_assms, wp]:
  "reads_respects_scheduler aag l \<top> (arch_activate_idle_thread rv)"
  unfolding arch_activate_idle_thread_def by wpsimp

lemma arch_prepare_next_domain_ev[Arch_assms]:
  "equiv_valid_inv I A (\<lambda>_. True) arch_prepare_next_domain"
  unfolding arch_prepare_next_domain_def by wp

lemma arch_switch_to_thread_silc_dom_equiv[wp]:
  "arch_switch_to_thread t \<lbrace>silc_dom_equiv aag (st :: det_state)\<rbrace>"
  by (wpsimp wp: silc_dom_lift)

(* use superset of arch_switch_to_thread_silc_dom_equiv preconditions across the architectures as interface *)
lemma arch_switch_to_thread_silc_dom_equiv_interface[Arch_assms]:
  "\<lbrace>silc_dom_equiv aag st and valid_silc_label aag\<rbrace>
   arch_switch_to_thread t
   \<lbrace>\<lambda>_. silc_dom_equiv aag (st :: det_state)\<rbrace>"
  by wpsimp

lemma arch_switch_to_idle_thread_silc_dom_equiv[wp]:
  "arch_switch_to_idle_thread \<lbrace>silc_dom_equiv aag (st :: det_state)\<rbrace>"
  by (wpsimp wp: silc_dom_lift)

(* use superset of arch_switch_to_idle_thread_silc_dom_equiv preconditions across the architectures as interface *)
lemma arch_switch_to_idle_thread_silc_dom_equiv_interface[Arch_assms]:
  "\<lbrace>silc_dom_equiv aag st and valid_silc_label aag\<rbrace>
   arch_switch_to_idle_thread
   \<lbrace>\<lambda>_. silc_dom_equiv aag (st :: det_state)\<rbrace>"
  by wpsimp

definition cur_hyp_in_cur_domain :: "det_state \<Rightarrow> bool" where
  "cur_hyp_in_cur_domain s \<equiv> True"

definition cur_fpu_in_cur_domain :: "det_state \<Rightarrow> bool" where
  "cur_fpu_in_cur_domain s \<equiv> True"

lemma cur_hyp_in_cur_domain_taut[intro!,simp]:
  "cur_hyp_in_cur_domain s"
  "cur_hyp_in_cur_domain s = cur_hyp_in_cur_domain s'"
  by (simp_all add: cur_hyp_in_cur_domain_def)

lemma cur_fpu_in_cur_domain_taut[intro!,simp]:
  "cur_fpu_in_cur_domain s"
  "cur_fpu_in_cur_domain s = cur_fpu_in_cur_domain s'"
  by (simp_all add: cur_fpu_in_cur_domain_def)

lemma cur_hyp_in_cur_domain_wp[Arch_assms,wp]:
  "\<lbrace>P\<rbrace> f \<lbrace>\<lambda>_. cur_hyp_in_cur_domain\<rbrace>"
  unfolding cur_hyp_in_cur_domain_def by wp

lemma cur_fpu_in_cur_domain_wp[Arch_assms,wp]:
  "\<lbrace>P\<rbrace> f \<lbrace>\<lambda>_. cur_fpu_in_cur_domain\<rbrace>"
  unfolding cur_fpu_in_cur_domain_def by wp

declare pas_wellformed_noninterference_domains_distinct[Arch_assms]

lemma arch_prepare_next_domain_evinv[Arch_assms]:
  "equiv_valid_inv I A P arch_prepare_next_domain"
  unfolding arch_prepare_next_domain_def by wpsimp

lemmas [Arch_assms] =
  arch_prepare_next_domain_inv

(* trivial *)
lemma arch_prepare_next_domain_globals_equiv_scheduler[Arch_assms]:
  "\<lbrace>invs and globals_equiv_scheduler st\<rbrace> arch_prepare_next_domain \<lbrace>\<lambda>_. globals_equiv_scheduler st\<rbrace>"
  by wpsimp

(* trivial *)
lemma arch_prepare_next_domain_silc_dom_equiv[Arch_assms]:
  "\<lbrace>silc_dom_equiv aag st and valid_silc_label aag\<rbrace>
   arch_prepare_next_domain
   \<lbrace>\<lambda>_. silc_dom_equiv aag st\<rbrace>"
  by wpsimp

lemmas Scheduler_IF_2_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

arch_requalify_consts
  cur_hyp_in_cur_domain
  cur_fpu_in_cur_domain

global_interpretation Scheduler_IF_2?:
  Scheduler_IF_2 arch_globals_equiv_scheduler arch_scheduler_affects_equiv _ cur_hyp_in_cur_domain cur_fpu_in_cur_domain
proof goal_cases
  case 1 show ?case
    by (unfold_locales; (fact ARM.Scheduler_IF_2_assms)?)
qed

(* The locale assumption for globals_equiv_scheduler_inv' requires a fixed type for f.
   We replace this assumption with its polymorphic variant. *)
hide_fact Scheduler_IF_2.globals_equiv_scheduler_inv'
arch_requalify_facts globals_equiv_scheduler_inv'

end
