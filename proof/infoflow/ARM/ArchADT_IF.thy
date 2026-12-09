(*
 * Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

text \<open>
  This file sets up a kernel automaton, ADT_A_if, which is
  slightly different from ADT_A.
  It then setups a big step framework to transfrom this automaton in the
  big step automaton on which the infoflow theorem will be proved
\<close>

theory ArchADT_IF
imports ADT_IF
begin

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for ADT_IF locale *)

lemma dmo_getActiveIRQ_wp'[Arch_assms]:
  "\<lbrace>(\<lambda>s. P (irq_at (irq_state (machine_state s) + 1) (irq_masks (machine_state s)))
           (s\<lparr>machine_state := (machine_state s\<lparr>irq_state := irq_state (machine_state s) + 1\<rparr>)\<rparr>))
    and domain_sep_inv False st and valid_irq_states\<rbrace>
   do_machine_op (getActiveIRQ in_kernel)
   \<lbrace>P\<rbrace>"
  apply (simp add: do_machine_op_def getActiveIRQ_def non_kernel_IRQs_def)
  apply (wp modify_wp | wpc)+
  apply clarsimp
  apply (erule use_valid)
   apply (wp modify_wp)
  apply (auto simp: Let_def non_kernel_IRQs_def irq_at_def split: if_splits)
  done

lemma dmo_getActiveIRQ_wp[Arch_assms]:
  "\<lbrace>(\<lambda>s. P (irq_at (irq_state (machine_state s) + 1) (irq_masks (machine_state s)))
           (s\<lparr>machine_state := (machine_state s\<lparr>irq_state := irq_state (machine_state s) + 1\<rparr>)\<rparr>))\<rbrace>
   do_machine_op (getActiveIRQ False)
   \<lbrace>P\<rbrace>"
  apply (simp add: do_machine_op_def getActiveIRQ_def non_kernel_IRQs_def)
  apply (wp modify_wp | wpc)+
  apply clarsimp
  apply (erule use_valid)
   apply (wp modify_wp)
  apply (auto simp: Let_def non_kernel_IRQs_def irq_at_def split: if_splits)
  done

lemma deleted_irq_handler_valid_irq_states[Arch_assms,wp]:
  "deleted_irq_handler irq \<lbrace>valid_irq_states\<rbrace>"
  unfolding deleted_irq_handler_def set_irq_state_def valid_irq_states_def valid_irq_masks_def maskInterrupt_def
  by (wpsimp wp: dmo_wp)

lemma dmo_valid_irq_states[wp]:
  "(\<And>P. f \<lbrace>\<lambda>s. P (irq_masks s)\<rbrace>) \<Longrightarrow> do_machine_op f \<lbrace>valid_irq_states\<rbrace>"
  unfolding valid_irq_states_def do_machine_op_def
  by (wpsimp, erule use_valid; assumption)

lemma dmo_getActiveIRQ_valid_irq_states[Arch_assms,wp]:
  "do_machine_op (getActiveIRQ in_kernel) \<lbrace>valid_irq_states\<rbrace>"
  unfolding getActiveIRQ_def by wpsimp

lemmas [wp] = invalidateLocalTLB_ASID_irq_masks cleanCaches_PoU_irq_masks
              setHardwareASID_irq_masks write_ttbr0_ptr_irq_masks

crunch prepare_thread_delete, arch_finalise_cap, arch_post_cap_deletion
  for valid_irq_states[Arch_assms,wp]: "\<lambda>s :: det_state. valid_irq_states s"
  (wp: crunch_wps mapM_x_wp hoare_drop_imps simp: crunch_simps)

lemmas [Arch_assms] =
  cur_hyp_in_cur_domain_taut
  cur_fpu_in_cur_domain_taut
  cur_hyp_in_cur_domain_wp
  cur_fpu_in_cur_domain_wp
  valid_cur_hyp_post_taut
  prepare_thread_delete_inv

(* trivial *)
lemma thread_set_no_etcb_change_cur_fpu_in_cur_domain[Arch_assms]:
  "(\<And>P tcb. P (tcb_domain (f tcb)) = (P (tcb_domain tcb) :: bool)) \<Longrightarrow> thread_set f t' \<lbrace>cur_fpu_in_cur_domain\<rbrace>"
  by wpsimp

(* trivial *)
lemma thread_set_no_etcb_change_cur_hyp_in_cur_domain[Arch_assms]:
  "(\<And>P tcb. P (tcb_domain (f tcb)) = (P (tcb_domain tcb) :: bool)) \<Longrightarrow> thread_set f t' \<lbrace>cur_hyp_in_cur_domain\<rbrace>"
  by wpsimp

lemmas ADT_IF_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

global_interpretation ADT_IF?: ADT_IF
proof goal_cases
  case 1 show ?case
    by (unfold_locales; (fact ARM.ADT_IF_assms)?)
qed

context Arch begin arch_global_naming

clear_named_theorems Arch_assms (* accumulate assumptions for ADT_IF_2 locale *)

lemma dmo_getExMonitor_wp[wp]:
  "\<lbrace>\<lambda>s. P (exclusive_state (machine_state s)) s\<rbrace>
   do_machine_op getExMonitor
   \<lbrace>P\<rbrace>"
  apply (simp add: do_machine_op_def)
  apply (wp modify_wp | wpc)+
  apply clarsimp
  apply (erule use_valid)
   apply wp
  apply simp
  done

lemma setExMonitor_wp[wp]:
  "\<lbrace>\<lambda>ms. P (ms\<lparr>exclusive_state := es\<rparr>)\<rbrace>
   setExMonitor es
   \<lbrace>\<lambda>_. P\<rbrace>"
  by (simp add: setExMonitor_def | wp)+

lemma dmo_setExMonitor_wp[wp]:
  "\<lbrace>\<lambda>s. P (s\<lparr>machine_state := machine_state s \<lparr>exclusive_state := es\<rparr>\<rparr>)\<rbrace>
   do_machine_op (setExMonitor es)
   \<lbrace>\<lambda>_. P\<rbrace>"
  apply (simp add: do_machine_op_def)
  apply (wp modify_wp | wpc)+
  apply clarsimp
  apply (erule use_valid)
   apply wp
  apply simp
  done

lemma valid_state_exclusive_state_update[iff]:
  "valid_state (s\<lparr>machine_state := machine_state s\<lparr>exclusive_state := es\<rparr>\<rparr>) = valid_state s"
  by (simp add: valid_state_def valid_irq_states_def valid_machine_state_def)

lemma cur_tcb_exclusive_state_update[iff]:
  "cur_tcb (s\<lparr>machine_state := machine_state s\<lparr>exclusive_state := es\<rparr>\<rparr>) = cur_tcb s"
  by (simp add: cur_tcb_def)

lemma invs_exclusive_state_update[iff]:
  "invs (s\<lparr>machine_state := machine_state s\<lparr>exclusive_state := es\<rparr>\<rparr>) = invs s"
  by (simp add: invs_def)

(* FIXME: clagged from AInvs.do_user_op_invs *)
lemma do_user_op_if_invs[Arch_assms]:
  "\<lbrace>invs and ct_running\<rbrace>
   do_user_op_if f tc
   \<lbrace>\<lambda>_. invs and ct_running\<rbrace>"
  apply (simp add: do_user_op_if_def split_def)
  apply (wp do_machine_op_ct_in_state device_update_invs | wp (once) dmo_invs | simp)+
  apply (clarsimp simp: user_mem_def user_memory_update_def simpler_modify_def restrict_map_def
                        invs_def cur_tcb_def ptable_rights_s_def ptable_lift_s_def)
  apply (frule ptable_rights_imp_frame)
    apply fastforce
   apply simp
  apply (clarsimp simp: valid_state_def device_frame_in_device_region)
  done

crunch do_user_op_if
  for domain_sep_inv[Arch_assms, wp]: "domain_sep_inv irqs st"
  (ignore: user_memory_update)

crunch do_user_op_if
  for valid_sched[Arch_assms, wp]: "valid_sched"
  (ignore: user_memory_update)

crunch do_user_op_if
  for irq_masks[Arch_assms, wp]: "\<lambda>s. P (irq_masks_of_state s)"
  (ignore: user_memory_update wp: dmo_wp no_irq)

crunch do_user_op_if
  for valid_list[Arch_assms, wp]: "valid_list"
  (ignore: user_memory_update)

lemma do_user_op_if_scheduler_action[Arch_assms, wp]:
  "do_user_op_if f tc \<lbrace>\<lambda>s. P (scheduler_action s)\<rbrace>"
  by (simp add: do_user_op_if_def | wp | wpc)+

lemma do_user_op_silc_inv[Arch_assms, wp]:
  "do_user_op_if f tc \<lbrace>silc_inv aag st\<rbrace>"
  apply (simp add: do_user_op_if_def)
  apply (wp | wpc | simp)+
  done

lemma do_user_op_pas_refined[Arch_assms, wp]:
  "do_user_op_if f tc \<lbrace>pas_refined aag\<rbrace>"
  apply (simp add: do_user_op_if_def)
  apply (wp | wpc | simp)+
  done

crunch do_user_op_if
  for cur_thread[Arch_assms, wp]: "\<lambda>s. P (cur_thread s)"
  and cur_domain[Arch_assms, wp]: "\<lambda>s. P (cur_domain s)"
  and idle_thread[Arch_assms, wp]: "\<lambda>s. P (idle_thread s)"
  and domain_fields[Arch_assms, wp]: "domain_fields P"
  (ignore: user_memory_update)

lemma do_use_op_guarded_pas_domain[Arch_assms, wp]:
  "do_user_op_if f tc \<lbrace>guarded_pas_domain aag\<rbrace>"
  by (rule guarded_pas_domain_lift; wp)

lemma tcb_arch_ref_tcb_context_set[Arch_assms, simp]:
  "tcb_arch_ref (tcb_arch_update (arch_tcb_context_set tc) tcb) = tcb_arch_ref tcb"
  by (simp add: tcb_arch_ref_def)

crunch arch_activate_idle_thread, arch_switch_to_thread
  for cur_thread[Arch_assms, wp]: "\<lambda>s. P (cur_thread s)"

lemma arch_activate_idle_thread_scheduler_action[Arch_assms, wp]:
  "arch_activate_idle_thread t \<lbrace>\<lambda>s :: det_state. P (scheduler_action s)\<rbrace>"
  by (wpsimp simp: arch_activate_idle_thread_def)

crunch handle_vm_fault, handle_hypervisor_fault
  for domain_fields[Arch_assms, wp]: "domain_fields P"
  (ignore: getFAR getDFSR getIFSR)

lemma arch_perform_invocation_noErr[Arch_assms, wp]:
  "\<lbrace>\<top>\<rbrace> arch_perform_invocation a -, \<lbrace>Q\<rbrace>"
  by (wpsimp simp: arch_perform_invocation_def)

lemma arch_invoke_irq_control_noErr[Arch_assms, wp]:
  "\<lbrace>\<top>\<rbrace> arch_invoke_irq_control a -, \<lbrace>Q\<rbrace>"
  by (cases a; wpsimp)

crunch cleanCacheRange_PoU, cleanCacheRange_RAM
  for irq_state[wp]: "\<lambda>s. P (irq_state s)"
  (ignore_del: cleanCacheRange_PoU cleanByVA_PoU cleanL2Range dsb cleanByVA)

crunch init_arch_objects
  for irq_state_of_state[Arch_assms, wp]: "\<lambda>s. P (irq_state_of_state s)"
  (wp: crunch_wps dmo_wp ignore: do_machine_op)

lemma getActiveIRQ_None[Arch_assms]:
  "(None,s') \<in> fst (do_machine_op (getActiveIRQ False) s) \<Longrightarrow>
   irq_at (irq_state (machine_state s) + 1) (irq_masks (machine_state s)) = None"
  apply (erule use_valid)
   apply (wp dmo_getActiveIRQ_wp)
  by simp

lemma getActiveIRQ_Some[Arch_assms]:
  "(Some i, s') \<in> fst (do_machine_op (getActiveIRQ False) s)
   \<Longrightarrow> irq_at (irq_state (machine_state s) + 1) (irq_masks (machine_state s)) = Some i"
  apply (erule use_valid)
   apply (wp dmo_getActiveIRQ_wp)
  by simp

lemma idle_equiv_as_globals_equiv:
  "arm_global_pd (arch_state s) \<noteq> idle_thread s
   \<Longrightarrow> idle_equiv st s =
       globals_equiv (st\<lparr>arch_state := arch_state s, machine_state := machine_state s,
                         kheap:= (kheap st)(arm_global_pd (arch_state s) :=
                                              kheap s (arm_global_pd (arch_state s))),
                                            cur_thread := cur_thread s\<rparr>) s"
  by (clarsimp simp: idle_equiv_def globals_equiv_def tcb_at_def2)

lemma idle_globals_lift:
  assumes g: "\<And>st. \<lbrace>globals_equiv st and P\<rbrace> f \<lbrace>\<lambda>_. globals_equiv st\<rbrace>"
  assumes i: "\<And>s. P s \<Longrightarrow> arm_global_pd (arch_state s) \<noteq> idle_thread s"
  shows "\<lbrace>idle_equiv st and P\<rbrace> f \<lbrace>\<lambda>_. idle_equiv st\<rbrace>"
  apply (clarsimp simp: valid_def)
  apply (subgoal_tac "arm_global_pd (arch_state s) \<noteq> idle_thread s")
   apply (subst (asm) idle_equiv_as_globals_equiv,simp+)
   apply (frule use_valid[OF _ g])
    apply simp+
   apply (clarsimp simp: idle_equiv_def globals_equiv_def tcb_at_def2)
  apply (erule i)
  done

lemma idle_equiv_as_globals_equiv_scheduler:
  "arm_global_pd (arch_state s) \<noteq> idle_thread s
   \<Longrightarrow> idle_equiv st s =
       globals_equiv_scheduler (st\<lparr>arch_state := arch_state s, machine_state := machine_state s,
                                   kheap:= (kheap st)(arm_global_pd (arch_state s) :=
                                                        kheap s (arm_global_pd (arch_state s)))\<rparr>) s"
  by (clarsimp simp: idle_equiv_def tcb_at_def2 globals_equiv_scheduler_def
                     arch_globals_equiv_scheduler_def)

lemma idle_globals_lift_scheduler:
  assumes g: "\<And>st. \<lbrace>globals_equiv_scheduler st and P\<rbrace> f \<lbrace>\<lambda>_. globals_equiv_scheduler st\<rbrace>"
  assumes i: "\<And>s. P s \<Longrightarrow> arm_global_pd (arch_state s) \<noteq> idle_thread s"
  shows "\<lbrace>idle_equiv st and P\<rbrace> f \<lbrace>\<lambda>_. idle_equiv st\<rbrace>"
  apply (clarsimp simp: valid_def)
  apply (subgoal_tac "arm_global_pd (arch_state s) \<noteq> idle_thread s")
   apply (subst (asm) idle_equiv_as_globals_equiv_scheduler,simp+)
   apply (frule use_valid[OF _ g])
    apply simp+
   apply (clarsimp simp: idle_equiv_def globals_equiv_scheduler_def tcb_at_def2)
  apply (erule i)
  done

lemma invs_pd_not_idle_thread[intro]:
  "invs s \<Longrightarrow> arm_global_pd (arch_state s) \<noteq> idle_thread s"
  by (fastforce simp: invs_def valid_state_def valid_global_objs_def
                      obj_at_def valid_idle_def pred_tcb_at_def empty_table_def)

lemma kernel_entry_if_idle_equiv[Arch_assms]:
  "\<lbrace>invs and (\<lambda>s. e \<noteq> Interrupt \<longrightarrow> ct_active s) and domain_sep_inv irqs st' and idle_equiv st
         and (\<lambda>s. ct_idle s \<longrightarrow> tc = idle_context s)\<rbrace>
   kernel_entry_if e tc
   \<lbrace>\<lambda>_. idle_equiv st\<rbrace>"
  apply (rule hoare_pre)
   apply (rule idle_globals_lift)
    apply (wp kernel_entry_if_globals_equiv)
    apply force
   apply (fastforce intro!: invs_pd_not_idle_thread)+
  done

lemmas handle_preemption_idle_equiv[Arch_assms, wp] =
  idle_globals_lift[OF handle_preemption_globals_equiv invs_pd_not_idle_thread, simplified]

lemmas schedule_if_idle_equiv[Arch_assms, wp] =
  idle_globals_lift_scheduler[OF schedule_if_globals_equiv_scheduler invs_pd_not_idle_thread, simplified]

lemma do_user_op_if_idle_equiv[Arch_assms, wp]:
  "\<lbrace>idle_equiv st and invs\<rbrace>
   do_user_op_if uop tc
   \<lbrace>\<lambda>_. idle_equiv st\<rbrace>"
  unfolding do_user_op_if_def
  by (wpsimp wp: dmo_user_memory_update_idle_equiv dmo_device_memory_update_idle_equiv)

lemma not_in_global_refs_vs_lookup:
  "\<lbrakk> (\<exists>\<unrhd>p) s; valid_vs_lookup s; valid_global_refs s; valid_arch_state s; valid_global_objs s \<rbrakk>
   \<Longrightarrow> p \<notin> global_refs s"
  apply (clarsimp dest!: valid_vs_lookupD)
  apply (drule(1) valid_global_refsD2)
  apply (simp add: cap_range_def)
  apply blast
  done

lemma kernel_entry_if_valid_pdpt_objs[wp]:
 "\<lbrace>valid_pdpt_objs and invs and (\<lambda>s. e \<noteq> Interrupt \<longrightarrow> ct_active s)\<rbrace>
  kernel_entry_if e tc
  \<lbrace>\<lambda>_. valid_pdpt_objs\<rbrace>"
  apply (case_tac "e = Interrupt")
   apply (simp add: kernel_entry_if_def)
   apply (wp | wpc | simp add: kernel_entry_if_def)+
    apply (wpsimp simp: ran_tcb_cap_cases arch_tcb_update_aux2
                    wp: hoare_weak_lift_imp thread_set_invs_trivial)+
  done

lemma kernel_entry_if_valid_vspace_objs_if[Arch_assms, wp]:
  "\<lbrace>valid_vspace_objs_if and invs and (\<lambda>s. e \<noteq> Interrupt \<longrightarrow> ct_active s)\<rbrace>
   kernel_entry_if e tc
   \<lbrace>\<lambda>_. valid_vspace_objs_if\<rbrace>"
  by wpsimp

lemma handle_preemption_if_valid_pdpt_objs[Arch_assms, wp]:
  "\<lbrace>valid_vspace_objs_if\<rbrace> handle_preemption_if a \<lbrace>\<lambda>rv s. valid_vspace_objs_if s\<rbrace>"
  by (wpsimp simp: handle_preemption_if_def)

lemma schedule_if_valid_pdpt_objs[Arch_assms, wp]:
  "\<lbrace>valid_vspace_objs_if\<rbrace> schedule_if a \<lbrace>\<lambda>rv s. valid_vspace_objs_if s\<rbrace>"
  by (simp add: schedule_if_def | wp)+

lemma do_user_op_if_valid_pdpt_objs[Arch_assms, wp]:
  "\<lbrace>valid_vspace_objs_if\<rbrace> do_user_op_if a b \<lbrace>\<lambda>rv s. valid_vspace_objs_if s\<rbrace>"
  by (simp add: do_user_op_if_def | wp | wpc)+

lemma valid_vspace_objs_if_ms_update[Arch_assms, simp]:
  "valid_vspace_objs_if (machine_state_update f s) = valid_vspace_objs_if s"
  by auto

lemma do_user_op_if_irq_state_of_state[Arch_assms]:
  "do_user_op_if utf uc \<lbrace>\<lambda>s. P (irq_state_of_state s)\<rbrace>"
  apply (rule hoare_pre)
  apply (simp add: do_user_op_if_def user_memory_update_def | wp dmo_wp | wpc)+
  done

lemma do_user_op_if_irq_masks_of_state[Arch_assms]:
  "do_user_op_if utf uc \<lbrace>\<lambda>s. P (irq_masks_of_state s)\<rbrace>"
  apply (rule hoare_pre)
  apply (simp add: do_user_op_if_def user_memory_update_def | wp dmo_wp | wpc)+
  done

lemma do_user_op_if_irq_measure_if[Arch_assms]:
  "do_user_op_if utf uc \<lbrace>\<lambda>s. P (irq_measure_if s)\<rbrace>"
  apply (rule hoare_pre)
  apply (simp add: do_user_op_if_def user_memory_update_def irq_measure_if_def
         | wps |wp dmo_wp | wpc)+
  done

crunch set_flags, arch_post_set_flags
  for irq_states_of_state[wp]: "\<lambda>s. P (irq_state_of_state s)"

lemma checked_cap_insert_valid_irq_states[wp]:
  "check_cap_at a b (check_cap_at c d (cap_insert a b e)) \<lbrace>valid_irq_states\<rbrace>"
  by (wpsimp simp: check_cap_at_def)+

crunch set_mcpriority
  for valid_irq_states[wp]: valid_irq_states

lemma invoke_tcb_irq_state_inv[Arch_assms]:
  "\<lbrace>(\<lambda>s. irq_state_inv st s) and domain_sep_inv False (sta :: det_state) and valid_irq_states
                             and tcb_inv_wf tinv and K (irq_is_recurring irq st)\<rbrace>
   invoke_tcb tinv
   \<lbrace>\<lambda>_ s. irq_state_inv st s\<rbrace>, \<lbrace>\<lambda>_. irq_state_next st\<rbrace>"
  apply (case_tac tinv)
       apply ((wp hoare_vcg_if_lift mapM_x_wp[OF _ subset_refl]
               | wpc
               | simp split del: if_split add: check_cap_at_def
               | clarsimp
               | wp (once) irq_state_inv_triv)+)[3]
    defer
      apply ((wp irq_state_inv_triv | simp)+)[2]
    apply (simp add: split_def cong: option.case_cong)
 by (clarsimp split del: if_split cong: conj_cong
     | wp hoare_vcg_all_liftE_R hoare_vcg_all_lift hoare_vcg_const_imp_liftE_R
         checked_cap_insert_domain_sep_inv cap_delete_deletes
         cap_delete_irq_state_inv[where st=st and sta=sta and irq=irq]
         cap_delete_irq_state_next[where st=st and sta=sta and irq=irq]
         cap_delete_valid_cap cap_delete_cte_at
      | wpc
      | simp add: emptyable_def tcb_cap_cases_def tcb_cap_valid_def
                  tcb_at_st_tcb_at option_update_thread_def
      | strengthen use_no_cap_to_obj_asid_strg
      | wp (once) irq_state_inv_triv hoare_drop_imps
      | clarsimp split: option.splits | intro impI conjI allI)+

crunch freeMemory
  for irq_masks[wp]: "\<lambda>s. P (irq_masks s)"
  (wp: mapM_x_wp)

lemma valid_irq_states_kheap_update[simp]:
  "valid_irq_states (kheap_update f s) = valid_irq_states s"
  by (simp add: valid_irq_states_def)

crunch delete_objects
  for valid_irq_states[wp]: valid_irq_states
  (wp: dmo_machine_state_lift simp: crunch_simps detype_def)

lemma arch_post_reset_untyped_irq_state_of_state[wp]:
  "arch_post_reset_untyped dev sz \<lbrace>\<lambda>s. P (irq_state_of_state s)\<rbrace>"
  unfolding arch_post_reset_untyped_def
  by (wpsimp wp: dmo_wp simp: dsb_def invalidate_I_PoU_def isb_def)

lemma reset_untyped_cap_irq_state_inv[Arch_assms]:
  "\<lbrace>irq_state_inv st and domain_sep_inv False (sta :: det_state) and valid_irq_states and K (irq_is_recurring irq st)\<rbrace>
   reset_untyped_cap slot
   \<lbrace>\<lambda>y. irq_state_inv st\<rbrace>, \<lbrace>\<lambda>y. irq_state_next st\<rbrace>"
  apply (cases "irq_is_recurring irq st", simp_all)
  apply (simp add: reset_untyped_cap_def)
  apply (rule hoare_pre)
  by (wp no_irq_clearMemory hoare_vcg_const_imp_lift set_cap_domain_sep_inv
         hoare_post_addE[where Q'="domain_sep_inv False sta and valid_irq_states", OF mapME_x_wp']
         get_cap_wp preemption_point_irq_state_inv'[where irq=irq]
      | rule hoare_vcg_conj_lift
      | rule irq_state_inv_triv
      | simp add: unless_def
      | wp (once) dmo_wp
      | fastforce)+

crunch
  handle_vm_fault, handle_hypervisor_fault
  for irq_state_of_state[Arch_assms, wp]: "\<lambda>s. P (irq_state_of_state s)"
  (wp: crunch_wps dmo_wp simp: crunch_simps simp: getDFSR_def getFAR_def getIFSR_def)

text \<open>Not true of invoke_untyped any more.\<close>
crunch create_cap
  for irq_state_of_state[Arch_assms, wp]: "\<lambda>s. P (irq_state_of_state s)"
  (ignore: freeMemory
      wp: dmo_wp modify_wp crunch_wps
    simp: freeMemory_def storeWord_def clearMemory_def
          machine_op_lift_def machine_rest_lift_def mapM_x_defsym)

crunch arch_invoke_irq_control
  for irq_state_of_state[Arch_assms, wp]: "\<lambda>s. P (irq_state_of_state s)"
  (wp: dmo_wp crunch_wps simp: crunch_simps setIRQTrigger_def machine_op_lift_def machine_rest_lift_def)

lemma handle_reserved_irq_non_kernel_IRQs[Arch_assms]:
  "\<lbrace>P and K (irq \<notin> non_kernel_IRQs)\<rbrace> handle_reserved_irq irq \<lbrace>\<lambda>_. P\<rbrace>"
  by (wpsimp simp: handle_reserved_irq_def)

lemma thread_set_pas_refined[Arch_assms]:
  assumes cps: "\<And>tcb. \<forall>(getF, v)\<in>ran tcb_cap_cases. getF (f tcb) = getF tcb"
  assumes st: "\<And>tcb. tcb_state (f tcb) = tcb_state tcb"
  assumes ntfn: "\<And>tcb. tcb_bound_notification (f tcb) = tcb_bound_notification tcb"
  assumes dom: "\<And>tcb. tcb_domain (f tcb) = tcb_domain tcb"
  shows "thread_set f t \<lbrace>pas_refined aag\<rbrace>"
  by (wpsimp wp: tcb_domain_map_wellformed_lift_strong thread_set_state_vrefs thread_set_edomains[OF dom]
           simp: pas_refined_def state_objs_to_policy_def
      | wps thread_set_caps_of_state_trivial[OF cps]
            thread_set_thread_st_auth_trivT[OF st]
            thread_set_thread_bound_ntfns_trivT[OF ntfn])+

lemma thread_set_context_state_hyp_refs_of:
  "thread_set (tcb_arch_update (arch_tcb_context_set ctxt)) t \<lbrace>\<lambda>s. P (state_hyp_refs_of s)\<rbrace>"
  by (wpsimp simp: thread_set_def wp: set_object_wp)

lemma thread_set_context_pas_refined[Arch_assms]:
  "thread_set (tcb_arch_update (arch_tcb_context_set ctxt)) t \<lbrace>pas_refined aag\<rbrace>"
  unfolding pas_refined_def state_objs_to_policy_def
  apply (rule hoare_weaken_pre)
   apply (wpsimp wp: tcb_domain_map_wellformed_lift_strong thread_set_edomains)
   apply (wps thread_set_state_vrefs thread_set_context_state_hyp_refs_of)
   apply (rule hoare_lift_Pf2[where f="caps_of_state"])
    apply (rule hoare_lift_Pf2[where f="thread_st_auth"])
     apply (rule hoare_lift_Pf2[where f="thread_bound_ntfns"])
      apply wp
     apply (wpsimp wp: thread_set_thread_bound_ntfns_trivT)
    apply (wpsimp wp: thread_set_thread_st_auth_trivT)
   apply (wpsimp wp: thread_set_caps_of_state_trivial simp: ran_tcb_cap_cases)
  apply simp
  done

lemmas [Arch_assms] =
  handle_hypervisor_fault_inv
  init_arch_objects_irq_masks
  retype_region_irq_masks
  retype_region_irq_state_of_state
  arch_perform_invocation_irq_state_of_state

lemmas ADT_IF_2_assms = Arch_assms (* extract accumulated assumptions *)

end (* Arch *)

global_interpretation ADT_IF_2?: ADT_IF_2
proof goal_cases
  case 1 show ?case
    by (unfold_locales; (fact ARM.ADT_IF_2_assms)?)
qed

sublocale valid_initial_state \<subseteq> valid_initial_state?: ADT_valid_initial_state ..

end
