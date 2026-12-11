(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

theory noreturn_exit
imports "CParser.CTranslation"
begin

external_file "noreturn_exit.c"
install_C_file "noreturn_exit.c"

context noreturn_exit
begin

section \<open>Generated bodies\<close>

(* Exit stubs have a normal DONT_TRANSLATE extern_spec body followed by THROW *)
lemma
  "restore_user_context_body \<equiv>
     extern_spec_body
       (\<lambda>s t. t may_only_modify_globals s in [phantom_machine_state])
       {(s, t). ((), globals t) \<in> extern_semantics ''restore_user_context'' () (globals s)};;
     THROW"
  by (fact restore_user_context_body_def)

lemma
  "fastpath_restore_body \<equiv>
     extern_spec_body
       (\<lambda>s t. t may_only_modify_globals s in [phantom_machine_state, t_hrs])
       {(s, t). ((), globals t) \<in>
                  extern_semantics ''fastpath_restore'' (badge_' s, msgInfo_' s) (globals s)};;
     THROW"
  by (fact fastpath_restore_body_def)

(* noreturn functions that call exiting functions have no TRY/CATCH around the body *)
lemma
  "slowpath_body \<equiv> CALL handleSyscall(\<acute>syscall);; CALL restore_user_context()"
  by (fact slowpath_body_def)

lemma
  "\<nexists>c. fastpath_call_body = TRY c CATCH SKIP END"
  by (simp add: fastpath_call_body_def)

(* DONT_TRANSLATE functions without DONT_RETURN are translated as usual even if
   the have a noreturn compiler attribute and do not get a THROW body *)
lemma
  "halt_body \<equiv>
     extern_spec_body
       (\<lambda>s t. t may_not_modify_globals s)
       {(s, t). ((), globals t) \<in> extern_semantics ''halt'' () (globals s)}"
  by (fact halt_body_def)

(* Functions that call only these keep their TRY/CATCH *)
lemma
  "panic_body \<equiv> TRY \<acute>ksState :== \<acute>code;; CALL halt() CATCH SKIP END"
  by (fact panic_body_def)


section \<open>Modifies theorems\<close>

(* For exiting functions the modifies condition has an additional abrupt postcondition *)
lemma
  "\<forall>\<sigma>. \<Gamma> \<turnstile>\<^bsub>/UNIV\<^esub> {\<sigma>}
                  Call restore_user_context_'proc
                  {t. t may_only_modify_globals \<sigma> in [phantom_machine_state]},
                  {t. t may_only_modify_globals \<sigma> in [phantom_machine_state]}"
  by (fact restore_user_context_modifies)

lemma
  "\<forall>\<sigma>. \<Gamma> \<turnstile>\<^bsub>/UNIV\<^esub> {\<sigma>}
                  Call slowpath_'proc
                  {t. t may_only_modify_globals \<sigma> in [ksState, phantom_machine_state]},
                  {t. t may_only_modify_globals \<sigma> in [ksState, phantom_machine_state]}"
  by (fact slowpath_modifies)

lemma
  "\<forall>\<sigma>. \<Gamma> \<turnstile>\<^bsub>/UNIV\<^esub> {\<sigma>}
                  Call fastpath_call_'proc
                  {t. t may_only_modify_globals \<sigma> in [ksState, phantom_machine_state, t_hrs]},
                  {t. t may_only_modify_globals \<sigma> in [ksState, phantom_machine_state, t_hrs]}"
  by (fact fastpath_call_modifies)

(* All other functions as usual *)
lemma
  "\<forall>\<sigma>. \<Gamma> \<turnstile>\<^bsub>/UNIV\<^esub> {\<sigma>} Call panic_'proc {t. t may_only_modify_globals \<sigma> in [ksState]}"
  by (fact panic_modifies)

thm halt_modifies checked_modifies handleSyscall_modifies


section \<open>Reasoning about exiting functions\<close>

(* Exiting functions do not return return normally, so the normal postcondition is empty.
   For exit stubs this follows from the THROW in the body. Make these _spec rules in the example. *)
lemma restore_user_context_spec:
  "\<Gamma> \<turnstile> UNIV Call restore_user_context_'proc {},UNIV"
  apply vcg
  apply (fastforce simp: meq_def mex_def intro: globals.equality)
  done

lemma fastpath_restore_spec:
  "\<Gamma> \<turnstile> UNIV Call fastpath_restore_'proc {},UNIV"
  apply vcg
  apply (fastforce simp: meq_def mex_def intro: globals.equality)
  done

(* For callers of DONT_RETURN functions it follows from the spec of the DONT_RETURN function. *)
lemma slowpath_noreturn:
  "\<Gamma> \<turnstile> UNIV Call slowpath_'proc {},UNIV"
  apply vcg
  apply simp
  done

lemma fastpath_call_noreturn:
  "\<Gamma> \<turnstile> UNIV Call fastpath_call_'proc {},UNIV"
  apply vcg
  apply simp
  done

(* spec rule for handleSyscall to use below *)
lemma handleSyscall_spec:
  "\<forall>\<sigma>. \<Gamma> \<turnstile> {\<sigma>}
           Call handleSyscall_'proc
           \<lbrace>\<acute>ksState = \<^bsup>\<sigma>\<^esup>ksState + \<^bsup>\<sigma>\<^esup>syscall\<rbrace>"
  by vcg

(* The state at exit is described by the abrupt postcondition *)
lemma slowpath_spec:
  "\<forall>\<sigma>. \<Gamma> \<turnstile> {\<sigma>}
           Call slowpath_'proc
           {},
           \<lbrace>\<acute>ksState = \<^bsup>\<sigma>\<^esup>ksState + \<^bsup>\<sigma>\<^esup>syscall\<rbrace>"
  (* unfold so we can see the body *)
  apply (hoare_rule HoarePartial.ProcNoRec1)
  (* vcg uses both modifies and spec rule for restore_user_context, and because it only
     modifies machine state, we get that the abrupt post condition is unchanged *)
  apply vcg_step
  (* normal vcg application for normal handleSyscall *)
  apply vcg_step
  (* trivial final proof obligation *)
  apply clarsimp
  done

(* The same, but automatic *)
lemma fastpath_call_spec:
  "\<forall>\<sigma>. \<Gamma> \<turnstile> {\<sigma>}
           Call fastpath_call_'proc
           {},
           \<lbrace>\<acute>ksState = (if \<^bsup>\<sigma>\<^esup>cptr = 0 then \<^bsup>\<sigma>\<^esup>ksState + 1 else 42)\<rbrace>"
  apply vcg
  apply simp
  done

end

end
