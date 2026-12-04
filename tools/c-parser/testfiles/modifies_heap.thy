(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

theory modifies_heap
imports Expect_Errors
begin

(* Tests for t_hrs in MODIFIES clauses *)

external_file "modifies_heap.c"
install_C_file "modifies_heap.c"

context modifies_heap
begin

lemma
  "write_mem_body \<equiv>
     extern_spec_body
       (\<lambda>s t. t may_only_modify_globals s in [t_hrs])
       {(s, t). ((), globals t) \<in> extern_semantics ''write_mem'' (addr_' s) (globals s)}"
  by (fact write_mem_body_def)

lemma
  "write_mem_machine_body \<equiv>
     extern_spec_body
       (\<lambda>s t. t may_only_modify_globals s in [phantom_machine_state, t_hrs])
       {(s, t). ((), globals t) \<in> extern_semantics ''write_mem_machine'' (addr_' s) (globals s)}"
  by (fact write_mem_machine_body_def)

lemma
  "\<forall>\<sigma>. \<Gamma> \<turnstile>\<^bsub>/UNIV\<^esub> {\<sigma>}
                  Call write_mem_'proc
                  {t. t may_only_modify_globals \<sigma> in [t_hrs]}"
  by (fact write_mem_modifies)

lemma
  "\<forall>\<sigma>. \<Gamma> \<turnstile>\<^bsub>/UNIV\<^esub> {\<sigma>}
                  Call write_mem_machine_'proc
                  {t. t may_only_modify_globals \<sigma> in [phantom_machine_state, t_hrs]}"
  by (fact write_mem_machine_modifies)

(* Callers *)
lemma
  "\<forall>\<sigma>. \<Gamma> \<turnstile>\<^bsub>/UNIV\<^esub> {\<sigma>}
                  Call write_caller_'proc
                  {t. t may_only_modify_globals \<sigma> in [t_hrs]}"
  by (fact write_caller_modifies)

lemma
  "\<forall>\<sigma>. \<Gamma> \<turnstile>\<^bsub>/UNIV\<^esub> {\<sigma>}
                  Call write_all_'proc
                  {t. t may_only_modify_globals \<sigma> in [phantom_machine_state, t_hrs, x]}"
  by (fact write_all_modifies)

end

(* t_hrs explicitly rejected instead of failing later in globals record name clash *)

external_file "errors/heap_variable.c"

setup \<open>expect_C_errors [
  ("errors/heap_variable.c", "Not allowed to use this as a variable name")]\<close>

end
