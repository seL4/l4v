(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

theory modifies_heap
imports "CParser.CTranslation"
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

ML \<open>
fun expect_error file expected thy =
  case Exn.capture (IsarInstall.interactive_install file) thy of
    Exn.Res _ => error ("expected " ^ file ^ " to be rejected")
  | Exn.Exn (ERROR msg) =>
      if String.isSubstring expected msg
      then (writeln (file ^ " Ok"); thy)
      else error ("Unexpected error message for " ^ file ^ ":\n" ^ msg)
  | Exn.Exn exn => Exn.reraise exn
\<close>

ML \<open>
  val _ =
    @{theory}
    |> expect_error "errors/heap_variable.c"
                    "Not allowed to use this as a variable name"
\<close>

end
