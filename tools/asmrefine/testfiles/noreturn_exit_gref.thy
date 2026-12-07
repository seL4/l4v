(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

theory noreturn_exit_gref
  imports
    noreturn_exit
    "AsmRefine.SimplExport"
    "AsmRefine.ProveGraphRefine"
begin

(* Test that SimplExport works with exiting functions and DONT_RETURN exit stubs. *)

locale graph_refine = target +
  fixes domain
  assumes globals_list_distinct: "globals_list_distinct domain symbol_table globals_list"
  assumes globals_list_ok: "\<forall>g \<in> set globals_list. global_data_ok symbol_table g"
begin

ML \<open>
emit_C_everything_relative @{context}
  (CalculateState.get_csenv @{theory} "noreturn_exit.c" |> the)
  "noreturn_exit_Cfuns.txt" "noreturn_exit"
\<close>

lemma globals_list_valid:
  "globals_list_valid symbol_table t_hrs_' t_hrs_'_update globals_list"
  by (rule globals_list_valid_optimisation[OF _ _ globals_list_ok])
     (simp_all add: noreturn_exit_global_addresses.global_data_list_def global_data_defs
                    global_data_valid)

lemma global_acc_valid:
  "global_acc_valid t_hrs_' t_hrs_'_update"
  by (simp add: global_acc_valid_def)

end

consts encode_machine_state :: "machine_state \<Rightarrow> unit \<times> nat"

ML \<open>
val funs = ParseGraph.funs @{theory} "noreturn_exit_Cfuns.txt"
\<close>

local_setup \<open>add_field_h_val_rewrites #> add_field_to_bytes_rewrites\<close>

context graph_refine
begin

local_setup \<open>add_globals_swap_rewrites @{thms noreturn_exit_global_addresses.global_data_mems}\<close>

definition simpl_invariant :: "globals myvars set" where
  "simpl_invariant =
     {s. const_globals_in_memory symbol_table globals_list (hrs_mem (t_hrs_' (globals s))) \<and>
         htd_safe domain (hrs_htd (t_hrs_' (globals s)))}"

abbreviation (input)
  "ghost_assns_from_globals \<equiv> (K (K 0 :: ghost_assertions) o ghost'state_' :: globals \<Rightarrow> _)"

text \<open>Prove graph refinement for all functions in the file.\<close>
ML \<open>
ProveSimplToGraphGoals.test_all_graph_refine_proofs_parallel
  funs
  (CalculateState.get_csenv @{theory} "noreturn_exit.c" |> the)
  @{context}
  (ProveSimplToGraphGoals.no_debug ())
\<close>

end

end
