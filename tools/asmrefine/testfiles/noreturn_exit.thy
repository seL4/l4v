(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

theory noreturn_exit
  imports
    "CParser.CTranslation"
    "AsmRefine.GlobalsSwap"
begin

(* Parse noreturn test files. Separate theory, because GraphRefine has name clashes
   with the C parser. *)

declare [[populate_globals=true]]

typedecl machine_state
typedecl cghost_state

external_file "noreturn_exit.c"
install_C_file "noreturn_exit.c" [machinety=machine_state, ghostty=cghost_state]

setup \<open>DefineGlobalsList.define_globals_list_i "noreturn_exit.c" @{typ globals}\<close>

locale target = noreturn_exit_global_addresses
begin

abbreviation "globals_list \<equiv> noreturn_exit_global_addresses.global_data_list"

lemmas global_data_defs = noreturn_exit_global_addresses.global_data_defs

end

end
