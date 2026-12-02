(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

theory noreturn_exit_errors
imports "CParser.CTranslation"
begin

(* Negative tests for DONT_RETURN and for functions that call DONT_RETURN functions. *)

external_file "errors/exit_with_body.c"
external_file "errors/exit_no_modifies.c"
external_file "errors/exit_not_noreturn.c"
external_file "errors/exit_fnspec.c"
external_file "errors/exit_caller_returns.c"
external_file "errors/exit_return.c"
external_file "errors/exit_in_loop.c"
external_file "errors/exit_in_switch.c"
external_file "errors/exit_value.c"
external_file "errors/exit_address.c"
external_file "errors/exit_recursive.c"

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
    |> expect_error "errors/exit_with_body.c"
                    "DONT_RETURN on function f, which has a translated body"
    |> expect_error "errors/exit_no_modifies.c"
                    "DONT_RETURN function exit_stub needs a MODIFIES annotation"
    |> expect_error "errors/exit_not_noreturn.c"
                    "DONT_RETURN function exit_stub is not declared noreturn"
    |> expect_error "errors/exit_fnspec.c"
                    "FNSPEC is not supported for DONT_RETURN function exit_stub"
    |> expect_error "errors/exit_caller_returns.c"
                    "Function f calls exit_stub, which is or calls a DONT_RETURN function, \
                    \but f is not declared noreturn"
    |> expect_error "errors/exit_return.c"
                    "return statement in function f, which is or calls a DONT_RETURN function"
    |> expect_error "errors/exit_in_loop.c"
                    "Call to exit_stub, which is or calls a DONT_RETURN function, \
                    \inside a loop or switch statement"
    |> expect_error "errors/exit_in_switch.c"
                    "Call to exit_stub, which is or calls a DONT_RETURN function, \
                    \inside a loop or switch statement"
    |> expect_error "errors/exit_value.c"
                    "Function exit_stub, which is or calls a DONT_RETURN function, \
                    \must have return type void"
    |> expect_error "errors/exit_address.c"
                    "Function exit_stub, which is or calls a DONT_RETURN function, \
                    \is used other than in a direct call"
    |> expect_error "errors/exit_recursive.c"
                    "Function f, which is or calls a DONT_RETURN function, is recursive"
\<close>

end
