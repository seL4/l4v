(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

theory noreturn_exit_errors
imports Expect_Errors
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

setup \<open>expect_C_errors [
  ("errors/exit_with_body.c", "DONT_RETURN on function f, which has a translated body"),
  ("errors/exit_no_modifies.c", "DONT_RETURN function exit_stub needs a MODIFIES annotation"),
  ("errors/exit_not_noreturn.c", "DONT_RETURN function exit_stub is not declared noreturn"),
  ("errors/exit_fnspec.c", "FNSPEC is not supported for DONT_RETURN function exit_stub"),
  ("errors/exit_caller_returns.c",
   "Function f calls exit_stub, which is or calls a DONT_RETURN function, \
   \but f is not declared noreturn"),
  ("errors/exit_return.c",
   "return statement in function f, which is or calls a DONT_RETURN function"),
  ("errors/exit_in_loop.c",
   "Call to exit_stub, which is or calls a DONT_RETURN function, \
   \inside a loop or switch statement"),
  ("errors/exit_in_switch.c",
   "Call to exit_stub, which is or calls a DONT_RETURN function, \
   \inside a loop or switch statement"),
  ("errors/exit_value.c",
   "Function exit_stub, which is or calls a DONT_RETURN function, \
   \must have return type void"),
  ("errors/exit_address.c",
   "Function exit_stub, which is or calls a DONT_RETURN function, \
   \is used other than in a direct call"),
  ("errors/exit_recursive.c",
   "Function f, which is or calls a DONT_RETURN function, is recursive")]\<close>

end
