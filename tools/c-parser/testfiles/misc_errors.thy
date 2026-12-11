(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

theory misc_errors
imports Expect_Errors
begin

(* Negative tests for assorted parsing, typing and translation errors. *)

external_file "errors/addrlocal.c"
external_file "errors/bad_fldref.c"
external_file "errors/other_local_undec.c"
external_file "errors/simple_undeclared.c"
external_file "errors/unnamed_param.c"
external_file "parse_switch_failures.c"
external_file "bitfield.c"

setup \<open>expect_C_errors [
  ("errors/addrlocal.c", "taking address of value without one"),
  ("errors/bad_fldref.c", "Field \"z_C\" invalid fieldname"),
  ("errors/other_local_undec.c", "Bad variable reference: n"),
  ("errors/simple_undeclared.c", "Bad variable reference: m"),
  ("errors/unnamed_param.c", "Parameter #2 of function f has no name"),
  ("parse_switch_failures.c", "Switch case beginning here does not end with a break or return"),
  ("bitfield.c", "Bad types (int:3 and unsigned:5) as arguments to arithmetic op")]\<close>

end
