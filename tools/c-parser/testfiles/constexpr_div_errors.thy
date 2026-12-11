(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

theory constexpr_div_errors
imports Expect_Errors
begin

(* Negative tests for undefined division and modulus in constant expressions. *)

external_file "errors/const_div_overflow.c"
external_file "errors/const_mod_overflow.c"
external_file "errors/const_div_overflow_llong.c"
external_file "errors/const_mod_overflow_llong.c"
external_file "errors/const_div_zero.c"
external_file "errors/const_mod_zero.c"

setup \<open>expect_C_errors [
  ("errors/const_div_overflow.c", "Signed overflow"),
  ("errors/const_mod_overflow.c", "Signed overflow"),
  ("errors/const_div_overflow_llong.c", "Signed overflow"),
  ("errors/const_mod_overflow_llong.c", "Signed overflow"),
  ("errors/const_div_zero.c", "Division by zero in constant expression"),
  ("errors/const_mod_zero.c", "Division by zero in constant expression")]\<close>

end
