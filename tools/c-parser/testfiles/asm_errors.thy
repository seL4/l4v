(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

(* Tests for inline asm staments, with error cases for operand syntax and types
   and positive test cases for supported operand forms. *)

theory asm_errors
imports Expect_Errors
begin

external_file "asm_errors_signed_output.c"
external_file "asm_errors_narrow_output.c"
external_file "asm_errors_ptr_output.c"
external_file "asm_errors_nonlval_output.c"
external_file "asm_errors_wide_input.c"
external_file "asm_errors_struct_input.c"
external_file "asm_ok.c"

setup \<open>expect_C_errors [
  ("asm_errors_signed_output.c",
   "asm output operand \"=r\"(v) has type int. Only unsigned"),
  ("asm_errors_narrow_output.c",
   "asm output operand \"=r\"(v) has type unsigned_short. Its width (16)"),
  ("asm_errors_ptr_output.c",
   "asm output operand \"=r\"(p) has type ptr_to_unsigned_long"),
  ("asm_errors_nonlval_output.c",
   "asm output operand \"=r\"(...) is not an lvalue"),
  ("asm_errors_struct_input.c",
   "asm input operand \"r\"(x) has type struct_s_C, which is not a scalar")]\<close>

(* Test for 32-bit targets only, where unsigned long long is wider than the machine word *)
setup \<open>
  if ImplementationNumbers.llongWidth > ImplementationNumbers.ptrWidth
  then expect_C_error ("asm_errors_wide_input.c",
                       "asm input operand \"r\"(x) has type unsigned_longlong, which is wider")
  else I
\<close>

(* Check that supported operand forms are accepted *)
install_C_file "asm_ok.c"

context asm_ok
begin
thm good_body_def
end

end
