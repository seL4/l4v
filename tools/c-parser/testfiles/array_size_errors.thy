(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

theory array_size_errors
imports Expect_Errors
begin

text \<open>Negative tests for array size errors.\<close>

external_file "errors/zero_length_array.c"
external_file "errors/empty_initializer.c"
external_file "errors/unsized_local_array.c"
external_file "errors/nonconst_array_init.c"
external_file "errors/vla_array.c"

setup \<open>expect_C_errors [
  ("errors/zero_length_array.c",
   "Array has non-positive size 0; zero-length arrays are not supported"),
  ("errors/empty_initializer.c",
   "Empty initializer lists are not supported"),
  ("errors/unsized_local_array.c",
   "Array a in function f must have a size or an initializer"),
  ("errors/nonconst_array_init.c",
   "Array a initialized with non-constant expression"),
  ("errors/vla_array.c",
   "Variable n can't appear in a constant expression")]\<close>

end
