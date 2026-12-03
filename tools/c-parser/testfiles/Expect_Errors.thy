(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

theory Expect_Errors
imports "CParser.CTranslation"
begin

(* A function for checking that the parser rejects a C file with a specific error
   message. Usage:

     external_file "errors/foo.c"
     external_file "errors/bar.c"

     setup \<open>expect_C_errors [
       ("errors/foo.c", "part of the expected error message for foo"),
       ("errors/bar.c", "part of the expected error message for bar")]\<close>

   File names are relative to the theory that contains the setup command. The test
   fails if a file raises no error or if raises an error message that does not
   contain the expected text. *)

ML \<open>
fun expect_C_error (file, expected) thy =
  case Exn.capture (IsarInstall.interactive_install file) thy of
    Exn.Res _ => error ("Expected " ^ file ^ " to be rejected")
  | Exn.Exn (ERROR msg) =>
      if String.isSubstring expected msg
      then (writeln (file ^ ": rejected as expected"); thy)
      else error ("Unexpected error message for " ^ file ^ ":\n" ^ msg ^
                  "\nExpected message to contain:\n" ^ expected)
  | Exn.Exn exn => Exn.reraise exn

val expect_C_errors = fold expect_C_error
\<close>

end
