(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

theory constexpr_div
imports "CParser.CTranslation"
begin

(* Check that division and modulus in constant folding truncates towards zero
   as in C, not as in default Isabelle div/mod. The enum values all become
   Isabelle constants, so we can just check their value by simp below. *)

external_file "constexpr_div.c"
install_C_file "constexpr_div.c"

lemma
  "div_pos_pos = 3"
  "div_neg_pos = -3"
  "div_pos_neg = -3"
  "div_neg_neg = 3"
  "mod_pos_pos = 1"
  "mod_neg_pos = -1"
  "mod_pos_neg = 1"
  "mod_neg_neg = -1"
  "div_min = - (2^31)"
  "mod_min = 0"
  "mod_max_neg = 0"
  by (simp_all add: signed_div_defs)

context constexpr_div
begin

(* check array size constant *)
lemma "\<Gamma> \<turnstile> \<lbrace>True\<rbrace> \<acute>ret__int :== CALL f() \<lbrace>\<acute>ret__int = 2\<rbrace>"
  by vcg simp

end

end
