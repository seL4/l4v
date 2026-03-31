(*
 * Copyright 2014, General Dynamics C4 Systems
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)


theory MachineMonad
  imports MachineTypes
begin

arch_requalify_types
  machine_state
  machine_state_rest
  machine_state_ext

arch_requalify_consts
  underlying_memory
  underlying_memory_update
  device_state
  device_state_update
  irq_masks
  machine_state_rest
  machine_state_rest_update

text \<open>
  The machine monad is used for operations on @{typ machine_state}, defined in
  @{theory ExecSpec.MachineTypes}.\<close>
type_synonym 'a machine_monad = "(unit, unit machine_state_ext, 'a) nondet_monad"

print_translation \<open>
  let
    fun machine_monad_tr' [Const (@{type_syntax unit}, _),
                           Const (@{type_syntax machine_state_ext}, _) $ Const (@{type_syntax unit}, _),
                           rv] =
      Syntax.const @{type_syntax machine_monad} $ rv
  in [(@{type_syntax nondet_monad}, K machine_monad_tr')] end
\<close>

type_synonym 'a machine_rest_monad = "(unit, machine_state_rest, 'a) nondet_monad"

definition machine_rest_lift :: "'a machine_rest_monad \<Rightarrow> 'a machine_monad" where
  "machine_rest_lift f \<equiv> do
     mr \<leftarrow> gets machine_state_rest;
     (r, mr') \<leftarrow> select_f (f (monad_state () mr));
     modify (\<lambda>s. s \<lparr> machine_state_rest := mr' \<rparr>);
     return r
   od"


definition ignore_failure :: "('c,'s,unit) nondet_monad \<Rightarrow> ('c,'s,unit) nondet_monad" where
  "ignore_failure f \<equiv>
     \<lambda>s. if fst (f s) = {} then ({((), mstate s)}, False) else (fst (f s), False)"

text \<open>The wrapper doesn't do anything for usual operations:\<close>

lemma failure_consistent:
  "\<lbrakk> empty_fail f; no_fail \<top> f \<rbrakk> \<Longrightarrow> ignore_failure f = f"
  by (auto simp: ignore_failure_def empty_fail_def no_fail_def)

text \<open>And it has the desired properties\<close>

lemma ef_ignore_failure[simp]:
  "empty_fail (ignore_failure f)"
  by (simp add: empty_fail_def ignore_failure_def)

lemma no_fail_ignore_failure[simp, intro!]:
  "no_fail \<top> (ignore_failure f)"
  by (simp add: no_fail_def ignore_failure_def)


lemma ef_machine_rest_lift[simp, intro!]:
  "empty_fail f \<Longrightarrow> empty_fail (machine_rest_lift f)"
  by (fastforce simp: empty_fail_def machine_rest_lift_def simpler_gets_def
                      select_f_def bind_def simpler_modify_def return_def)

lemma no_fail_machine_state_rest[intro!]:
  "no_fail (P \<circ> mstate) f \<Longrightarrow> no_fail (P o machine_state_rest) (machine_rest_lift f)"
  by (fastforce simp: no_fail_def machine_rest_lift_def simpler_gets_def
                      select_f_def bind_def simpler_modify_def return_def)

lemma no_fail_machine_state_rest_T[simp, intro!]:
  "no_fail \<top> f \<Longrightarrow> no_fail \<top> (machine_rest_lift f)"
  using no_fail_machine_state_rest[where P=\<top>]
  by fastforce

definition machine_op_lift :: "unit machine_rest_monad \<Rightarrow> unit machine_monad" where
  "machine_op_lift \<equiv> machine_rest_lift o ignore_failure"

end
