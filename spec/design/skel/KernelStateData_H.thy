(*
 * Copyright 2014, General Dynamics C4 Systems
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(*
    Kernel state and kernel monads, imports everything that SEL4.Model needs.
*)

chapter "Kernel State and Monads"

theory KernelStateData_H
imports
  PSpaceStruct_H
  Structures_H
  MachineOps
  ArchStateData_H
begin

requalify_types (in Arch)
  kernel_state

subsection "The Kernel State"

record const_state' =
  cpuIndex :: nat

type_synonym ready_queue = tcb_queue

text \<open>We pull a fast one on haskell here ... although Haskell expects
a KernelMonad which is a StateT monad in KernelData that wraps a MachineMonad,
we push the extra MachineMonad data into the KernelState. Fortunately the
update and accessor functions all still work.\<close>

record kernel_state = "const_state' monad_state_record" +
  ksPSpace             :: pspace
  gsUserPages          :: "machine_word \<Rightarrow> vmpage_size option"
  gsCNodes             :: "machine_word \<Rightarrow> nat option"
  gsUntypedZeroRanges  :: "(machine_word \<times> machine_word) set"
  gsMaxObjectSize      :: nat
  ksDomScheduleIdx     :: nat
  ksDomScheduleStart   :: nat
  ksDomSchedule        :: "domain_schedule_item list"
  ksCurDomain          :: domain
  ksDomainTime         :: ticks
  ksReadyQueues        :: "domain \<times> priority \<Rightarrow> ready_queue"
  ksReadyQueuesL1Bitmap :: "domain \<Rightarrow> machine_word"
  ksReadyQueuesL2Bitmap :: "domain \<times> nat \<Rightarrow> machine_word"
  ksCurThread          :: machine_word
  ksIdleThread         :: machine_word
  ksSchedulerAction    :: scheduler_action
  ksInterruptState     :: interrupt_state
  ksWorkUnitsCompleted :: machine_word
  ksArchState          :: Arch.kernel_state
  ksMachineState       :: machine_state

context Arch begin
context begin global_naming global
requalify_types KernelStateData_H.kernel_state
end
end

type_synonym 'a kernel = "(const_state', unit kernel_state_ext, 'a) nondet_monad"

print_translation \<open>
  let
    fun kernel_tr' [Const (@{type_syntax const_state'_ext}, _) $ Const (@{type_syntax unit}, _),
                    Const (@{type_syntax kernel_state_ext}, _) $ Const (@{type_syntax unit}, _),
                    rv] =
      Syntax.const @{type_syntax kernel} $ rv
  in [(@{type_syntax nondet_monad}, K kernel_tr')] end
\<close>

subsection "Kernel Functions"

subsubsection "Initial Kernel State"

definition
  doMachineOp :: "'a machine_monad  \<Rightarrow> 'a kernel"
where
 "doMachineOp mop \<equiv> do
    ms \<leftarrow> gets ksMachineState;
    (r, ms') \<leftarrow> select_f (mop ms);
    modify (\<lambda>ks. ks \<lparr> ksMachineState := monad_state () ms' \<rparr>);
    return r
  od"

#INCLUDE_HASKELL SEL4/Model/StateData.lhs decls_only ONLY capHasProperty ksReadyQueues_asrt ready_qs_runnable idleThreadNotQueued sch_act_sane_asrt
#INCLUDE_HASKELL SEL4/Model/StateData.lhs NOT doMachineOp KernelState ReadyQueue Kernel assert stateAssert findM funArray newKernelState capHasProperty ksReadyQueues_asrt ready_qs_runnable idleThreadNotQueued sch_act_sane_asrt

end
