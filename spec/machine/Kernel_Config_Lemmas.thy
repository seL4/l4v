(*
 * Copyright 2021, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(* Architecture-independent lemmas constraining Kernel_Config definitions *)

theory Kernel_Config_Lemmas
  imports "$L4V_ARCH/Kernel_Config"
begin

text \<open>
  seL4's build system allows configuration of some architecture-independent constants, such as the
  number of domains.

  The long-term goal is to make the proofs resilient in the face of changes of these configuration
  options. To this end this theory contains properties of these constants, to avoid unfolding
  their values later in the proofs.\<close>

lemma numDomains_not_zero:
  "numDomains > 0"
  unfolding Kernel_Config.numDomains_def
  by simp

lemma numDomains_machine_word_safe:
  "unat (of_nat numDomains :: machine_word) = numDomains"
  unfolding Kernel_Config.numDomains_def by simp

(* C stores the domain field in the top 8 bits of domain schedule entries. *)
definition domainBits :: nat where
  "domainBits \<equiv> 8"

(* Domain values are 0..numDomains-1, so numDomains may be equal to 2^domainBits. *)
lemma numDomains_fits_domainBits:
  "numDomains \<le> 2 ^ domainBits"
  by (simp add: Kernel_Config.numDomains_def domainBits_def)

(* The domain schedule needs space for at least one active entry plus the final end marker. *)
lemma numDomainSchedules_gt_1:
  "1 < numDomainSchedules"
  by (simp add: Kernel_Config.numDomainSchedules_def)


(* Root CNode size conditions *)

(* The sys-init proofs need cptrs for the root CNode to fit into a machine word. *)
lemma CONFIG_ROOT_CNODE_SIZE_BITS_less_word_bits:
  "CONFIG_ROOT_CNODE_SIZE_BITS < word_bits"
  by (simp add: Kernel_Config.CONFIG_ROOT_CNODE_SIZE_BITS_def word_bits_def)

(* The number of slots at the start of the root CNode that are reserved for the initial caps.
   FIXME: extract from C. *)
definition seL4_NumInitialCaps :: nat where
  "seL4_NumInitialCaps \<equiv> 16"

end
