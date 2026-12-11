(*
 * Copyright 2023, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(* Architecture-specific lemmas constraining Kernel_Config definitions *)

theory Arch_Kernel_Config_Lemmas
  imports
    Kernel_Config_Lemmas
    Platform
begin

context Arch begin global_naming ARM_HYP

(* note: 25 = pageBitsForSize ARMSuperSection, we do not have access to ASpec at this point *)
lemma physBase_aligned:
  "is_aligned physBase 25"
  by (simp add: is_aligned_def Kernel_Config.physBase_def)

(* maxIRQ conditions *)

lemma irqVTimerEvent_le_maxIRQ[simp, intro!]:
  "irqVTimerEvent \<le> Kernel_Config.maxIRQ"
  by (simp add: irqVTimerEvent_def Kernel_Config.maxIRQ_def)

lemma maxIRQ_less_2p_irqBits:
  "(Kernel_Config.maxIRQ::nat) < 2^irqBits"
  by (simp add: Kernel_Config.maxIRQ_def Kernel_Config.irqBits_def)

(* follows from value_type definition of irq_len *)
lemma LENGTH_irq_len_irqBits[simp]: (* [simp] will fire only for simp del: len_of_numeral_defs *)
  "LENGTH(irq_len) = irqBits"
  using irq_len_def irq_len_val
  by simp

lemma maxIRQ_less_2p_irq_len:
  "(Kernel_Config.maxIRQ::nat) < 2^LENGTH(irq_len)"
  using maxIRQ_less_2p_irqBits
  by (simp del: len_of_numeral_defs)

lemma unat_2p_irqBits_machine[simp]:
  "unat (2 ^ irqBits :: machine_word) = 2 ^ irqBits"
  by (simp add: Kernel_Config.irqBits_def)

(* maxIRQ as a generic numeral allows us to write rules about casts/unat/uint etc without
   mentioning numbers: *)

lemma of_nat_maxIRQ[simp]:
  "of_nat Kernel_Config.maxIRQ = (Kernel_Config.maxIRQ::'a::len word)"
  by (simp add: Kernel_Config.maxIRQ_def)

lemma of_int_maxIRQ[simp]:
  "of_int Kernel_Config.maxIRQ = (Kernel_Config.maxIRQ::'a::len word)"
  by (simp add: Kernel_Config.maxIRQ_def)

(* Safe for [simp] because we don't use maxIRQ at lower than irq_len *)
lemma unat_maxIRQ[simp]:
  "LENGTH(irq_len) \<le> LENGTH('a::len) \<Longrightarrow> unat (Kernel_Config.maxIRQ::'a word) = Kernel_Config.maxIRQ"
  by (metis maxIRQ_less_2p_irq_len Word.of_nat_unat of_nat_inverse of_nat_maxIRQ unat_ucast_up_simp)

(* Safe for [simp] because we don't use maxIRQ at lower than irq_len *)
lemma uint_maxIRQ[simp]:
  "LENGTH(irq_len) \<le> LENGTH('a::len) \<Longrightarrow> uint (Kernel_Config.maxIRQ::'a word) = Kernel_Config.maxIRQ"
  by (metis Kernel_Config.maxIRQ_def of_nat_numeral uint_nat unat_maxIRQ)

(* Safe for [simp] because we don't use maxIRQ at lower than irq_len *)
lemma ucast_maxIRQ[simp]:
  "\<lbrakk> LENGTH(irq_len) \<le> LENGTH('a::len); LENGTH(irq_len) \<le> LENGTH('b::len) \<rbrakk> \<Longrightarrow>
   UCAST ('a \<rightarrow> 'b) Kernel_Config.maxIRQ = Kernel_Config.maxIRQ"
  by (metis of_nat_maxIRQ ucast_nat_def unat_maxIRQ)

(* Safe for [simp] because we don't cast down from irq type *)
lemma maxIRQ_less_upcast[simp]:
  "LENGTH(irq_len) \<le> LENGTH('a::len) \<Longrightarrow>
   (Kernel_Config.maxIRQ < (ucast irq :: 'a word)) = (Kernel_Config.maxIRQ < irq)" for irq::irq
  by (simp add: word_less_nat_alt unat_ucast_up_simp)

(* Safe for [simp] because we don't cast down from irq type *)
lemma maxIRQ_le_upcast[simp]:
  "LENGTH(irq_len) \<le> LENGTH('a::len) \<Longrightarrow>
   ((ucast irq :: 'a word) \<le> Kernel_Config.maxIRQ) = (irq \<le> Kernel_Config.maxIRQ)" for irq::irq
  by (simp add: word_le_nat_alt unat_ucast_up_simp)

(* The following are instances -- for some we could derive general rules, but the number of
   instances is limited and the concrete proofs are much simpler: *)

lemma le_maxIRQ_machine_less_irqBits_val[simplified]:
  "w \<le> Kernel_Config.maxIRQ \<Longrightarrow> unat w < 2^LENGTH(irq_len)" for w::machine_word
  using maxIRQ_less_2p_irq_len
  by (simp add: word_le_nat_alt)

lemma irq_machine_le_maxIRQ_irq:
  "irq \<le> Kernel_Config.maxIRQ \<Longrightarrow> (ucast irq::irq) \<le> Kernel_Config.maxIRQ" for irq::machine_word
  by (simp add: Kernel_Config.maxIRQ_def word_le_nat_alt unat_ucast)

lemma maxIRQ_eq_ucast_irq_32_signed_uint:
  "(Kernel_Config.maxIRQ = (ucast b :: 32 signed word)) = (uint b = Kernel_Config.maxIRQ)"
  for b::irq
  unfolding Kernel_Config.maxIRQ_def
  apply uint_arith
  apply (simp add: uint_up_ucast is_up)
  done

lemma sint_maxIRQ_32[simp]:
  "sint (Kernel_Config.maxIRQ :: 32 signed word) = Kernel_Config.maxIRQ"
  by (simp add: Kernel_Config.maxIRQ_def)

lemma scast_maxIRQ_32_machine[simp]:
  "scast (Kernel_Config.maxIRQ::32 signed word) = (Kernel_Config.maxIRQ::machine_word)"
  by (simp add: Kernel_Config.maxIRQ_def)

lemma scast_maxIRQ_32_irq[simp]:
  "scast (Kernel_Config.maxIRQ :: 32 signed word) = (Kernel_Config.maxIRQ::irq)"
  by (simp add: Kernel_Config.maxIRQ_def)

lemma maxIRQ_ucast_toEnum_eq_machine:
  "x \<le> Kernel_Config.maxIRQ \<Longrightarrow> toEnum (unat x) = x" for x::machine_word
  by (simp add: word_le_nat_alt Kernel_Config.maxIRQ_def)

lemma maxIRQ_ucast_toEnum_eq_irq:
  "x \<le> Kernel_Config.maxIRQ \<Longrightarrow> toEnum (unat x) = (ucast x :: irq)" for x::machine_word
  by (simp add: word_le_nat_alt Kernel_Config.maxIRQ_def)

lemma maxIRQ_1_plus_eq_Suc_machine[simp]:
  "unat (1 + Kernel_Config.maxIRQ :: machine_word) = Suc Kernel_Config.maxIRQ"
  by (simp add: Kernel_Config.maxIRQ_def)

lemma maxIRQ_le_mask_irq_len:
  "x \<le> Kernel_Config.maxIRQ \<longrightarrow> x \<le> mask irq_len" for x :: machine_word
  using le_maxIRQ_machine_less_irqBits_val
  by (fastforce simp add: word_le_nat_alt word_less_nat_alt irq_len_val mask_def)


(* cacheLineBits conditions *)

(* Folding cacheLineBits_val in C functions only works reliably if cacheLineBits is not 1 and
   not too large to conflict with other values used inside cache ops.
   12 is ptBits, which is only available after ExecSpec. Anything > 1 and smaller than ptBits
   works. *)
lemma cacheLineBits_sanity:
  "cacheLineBits \<in> {2..12}"
  by (simp add: cacheLineBits_def Kernel_Config.CONFIG_L1_CACHE_LINE_SIZE_BITS_def)


(* Root CNode size conditions *)

(* 8 = seL4_PageBits - seL4_SlotBits, but these names are not defined yet. The C code requires
   the root CNode to take up at least one page. *)
definition min_root_cnode_size :: nat where
  "min_root_cnode_size \<equiv> 8"

(* compile_assert root_cnode_size_valid in C *)
lemma CONFIG_ROOT_CNODE_SIZE_BITS_ge_page:
  "min_root_cnode_size \<le> CONFIG_ROOT_CNODE_SIZE_BITS"
  by (simp add: min_root_cnode_size_def Kernel_Config.CONFIG_ROOT_CNODE_SIZE_BITS_def)

(* The initial caps fit into the minimum initial CNode size *)
lemma seL4_NumInitialCaps_le_page:
  "seL4_NumInitialCaps \<le> 2 ^ min_root_cnode_size"
  by (simp add: seL4_NumInitialCaps_def min_root_cnode_size_def)

lemma seL4_NumInitialCaps_le_root_cnode_size:
  "seL4_NumInitialCaps \<le> 2 ^ CONFIG_ROOT_CNODE_SIZE_BITS"
  by (rule order_trans, rule seL4_NumInitialCaps_le_page)
     (simp add: CONFIG_ROOT_CNODE_SIZE_BITS_ge_page)

end

end
