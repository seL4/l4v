(*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(* An example memory layout for the global variables of the C kernel to show that the
   distinctness requirement on globals is satisfiable. *)

theory Globals_Layout_C
imports
  "CSpec.Substitute"
begin

instance ptr :: (c_type) array_outer_packed ..
instance tcb_queue_C :: array_outer_packed ..
instance region_C :: array_outer_packed ..

definition global_data_name :: "'g global_data \<Rightarrow> string" where
  "global_data_name gd \<equiv>
     case gd of
       GlobalData name _ _ _ _ \<Rightarrow> name
     | ConstGlobalData name _ _ _ _ \<Rightarrow> name
     | AddressedGlobalData name _ _ \<Rightarrow> name"

(* The number of bytes a global occupies in the globals region. Addressed globals are in
   the heap instead. *)
definition global_data_size :: "'g global_data \<Rightarrow> nat" where
  "global_data_size gd \<equiv>
     case gd of
       GlobalData _ n _ _ _ \<Rightarrow> n
     | ConstGlobalData _ n _ _ _ \<Rightarrow> n
     | AddressedGlobalData _ _ _ \<Rightarrow> 0"

lemma global_data_name_simps[simp]:
  "global_data_name (global_data name getter updator) = name"
  "global_data_name (const_global_data name v) = name"
  "global_data_name (addressed_global_data name ty) = name"
  by (simp_all add: global_data_name_def global_data_def const_global_data_def
                    addressed_global_data_def)

lemma global_data_size_simps[simp]:
  "global_data_size (global_data name (getter :: 'g \<Rightarrow> 'a::packed_type) updator) = size_of TYPE('a)"
  "global_data_size (const_global_data name (v :: 'b::c_type)) = size_of TYPE('b)"
  "global_data_size (addressed_global_data name ty) = 0"
  by (simp_all add: global_data_size_def global_data_def const_global_data_def
                    addressed_global_data_def)

lemma global_data_region_name_size:
  "global_data_region symtab gd = {symtab (global_data_name gd) ..+ global_data_size gd}"
  by (simp add: global_data_region_def global_data_name_def global_data_size_def intvl_empty2
           split: global_data.split)

(* Position of the first occurrence of x in xs. *)
definition slot_index :: "'a list \<Rightarrow> 'a \<Rightarrow> nat" where
  "slot_index xs x \<equiv> length (takeWhile (\<lambda>y. y \<noteq> x) xs)"

lemma slot_index_nth:
  "\<lbrakk> distinct xs; i < length xs \<rbrakk> \<Longrightarrow> slot_index xs (xs ! i) = i"
  unfolding slot_index_def
  by (induct xs arbitrary: i) (auto simp: nth_Cons split: nat.splits)

(* The symbol table that puts the n-th global of gds into the n-th slot after base. *)
definition slot_symbol_table :: "addr \<Rightarrow> nat \<Rightarrow> 'g global_data list \<Rightarrow> string \<Rightarrow> addr" where
  "slot_symbol_table base slot gds name \<equiv>
     base + of_nat (slot_index (map global_data_name gds) name * slot)"

lemma slot_offsets_neq:
  "\<lbrakk> i \<noteq> j; k < n; k' < n \<rbrakk> \<Longrightarrow> i * n + k \<noteq> j * n + (k'::nat)"
  apply (rule notI)
  apply (drule arg_cong[where f="\<lambda>x. x div n"])
  apply simp
  done

lemma slot_offset_less:
  "\<lbrakk> i < m; k < n \<rbrakk> \<Longrightarrow> i * n + k < m * (n::nat)"
  by (metis Suc_leI add_less_cancel_left less_le_trans mult_Suc mult_le_mono1 add.commute)

lemma intvl_slots_disjoint:
  fixes base :: "'a::len word"
  assumes "i \<noteq> j"
  assumes "i < m"
  assumes "j < m"
  assumes "m * n \<le> 2 ^ LENGTH('a)"
  shows "{base + of_nat (i * n) ..+ n} \<inter> {base + of_nat (j * n) ..+ n} = {}"
  using assms
  apply (clarsimp simp: intvl_def disjoint_iff add.assoc
                  simp flip: of_nat_add simp del: of_nat_mult)
  apply (subst (asm) of_nat_inj)
    apply (erule (1) slot_offset_less[THEN less_le_trans], assumption)
   apply (erule (1) slot_offset_less[THEN less_le_trans], assumption)
  apply (simp add: slot_offsets_neq)
  done

lemma intvl_slot_subset:
  fixes base :: "'a::len word"
  assumes "i < m"
  shows "{base + of_nat (i * n) ..+ n} \<subseteq> {base ..+ m * n}"
  using assms
  apply (clarsimp simp: intvl_def add.assoc simp flip: of_nat_add simp del: of_nat_mult)
  apply (fastforce intro: slot_offset_less)
  done

lemma distinct_prop_nthI:
  "(\<And>i j. \<lbrakk> i < j; j < length xs \<rbrakk> \<Longrightarrow> P (xs ! i) (xs ! j)) \<Longrightarrow> distinct_prop P xs"
proof (induct xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have "P x (xs ! k)" if "k < length xs" for k
    using Cons.prems[of 0 "Suc k"] that by simp
  moreover
  have "P (xs ! i) (xs ! j)" if "i < j" and "j < length xs" for i j
    using Cons.prems[of "Suc i" "Suc j"] that by simp
  ultimately
  show ?case using Cons.hyps by (auto simp: in_set_conv_nth)
qed

(* Reduce globals_list_distinct to local slot assumptions. *)
lemma globals_list_distinct_slots:
  assumes names: "distinct (map global_data_name gds)"
  assumes sizes: "\<forall>gd \<in> set gds. global_data_size gd \<le> slot"
  assumes symtab:
    "\<forall>gd \<in> set gds.
       global_data_size gd \<noteq> 0 \<longrightarrow>
       symtab (global_data_name gd) = slot_symbol_table base slot gds (global_data_name gd)"
  assumes D: "D \<inter> {base ..+ length gds * slot} = {}"
  assumes len: "length gds * slot \<le> addr_card"
  shows "globals_list_distinct D symtab gds"
proof -
  have region:
    "global_data_region symtab (gds ! i) \<subseteq> {base + of_nat (i * slot) ..+ slot}"
    if "i < length gds" for i
    using that names sizes symtab slot_index_nth[of "map global_data_name gds" i]
    by (cases "global_data_size (gds ! i) = 0")
       (auto simp: global_data_region_name_size intvl_empty2 slot_symbol_table_def
             dest: intvl_start_le[THEN subsetD])
  show ?thesis
    unfolding globals_list_distinct_def
    apply (simp add: distinct_prop_map)
    apply (rule conjI)
     using D region intvl_slot_subset[where base=base and n=slot and m="length gds"]
     apply (fastforce simp: in_set_conv_nth)
    apply (rule distinct_prop_nthI)
    subgoal for i j
      using region[of i] region[of j] len
            intvl_slots_disjoint[where base=base and n=slot and m="length gds" and i=i and j=j]
      by (simp add: addr_card) blast
    done
qed

end
