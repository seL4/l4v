(*
 * Copyright 2014, General Dynamics C4 Systems
 *
 * SPDX-License-Identifier: GPL-2.0-only
 *)

(*
Dummy initial kernel state. Real kernel boot up is more complex.
*)

chapter "Architecture-specific Initial Kernel State"

theory ArchInit_A
imports Retype_A
begin

context Arch begin arch_global_naming (A)

text \<open>
  This is not a specification of true kernel
  initialisation. This theory describes a dummy initial state only, to
  show that the invariants and refinement relation are consistent.
\<close>

(* 8KiB *)
definition
  init_irq_node_ptr :: obj_ref where
  "init_irq_node_ptr = kernel_base + 0x2000"

(* 4KiB *)
definition
  init_global_pml4 :: obj_ref where
  "init_global_pml4 = kernel_base + 0x4000"

(* 4KiB *)
definition
  init_global_pdpt :: obj_ref where
  "init_global_pdpt = kernel_base + 0x5000"

(* 4KiB *)
definition
  init_global_pd :: obj_ref where
  "init_global_pd = kernel_base + 0x6000"

definition
  "init_arch_state \<equiv> \<lparr>
    x64_asid_table = Map.empty,
    x64_global_pml4 = init_global_pml4,
    x64_kernel_vspace =
      \<lambda>ref. if ref \<in> {pptr_base .. pptr_base + mask pml4_shift_bits}
              then X64VSpaceKernelWindow
              else X64VSpaceInvalidRegion,
    x64_global_pts = [],
    x64_global_pdpts = [init_global_pdpt],
    x64_global_pds = [init_global_pd],
    x64_current_cr3 = cr3 0 0,
    x64_allocated_io_ports = \<lambda>_. False,
    x64_num_ioapics = 1,
    x64_ioapic_nirqs = (\<lambda>ioapic. if ioapic < of_nat Kernel_Config.maxNumIOAPIC
                                 then ucast ioapicIRQLines
                                 else 0),
    x64_irq_state = K IRQFree,
    x64_current_fpu_owner = None
   \<rparr>"

definition [simp]:
  "global_pml4 \<equiv> (\<lambda>_ :: pt_index. InvalidPML4E)
    (0x1FF := PDPointerTablePML4E (addrFromPPtr init_global_pdpt) {} {})"

(* The kernel uses huge page mappings in the global PDPT to get a view of all physical memory.
   The exception is the upper-most PDPT entry, which maps to the global page directory. *)
definition [simp]:
  "global_pdpt \<equiv> (\<lambda> i :: pt_index. HugePagePDPTE (ucast i << 30) {} {})
                    (0x1FF := PageDirectoryPDPTE (addrFromPPtr init_global_pd) {} {})"

(* C kernel initialisation refines this down to small pages for devices, but we'll stop here. *)
definition [simp]:
  "global_pd \<equiv> (\<lambda> i :: pt_index. LargePagePDE (0x03FE00 + ucast i << 21) {} {})"

(* The architecture-specific objects of the initial kernel heap *)
definition init_arch_kheap :: kheap where
  "init_arch_kheap \<equiv>
     [init_global_pml4 \<mapsto> ArchObj (PageMapL4 global_pml4),
      init_global_pdpt \<mapsto> ArchObj (PDPointerTable global_pdpt),
      init_global_pd \<mapsto> ArchObj (PageDirectory global_pd)]"

end

end
