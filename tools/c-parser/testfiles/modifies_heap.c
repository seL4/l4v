/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* t_hrs in MODIFIES, various combinations and transitive use */

unsigned long x;

/** MODIFIES: t_hrs */
void write_mem(unsigned long addr);

/** MODIFIES: [*] t_hrs */
void write_mem_machine(unsigned long addr);

/** MODIFIES: x */
void write_x(void);

void write_caller(void)
{
    write_mem(x);
}

void write_all(void)
{
    write_x();
    write_mem_machine(x);
}
