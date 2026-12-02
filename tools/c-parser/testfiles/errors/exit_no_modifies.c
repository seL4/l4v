/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* DONT_RETURN without MODIFIES */

/** DONT_RETURN */
void exit_stub(void) __attribute__((__noreturn__));

void __attribute__((__noreturn__)) f(void)
{
    exit_stub();
}
