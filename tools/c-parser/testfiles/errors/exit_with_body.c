/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* DONT_RETURN on a function with a translated body */

/** MODIFIES: */
/** DONT_RETURN */
void __attribute__((__noreturn__)) f(void)
{
    for (;;) {
    }
}
