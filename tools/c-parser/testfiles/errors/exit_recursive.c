/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* Recursion through an exiting function */

/** MODIFIES: */
/** DONT_RETURN */
void exit_stub(void) __attribute__((__noreturn__));

void __attribute__((__noreturn__)) f(int x)
{
    if (x) {
        f(x - 1);
    }
    exit_stub();
}
