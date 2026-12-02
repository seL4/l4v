/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* return statement in an exiting function */

/** MODIFIES: */
/** DONT_RETURN */
void exit_stub(void) __attribute__((__noreturn__));

void __attribute__((__noreturn__)) f(int x)
{
    if (x) {
        return;
    }
    exit_stub();
}
