/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* A function that calls an exiting function, but is not declared noreturn */

/** MODIFIES: */
/** DONT_RETURN */
void exit_stub(void) __attribute__((__noreturn__));

void f(int x)
{
    if (x) {
        exit_stub();
    }
}
