/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* Call to an exiting function inside a loop */

/** MODIFIES: */
/** DONT_RETURN */
void exit_stub(void) __attribute__((__noreturn__));

void __attribute__((__noreturn__)) f(int x)
{
    while (x) {
        if (x == 5) {
            exit_stub();
        }
        x--;
    }
    exit_stub();
}
