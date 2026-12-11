/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* Call to an exiting function inside a switch statement */

/** MODIFIES: */
/** DONT_RETURN */
void exit_stub(void) __attribute__((__noreturn__));

void __attribute__((__noreturn__)) f(int x)
{
    switch (x) {
    case 1:
        exit_stub();
        break;
    default:
        break;
    }
    exit_stub();
}
