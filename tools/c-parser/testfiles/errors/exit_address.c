/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* Address of an exiting function */

/** MODIFIES: */
/** DONT_RETURN */
void exit_stub(void) __attribute__((__noreturn__));

void *p;

void f(void)
{
    p = (void *)exit_stub;
}
