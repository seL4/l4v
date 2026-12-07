/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* SimplExport test for exiting functions and DONT_RETURN exit stubs */

unsigned int ksState;

void handleSyscall(unsigned int syscall)
{
    ksState = ksState + syscall;
}

/** MODIFIES: phantom_machine_state */
/** DONT_RETURN */
void restore_user_context(void) __attribute__((__noreturn__));

/** MODIFIES: phantom_machine_state t_hrs */
/** DONT_RETURN */
void fastpath_restore(unsigned int badge) __attribute__((__noreturn__));

void __attribute__((__noreturn__)) slowpath(unsigned int syscall)
{
    handleSyscall(syscall);
    restore_user_context();
}

void __attribute__((__noreturn__)) fastpath_call(unsigned int cptr)
{
    if (cptr == 0) {
        slowpath(1);
    }
    while (cptr > 10) {
        if (cptr == 20) {
            break;
        }
        cptr = cptr - 1;
    }
    ksState = 42;
    fastpath_restore(cptr);
}
