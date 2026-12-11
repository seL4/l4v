/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* Parser + translation test for DONT_RETURN functions and functions that
   transitively call DONT_RETURN functions. AutoCorres treats DONT_RETURN
   functions like other functions without body and should succeed translating
   the terms the C parser produces for them into the `fail` statement. */

unsigned long ksState;

void handleSyscall(unsigned long syscall)
{
    ksState = ksState + syscall;
}

/* Exit stub with a body that is not translated. */
/** DONT_TRANSLATE */
/** MODIFIES: [*] */
/** DONT_RETURN */
void __attribute__((__noreturn__)) restore_user_context(void)
{
    __asm__ volatile("eret");
    __builtin_unreachable();
}

/* Exit stub without body. */
/** MODIFIES: [*]
    DONT_RETURN */
void fastpath_restore(unsigned long badge, unsigned long msgInfo) __attribute__((__noreturn__));

/* noreturn functions that call exit stubs (no TRY/CATCH) */
void __attribute__((__noreturn__)) slowpath(unsigned long syscall)
{
    handleSyscall(syscall);
    restore_user_context();
}

/* noreturn function that calls a noreturn function */
void __attribute__((__noreturn__)) fastpath_call(unsigned long cptr)
{
    if (cptr == 0) {
        slowpath(1);
    }
    ksState = 42;
    fastpath_restore(cptr, 0);
}

/* noreturn functions that do not call an exit stub */
/** MODIFIES: */
void halt(void) __attribute__((__noreturn__));

void __attribute__((__noreturn__)) panic(unsigned long code)
{
    ksState = code;
    halt();
}

unsigned long checked(unsigned long x)
{
    while (x > 10) {
        if (x == 13) {
            halt();
        }
        x--;
    }
    return x;
}
