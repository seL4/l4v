/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* DONT_RETURN functions that end the execution of the C program, and noreturn functions that call
   DONT_RETURN functions. Modelled on the fastpath exit of seL4. */

unsigned long ksState;

void handleSyscall(unsigned long syscall)
{
    ksState = ksState + syscall;
}

/* Exit stub with a body that is not translated. */
/** DONT_TRANSLATE */
/** MODIFIES: phantom_machine_state */
/** DONT_RETURN */
void __attribute__((__noreturn__)) restore_user_context(void)
{
    __asm__ volatile("eret");
    __builtin_unreachable();
}

/* Exit stub without body, may change machine state and the heap. */
/** MODIFIES: [*] t_hrs
    DONT_RETURN */
void fastpath_restore(unsigned long badge, unsigned long msgInfo) __attribute__((__noreturn__));

/* noreturn function that calls an exit stub, with noreturn declaration separate from definition */
void slowpath(unsigned long syscall) __attribute__((__noreturn__));

void slowpath(unsigned long syscall)
{
    handleSyscall(syscall);
    restore_user_context();
}

/* calls an exiting function with a body (slowpath), noreturn declaration at definition */
void __attribute__((__noreturn__)) fastpath_call(unsigned long cptr)
{
    if (cptr == 0) {
        slowpath(1);
    }
    ksState = 42;
    fastpath_restore(cptr, 0);
}

/* noreturn functions that do not reach any exit stub are translated as usual */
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
