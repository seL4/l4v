/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* DONT_RETURN with FNSPEC */

/** MODIFIES:
    FNSPEC exit_stub_spec: "\<forall>s. \<Gamma> \<turnstile> {s} Call exit_stub_'proc {}"
    DONT_RETURN */
void exit_stub(void) __attribute__((__noreturn__));
