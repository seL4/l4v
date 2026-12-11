/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* LLONG_MIN % -1 is undefined, because LLONG_MIN / -1 is not representable */

/* long long is 64 bits on all supported architectures */
enum e { bad = (-9223372036854775807LL - 1) % -1 };

int f(void)
{
  return bad;
}
