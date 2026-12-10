/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* INT_MIN % -1 is undefined, because INT_MIN / -1 is not representable */

/* int is 32 bits on all supported architectures */
enum e { bad = (-2147483647 - 1) % -1 };

int f(void)
{
  return bad;
}
