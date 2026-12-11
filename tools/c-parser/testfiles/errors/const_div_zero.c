/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* Division by zero in a constant expression */

int f(void)
{
  int a[1 + 1 / 0];
  return a[0];
}
