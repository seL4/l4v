/*
 * Copyright 2026, Proofcraft Pty Ltd
 *
 * SPDX-License-Identifier: BSD-2-Clause
 */

/* Check that division and modulus in constant expressions truncate towards zero. */

enum signed_div {
  div_pos_pos = 7 / 2,
  div_neg_pos = -7 / 2,
  div_pos_neg = 7 / -2,
  div_neg_neg = -7 / -2,
  mod_pos_pos = 7 % 2,
  mod_neg_pos = -7 % 2,
  mod_pos_neg = 7 % -2,
  mod_neg_neg = -7 % -2,
  /* largest quotient that is still representable */
  div_min = (-2147483647 - 1) / 1,
  mod_min = (-2147483647 - 1) % 2,
  mod_max_neg = -2147483647 % -1
};

int f(void)
{
  int a[-7 % 2 + 3];
  return sizeof(a) / sizeof(a[0]);
}
