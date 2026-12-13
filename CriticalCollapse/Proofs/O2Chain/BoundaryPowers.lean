module

public import CriticalCollapse.Proofs.O2Chain.Algebra
public import CriticalCollapse.Proofs.O2Chain.StripGeometry

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-RI-L1 (RR-O2 §3.4): a monomial evaluated on a
curve comparable to v=|u|^(c²+2), with both coefficient endpoints retained.
This analytic helper does not replace a complete predecessor conclusion. -/
theorem o2RiL1_curveMonomial {x y lo hi p a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hlo : 0 < lo)
    (hyl : lo * x ^ p ≤ y) (hyh : y ≤ hi * x ^ p) :
    x ^ a * y ^ b ≤ max (lo ^ b) (hi ^ b) * x ^ (a + p * b) := by
  have hhi : 0 < hi := by
    have : 0 < hi * x ^ p := hy.trans_le hyh
    exact pos_of_mul_pos_left this (Real.rpow_nonneg hx.le _)
  have hbound : y ^ b ≤ max (lo ^ b) (hi ^ b) * x ^ (p * b) := by
    by_cases hb : 0 ≤ b
    · calc
        _ ≤ (hi * x ^ p) ^ b := Real.rpow_le_rpow hy.le hyh hb
        _ = hi ^ b * x ^ (p * b) := by
          rw [Real.mul_rpow hhi.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le _)
    · have hb' : b ≤ 0 := le_of_not_ge hb
      calc
        _ ≤ (lo * x ^ p) ^ b :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hlo (Real.rpow_pos_of_pos hx _)) hyl hb'
        _ = lo ^ b * x ^ (p * b) := by
          rw [Real.mul_rpow hlo.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.le _)
  calc
    _ ≤ x ^ a * (max (lo ^ b) (hi ^ b) * x ^ (p * b)) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [mul_left_comm, ← Real.rpow_add hx]

/-- Graph node O2-RI-L1 (RR-O2 §3.4, first quotient term): after
multiplication by |v| the outgoing-radius derivative error has the exact
power 2-alpha-4(c²+1)theta. -/
theorem o2RiL1_radiusPower {x y lo hi q θ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hlo : 0 < lo)
    (hyl : lo * x ^ (q + 2) ≤ y) (hyh : y ≤ hi * x ^ (q + 2)) :
    x ^ (2 : ℕ) * (x / y) ^ (q + 4 * θ) ≤
      max (lo ^ (-(q + 4 * θ))) (hi ^ (-(q + 4 * θ))) *
        x ^ (2 - q * (q + 1) - 4 * (q + 1) * θ) := by
  have hid : x ^ (2 : ℕ) * (x / y) ^ (q + 4 * θ) =
      x ^ (2 + q + 4 * θ) * y ^ (-(q + 4 * θ)) := by
    rw [Real.div_rpow hx.le hy.le, Real.rpow_neg hy.le, ← Real.rpow_natCast,
      div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hx]
    congr 2
    ring
  rw [hid]
  have he : (2 + q + 4 * θ) + (q + 2) * (-(q + 4 * θ)) =
      2 - q * (q + 1) - 4 * (q + 1) * θ := by ring
  simpa only [he] using o2RiL1_curveMonomial (a := 2 + q + 4 * θ)
    (b := -(q + 4 * θ)) hx hy hlo hyl hyh

/-- Graph node O2-RI-L1 (RR-O2 §3.4, second quotient term): both
RR-63-D scalar summands, with the full four-theta loss, gain at least
2-alpha after the matching-curve substitution. Coefficients are uniform
in x and y; they depend only on the fixed comparison endpoints, q, theta. -/
theorem o2RiL1_scalarPower {x y lo hi q θ : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hlo : 0 < lo)
    (hq0 : 0 < q)
    (hyl : lo * x ^ (q + 2) ≤ y) (hyh : y ≤ hi * x ^ (q + 2)) :
    x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) *
        (x ^ (q + 1) * y ^ (-q) + x ^ (1 + (q + 1) / 2 - q * (q + 1))) *
        (x / y) ^ (4 * θ) ≤
      (max (lo ^ (1 / 2 - q - 4 * θ)) (hi ^ (1 / 2 - q - 4 * θ)) +
        max (lo ^ (1 / 2 - 4 * θ)) (hi ^ (1 / 2 - 4 * θ))) *
        x ^ (2 - q * (q + 1) - 4 * (q + 1) * θ) := by
  let β := 2 - q * (q + 1) - 4 * (q + 1) * θ
  let A := max (lo ^ (1 / 2 - q - 4 * θ)) (hi ^ (1 / 2 - q - 4 * θ))
  let B := max (lo ^ (1 / 2 - 4 * θ)) (hi ^ (1 / 2 - 4 * θ))
  have hA : 0 ≤ A := le_trans (Real.rpow_nonneg hlo.le _) (le_max_left _ _)
  have hB : 0 ≤ B := le_trans (Real.rpow_nonneg hlo.le _) (le_max_left _ _)
  have hid : x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) *
      (x ^ (q + 1) * y ^ (-q) + x ^ (1 + (q + 1) / 2 - q * (q + 1))) *
      (x / y) ^ (4 * θ) =
      x ^ (1 / 2 + (q + 1) + 4 * θ) * y ^ (1 / 2 - q - 4 * θ) +
      x ^ (1 / 2 + (1 + (q + 1) / 2 - q * (q + 1)) + 4 * θ) *
        y ^ (1 / 2 - 4 * θ) := by
    rw [Real.div_rpow hx.le hy.le]
    simp only [div_eq_mul_inv, ← Real.rpow_neg hy.le]
    simp only [sub_eq_add_neg]
    simp only [Real.rpow_add hx, Real.rpow_add hy]
    ring
  rw [hid]
  have h1 := o2RiL1_curveMonomial (a := 1 / 2 + (q + 1) + 4 * θ)
    (b := 1 / 2 - q - 4 * θ) hx hy hlo hyl hyh
  have h2 := o2RiL1_curveMonomial
    (a := 1 / 2 + (1 + (q + 1) / 2 - q * (q + 1)) + 4 * θ)
    (b := 1 / 2 - 4 * θ) hx hy hlo hyl hyh
  have he1 : β ≤ (1 / 2 + (q + 1) + 4 * θ) + (q + 2) * (1 / 2 - q - 4 * θ) := by
    dsimp [β]
    nlinarith [sq_nonneg q]
  have he2 : β ≤ (1 / 2 + (1 + (q + 1) / 2 - q * (q + 1)) + 4 * θ) +
      (q + 2) * (1 / 2 - 4 * θ) := by
    dsimp [β]
    nlinarith
  calc
    _ ≤ A * x ^ ((1 / 2 + (q + 1) + 4 * θ) + (q + 2) * (1 / 2 - q - 4 * θ)) +
        B * x ^ ((1 / 2 + (1 + (q + 1) / 2 - q * (q + 1)) + 4 * θ) +
          (q + 2) * (1 / 2 - 4 * θ)) := add_le_add h1 h2
    _ ≤ A * x ^ β + B * x ^ β := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 he1) hA)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 he2) hB)
    _ = _ := by dsimp [A, B, β]; ring

end CriticalCollapse.O2Chain
