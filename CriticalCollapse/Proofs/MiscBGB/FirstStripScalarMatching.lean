module

public import CriticalCollapse.Proofs.MiscBGB.MonomialBounds

@[expose] public section
namespace CriticalCollapse.MiscBGB

/-- First-strip scalar transport (II-F-CLOSE §4.5, equations
(4.5.1)–(4.5.2)). On the matching curve, the raw scalar difference
and the chart multiplier error contribute the two distinct profiles.
Here J is the background raw-to-outgoing derivative multiplier. -/
theorem iifPhi_P_curve_datum
    {a s theta eps J mu X Y W ell A B M N Kx Ky δv φv P : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (ha : a ≤ 1)
    (ht : 0 ≤ theta) (hMargin : 2 * theta ≤ (a + 1) / 2)
    (he : 0 ≤ eps) (he1 : eps ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hKx : 0 ≤ Kx) (hKy : 0 ≤ Ky) (hW : 0 ≤ W) (hEll : 0 ≤ ell)
    (hX : |X| ≤ Kx * s ^ (-(a + 1))) (hY : Y ≤ Ky * s ^ (a * (a + 2)))
    (hMu : |mu| ≤ M) (hMuDiff : |mu - 1| ≤ N * eps * ell)
    (hδ : |J * δv| ≤ A * eps *
      (s ^ (a + 1) * |X| ^ theta +
        Y * s ^ (1 - a * (a + 1) + (a + 1) / 2 - 4 * theta)))
    (hφ : |J * φv| ≤ B * W * s ^ (-1 / 2 : ℝ))
    (hP : P = J * (mu * δv + (1 - eps) * (mu - 1) * φv)) :
    |P| ≤ (M * A * (Kx ^ theta + Ky) + N * B) * eps *
      (s ^ (a + 1 - 2 * theta) + ell * W * s ^ (-1 / 2 : ℝ)) := by
  let k := a + 1 - 2 * theta
  let d := 1 - a * (a + 1) + (a + 1) / 2 - 4 * theta
  have hx : s ^ (a + 1) * |X| ^ theta ≤ Kx ^ theta * s ^ k :=
    strip_monomial_bound hs hs1 hKx hX ht (by
      dsimp [k]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) ht])
  have hy : Y * s ^ d ≤ Ky * s ^ k := by
    calc
      _ ≤ (Ky * s ^ (a * (a + 2))) * s ^ d :=
        mul_le_mul_of_nonneg_right hY (by positivity)
      _ = Ky * s ^ (a * (a + 2) + d) := by
        rw [mul_assoc, ← Real.rpow_add hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by dsimp [d, k]; nlinarith only [hMargin])) hKy
  have hδ' : |J * δv| ≤ A * (Kx ^ theta + Ky) * eps * s ^ k := by
    apply hδ.trans
    calc
      _ ≤ A * eps * (Kx ^ theta * s ^ k + Ky * s ^ k) :=
        mul_le_mul_of_nonneg_left (add_le_add hx hy) (mul_nonneg hA he)
      _ = _ := by ring
  have hScale : |1 - eps| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr he1)]; linarith only [he]
  rw [hP, show J * (mu * δv + (1 - eps) * (mu - 1) * φv) =
    mu * (J * δv) + ((1 - eps) * (mu - 1)) * (J * φv) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul mu, abs_mul ((1 - eps) * (mu - 1)), abs_mul (1 - eps)]
  calc
    _ ≤ M * (A * (Kx ^ theta + Ky) * eps * s ^ k) +
        (1 * (N * eps * ell)) * (B * W * s ^ (-1 / 2 : ℝ)) := by
      exact add_le_add (mul_le_mul hMu hδ' (abs_nonneg _) hM)
        (mul_le_mul (mul_le_mul hScale hMuDiff (abs_nonneg _) zero_le_one)
          hφ (abs_nonneg _) (by positivity))
    _ ≤ _ := by
      dsimp [k]
      have h₁ : 0 ≤ M * A * (Kx ^ theta + Ky) * eps *
          (ell * W * s ^ (-1 / 2 : ℝ)) := by positivity
      have h₂ : 0 ≤ N * B * eps * s ^ (a + 1 - 2 * theta) := by positivity
      nlinarith only [h₁, h₂]

end CriticalCollapse.MiscBGB
