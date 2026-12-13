module

public import CriticalCollapse.Proofs.RiiOwnerB.PowerIntegrals
public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarPowers

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2): integrating the seven source
monomials gives the precise I2 estimate, including the moving-endpoint term.
All coefficients are fixed before the integration point. -/
theorem secondScalar_integral_bound {u a Y q N K L G : ℝ} {g : ℝ → ℝ}
    (hua : u ≤ a) (ha : a < 0) (hu1 : |u| ≤ 1) (hY : 0 < Y)
    (hq : 1 / 2 ≤ q) (hK : 0 ≤ K) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hYL : Y ≤ L) (hcurve : Y ^ N * |a| ^ (-1 : ℝ) ≤ K)
    (hbound : ∀ t ∈ Icc u a, |g t| ≤ G *
      ((-t) ^ (2 * q + 3 / 2) + Y ^ (4 * N - 2) * (-t) ^ (-(5 / 2) : ℝ) +
        (Y ^ (N - 1) * |a| ^ (-(1 / 2) : ℝ)) * (-t) ^ (q + 1 / 2) +
        Y ^ (2 * N - 2) * (-t) ^ (-(3 / 2) : ℝ) + Y ^ (N - 1) * (-t) ^ q +
        Y ^ (3 * N - 2) * (-t) ^ (-2 : ℝ) + Y ^ (2 * N - 1) * (-t) ^ (q - 1 / 2))) :
    |∫ t in a..u, g t| ≤ 14 * G * (1 + K ^ 2 + K + L) *
      (|u| ^ (2 * q + 5 / 2) + Y ^ (2 * N - 2) * |a| ^ (-1 : ℝ)) := by
  let M := Y ^ (N - 1) * |a| ^ (-(1 / 2) : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hm : 0 < |a| := abs_pos.mpr ha.ne
  have hmX : |a| ≤ |u| := by rw [abs_of_neg ha, abs_of_neg (hua.trans_lt ha)]; linarith
  have hi (s : ℝ) : IntervalIntegrable (fun t : ℝ => (-t) ^ s) volume u a :=
    (continuous_neg.continuousOn.rpow_const
      (fun t (ht : t ∈ Icc u a) => Or.inl (by linarith [ht.2]))).intervalIntegrable_of_Icc hua
  have i₁ := hi (2 * q + 3 / 2)
  have i₂ := (hi (-(5 / 2) : ℝ)).const_mul (Y ^ (4 * N - 2))
  have i₃ := (hi (q + 1 / 2)).const_mul M
  have i₄ := (hi (-(3 / 2) : ℝ)).const_mul (Y ^ (2 * N - 2))
  have i₅ := (hi q).const_mul (Y ^ (N - 1))
  have i₆ := (hi (-2 : ℝ)).const_mul (Y ^ (3 * N - 2))
  have i₇ := (hi (q - 1 / 2)).const_mul (Y ^ (2 * N - 1))
  have H := intervalIntegral.norm_integral_le_of_norm_le (f := g) hua
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hbound t ⟨ht.1.le, ht.2⟩))
    (((((((i₁.add i₂).add i₃).add i₄).add i₅).add i₆).add i₇).const_mul G)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((((i₁.add i₂).add i₃).add i₄).add i₅).add i₆) i₇,
    intervalIntegral.integral_add ((((i₁.add i₂).add i₃).add i₄).add i₅) i₆,
    intervalIntegral.integral_add (((i₁.add i₂).add i₃).add i₄) i₅,
    intervalIntegral.integral_add ((i₁.add i₂).add i₃) i₄,
    intervalIntegral.integral_add (i₁.add i₂) i₃,
    intervalIntegral.integral_add i₁ i₂] at H
  simp only [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at H
  have posint (s : ℝ) (hs : 0 ≤ s) :
      (∫ t in u..a, (-t) ^ s) ≤ |u| ^ (s + 1) :=
    (power_segment_upper hua ha (by linarith)).trans
      (div_le_self (by positivity) (by linarith))
  have h₁ := posint (2 * q + 3 / 2) (by linarith)
  have h₂ := power_segment_lower (s := -(5 / 2)) hua ha (by norm_num)
  have h₃ := posint (q + 1 / 2) (by linarith)
  have h₄ := power_segment_lower (s := -(3 / 2)) hua ha (by norm_num)
  have h₅ := posint q (by linarith)
  have h₆ := power_segment_lower (s := -2) hua ha (by norm_num)
  have h₇ := posint (q - 1 / 2) (by linarith)
  norm_num only at h₂ h₄ h₆
  have h₂' : (∫ t in u..a, (-t) ^ (-(5 / 2) : ℝ)) ≤ 2 * |a| ^ (-(3 / 2) : ℝ) := by
    apply h₂.trans
    have hp : 0 ≤ |a| ^ (-(3 / 2) : ℝ) := by positivity
    nlinarith only [hp]
  have h₁' : (∫ t in u..a, (-t) ^ (2 * q + 3 / 2)) ≤ |u| ^ (2 * q + 5 / 2) := by
    simpa only [show 2 * q + 3 / 2 + 1 = 2 * q + 5 / 2 by ring] using h₁
  have h₃' : M * (∫ t in u..a, (-t) ^ (q + 1 / 2)) ≤ M * |u| ^ (q + 3 / 2) := by
    simpa only [show q + 1 / 2 + 1 = q + 3 / 2 by ring] using
      mul_le_mul_of_nonneg_left h₃ hM
  have h₇' : Y ^ (2 * N - 1) * (∫ t in u..a, (-t) ^ (q - 1 / 2)) ≤
      Y ^ (2 * N - 1) * |u| ^ (q + 1 / 2) := by
    simpa only [show q - 1 / 2 + 1 = q + 1 / 2 by ring] using
      mul_le_mul_of_nonneg_left h₇ (by positivity : 0 ≤ Y ^ (2 * N - 1))
  have Hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₁'
    (mul_le_mul_of_nonneg_left h₂' (by positivity : 0 ≤ Y ^ (4 * N - 2)))) h₃')
    (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ Y ^ (2 * N - 2))))
    (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ Y ^ (N - 1))))
    (mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ Y ^ (3 * N - 2)))) h₇'
  have Hend := secondScalar_integrated_powers hm hmX hu1 hY hq hK hL hYL hcurve
  have Hsum' : (∫ t in u..a, (-t) ^ (2 * q + 3 / 2)) +
      Y ^ (4 * N - 2) * (∫ t in u..a, (-t) ^ (-(5 / 2) : ℝ)) +
      M * (∫ t in u..a, (-t) ^ (q + 1 / 2)) +
      Y ^ (2 * N - 2) * (∫ t in u..a, (-t) ^ (-(3 / 2) : ℝ)) +
      Y ^ (N - 1) * (∫ t in u..a, (-t) ^ q) +
      Y ^ (3 * N - 2) * (∫ t in u..a, (-t) ^ (-2 : ℝ)) +
      Y ^ (2 * N - 1) * (∫ t in u..a, (-t) ^ (q - 1 / 2)) ≤
      14 * (1 + K ^ 2 + K + L) *
        (|u| ^ (2 * q + 5 / 2) + Y ^ (2 * N - 2) * |a| ^ (-1 : ℝ)) := by
    dsimp only [M] at Hsum ⊢
    nlinarith only [Hsum, Hend,
      Real.rpow_nonneg (abs_nonneg u) (2 * q + 5 / 2),
      mul_nonneg (by positivity : 0 ≤ Y ^ (N - 1) * |a| ^ (-(1 / 2) : ℝ))
        (by positivity : 0 ≤ |u| ^ (q + 3 / 2)),
      mul_nonneg (by positivity : 0 ≤ Y ^ (N - 1)) (by positivity : 0 ≤ |u| ^ (q + 1)),
      mul_nonneg (by positivity : 0 ≤ Y ^ (3 * N - 2)) (by positivity : 0 ≤ |a| ^ (-1 : ℝ)),
      mul_nonneg (by positivity : 0 ≤ Y ^ (2 * N - 1)) (by positivity : 0 ≤ |u| ^ (q + 1 / 2))]
  rw [intervalIntegral.integral_symm, abs_neg]
  exact H.trans ((mul_le_mul_of_nonneg_left Hsum' hG).trans_eq (by ring))

end CriticalCollapse.RiiOwnerB
