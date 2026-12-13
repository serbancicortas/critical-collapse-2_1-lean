module

public import CriticalCollapse.Proofs.RiiOwnerB.ScalarPointwise
public import CriticalCollapse.Proofs.RiiOwnerB.WaveTransport

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#dV-phi-first-derivatives
(arXiv v1 L.1757–1759): the wave equation and matching-curve power control give
the second displayed pointwise estimate. This algebraic helper keeps the
curve comparison explicit, to be instantiated on the actual source region. -/
theorem mixedScalar_pointwise_bound {X Y q N r ru rv pu pv puv C P B L : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hL : 0 ≤ L) (hr : X / 4 ≤ r)
    (hru : |ru| ≤ C) (hrv : |rv| ≤ C * (X ^ (q + 2) + Y ^ (2 * N - 1)))
    (hpu : |pu| ≤ P * X ^ (-1 : ℝ))
    (hpv : |pv| ≤ B * (Y ^ (N - 1) * X ^ (-(1 / 2) : ℝ) + X ^ (q + 1)))
    (hcurve : Y ^ N * X ^ (-(1 / 2) : ℝ) ≤ L)
    (hwave : 2 * r * puv = -ru * pv - rv * pu) :
    |puv| ≤ 2 * C * (B + P * (1 + L)) *
      (Y ^ (N - 1) * X ^ (-(3 / 2) : ℝ) + X ^ q) := by
  have hr0 : 0 < r := (by positivity : 0 < X / 4).trans_le hr
  have he₁ : X ^ (q + 2) * X ^ (-1 : ℝ) = X ^ (q + 1) := by
    rw [← Real.rpow_add hX]
    congr 1
    ring
  have he₂ : Y ^ (2 * N - 1) * X ^ (-1 : ℝ) =
      (Y ^ N * X ^ (-(1 / 2) : ℝ)) *
        (Y ^ (N - 1) * X ^ (-(1 / 2) : ℝ)) := by
    rw [mul_mul_mul_comm, ← Real.rpow_add hY, ← Real.rpow_add hX]
    rw [show N + (N - 1) = 2 * N - 1 by ring]
    norm_num
  let S := Y ^ (N - 1) * X ^ (-(1 / 2) : ℝ) + X ^ (q + 1)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hrvpu : |rv * pu| ≤ C * P * (1 + L) * S := by
    rw [abs_mul]
    apply (mul_le_mul hrv hpu (abs_nonneg _) (by positivity)).trans
    calc
      _ = C * P * (X ^ (q + 1) +
          (Y ^ N * X ^ (-(1 / 2) : ℝ)) *
            (Y ^ (N - 1) * X ^ (-(1 / 2) : ℝ))) := by
        calc
          _ = C * P * (X ^ (q + 2) * X ^ (-1 : ℝ) +
              Y ^ (2 * N - 1) * X ^ (-1 : ℝ)) := by ring
          _ = _ := by rw [he₁, he₂]
      _ ≤ C * P * (X ^ (q + 1) + L *
          (Y ^ (N - 1) * X ^ (-(1 / 2) : ℝ))) := by
        gcongr
      _ ≤ _ := by
        dsimp [S]
        nlinarith [mul_nonneg hL (Real.rpow_nonneg hX.le (q + 1)),
          mul_nonneg (show 0 ≤ C * P by positivity)
            (show 0 ≤ Y ^ (N - 1) * X ^ (-(1 / 2) : ℝ) + L * X ^ (q + 1) by positivity)]
  have hruPV : |ru * pv| ≤ C * B * S := by
    rw [abs_mul]
    calc
      _ ≤ C * (B * S) := mul_le_mul hru hpv (abs_nonneg _) hC
      _ = _ := by ring
  have habs : 2 * r * |puv| ≤ C * (B + P * (1 + L)) * S := by
    have HH := abs_sub (-ru * pv) (rv * pu)
    rw [← hwave, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)] at HH
    simp only [neg_mul, abs_neg] at HH
    nlinarith only [HH, hrvpu, hruPV]
  have hhalf : X / 2 * |puv| ≤ C * (B + P * (1 + L)) * S := by
    nlinarith [mul_le_mul_of_nonneg_right hr (abs_nonneg puv)]
  have hdiv : |puv| ≤ (C * (B + P * (1 + L)) * S) / (X / 2) :=
    (le_div_iff₀ (by positivity : 0 < X / 2)).2 (by linarith only [hhalf])
  apply hdiv.trans_eq
  have he₃ : X⁻¹ * X ^ (-(1 / 2) : ℝ) = X ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hX]
    norm_num
  have he₄ : X⁻¹ * X ^ (q + 1) = X ^ q := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hX]
    congr 1
    ring
  dsimp only [S]
  calc
    _ = 2 * C * (B + P * (1 + L)) *
        (Y ^ (N - 1) * (X⁻¹ * X ^ (-(1 / 2) : ℝ)) + X⁻¹ * X ^ (q + 1)) := by
      field_simp
    _ = _ := by rw [he₃, he₄]

/-- Graph node P:main-proposition-region-ii#dV-phi-first-derivatives
(arXiv v1 L.1756): continuous extensions of the four coefficients in the wave
equation give the mixed scalar derivative extension, with within-domain
derivatives on the original region. -/
theorem mixedScalar_continuous_extension {Λ : ℝ} {D Q : Set (ℝ × ℝ)}
    {O R Φ R₀ U₀ V₀ A₀ B₀ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D O R Φ) (hDQ : D ⊆ Q)
    (hR : ContinuousOn R₀ Q) (hU : ContinuousOn U₀ Q)
    (hV : ContinuousOn V₀ Q) (hA : ContinuousOn A₀ Q) (hB : ContinuousOn B₀ Q)
    (hpos : ∀ p ∈ Q, 0 < R₀ p)
    (eR : EqOn R₀ R D) (eU : EqOn U₀ (partialU D R) D)
    (eV : EqOn V₀ (partialV D R) D) (eA : EqOn A₀ (partialU D Φ) D)
    (eB : EqOn B₀ (partialV D Φ) D) :
    ∃ H : ℝ × ℝ → ℝ, ContinuousOn H Q ∧ EqOn H (partialU D (partialV D Φ)) D := by
  refine ⟨fun p => (-U₀ p * B₀ p - V₀ p * A₀ p) / (2 * R₀ p),
    ((hU.neg.mul hB).sub (hV.mul hA)).div (hR.const_mul 2)
      (fun p hp => by exact mul_ne_zero (by norm_num) (hpos p hp).ne'), ?_⟩
  intro p hp
  dsimp only
  rw [eR hp, eU hp, eV hp, eA hp, eB hp]
  have hw := (hsol.2.2.2.2.2.2 p hp).1
  have hr : R p ≠ 0 := (eR hp ▸ hpos p (hDQ hp)).ne'
  exact (div_eq_iff (mul_ne_zero (by norm_num) hr)).2 (by linarith only [hw])

end CriticalCollapse.RiiOwnerB
