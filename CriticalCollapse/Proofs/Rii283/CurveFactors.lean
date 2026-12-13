module

public import CriticalCollapse.Proofs.Rii283.Algebra
public import CriticalCollapse.Proofs.Rii295.ScalarApprox
public import CriticalCollapse.Proofs.Rii295.BootstrapInitial

@[expose] public section

namespace CriticalCollapse.Rii283

open Set

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500): exact outgoing comparison on the matching curve, before estimating
its radius and outgoing-radius-derivative factors. All derivatives use their source domains. -/
theorem scalarApproxOnCurveC_outgoing_identity {c Λ u : ℝ}
    (D E : Set (ℝ × ℝ)) (r φ F : ℝ × ℝ → ℝ)
    (hv : partialV E F (u, vCurve c Λ u) =
      (Real.sqrt (r (u, vCurve c Λ u)) * partialV D φ (u, vCurve c Λ u) /
        partialV D r (u, vCurve c Λ u)) * dvRA c Λ (u, vCurve c Λ u) /
          Real.sqrt (-u / 2)) :
    partialV E F (u, vCurve c Λ u) = partialV D φ (u, vCurve c Λ u) *
      (Real.sqrt (r (u, vCurve c Λ u)) / Real.sqrt (-u / 2)) *
        (dvRA c Λ (u, vCurve c Λ u) / partialV D r (u, vCurve c Λ u)) := by
  rw [hv]
  ring

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500): pointwise estimate for the product of the two outgoing trace factors.
The inputs here are the separate radius and radius-derivative trace errors, not an assumed
scalar approximation conclusion. -/
theorem scalarApproxOnCurveC_factor_bound {r a d da A B k t : ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) (hk : 0 ≤ k)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hd : 1 / 4 ≤ d)
    (hrerr : |r - a| ≤ A * t * a)
    (hderr : |d - 1 / 2| ≤ B * t) (hda : da = 1 / 2 + k * t) :
    |(Real.sqrt r / Real.sqrt a) * (da / d) - 1| ≤
      (A + 4 * (B + k) + A * (4 * (B + k))) * t := by
  have hd0 : 0 < d := by linarith
  have hdiff : |da - d| ≤ (B + k) * t := by
    rw [hda]
    calc
      |1 / 2 + k * t - d| = |(1 / 2 - d) + k * t| := by congr 1; ring
      _ ≤ |1 / 2 - d| + |k * t| := abs_add_le _ _
      _ = |d - 1 / 2| + k * t := by rw [abs_sub_comm, abs_of_nonneg (mul_nonneg hk ht)]
      _ ≤ (B + k) * t := by nlinarith
  have hquot : |da / d - 1| ≤ (4 * (B + k)) * t := by
    rw [div_sub_one hd0.ne', abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    have := mul_le_mul_of_nonneg_right hd (mul_nonneg (show 0 ≤ 4 * (B + k) by positivity) ht)
    nlinarith
  exact product_relative_error hA (by positivity) ht ht1
    (sqrt_ratio_sub_one ha hr hrerr) hquot

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500): the radius error in the data on `𝒞` gives the relative error
needed by the square-root factor, with explicit parameter-only coefficients. -/
theorem scalarApproxOnCurveC_radius_factor {q β K A X r v : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (_hβ : 0 ≤ β) (hβ2 : β ≤ 2)
    (hβq : β ≤ q + 1) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hv : |v| = K * X ^ (q + 2))
    (hr : |r - (v + X) / 2| ≤ A * X ^ 3) :
    |r - X / 2| ≤ (2 * A + K) * X ^ β * (X / 2) := by
  have hp3 : X ^ (3 : ℕ) ≤ X ^ (β + 1) := by
    rw [← Real.rpow_natCast]
    norm_num only [Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge hX hX1 (by linarith)
  have hpq : X ^ (q + 2) ≤ X ^ (β + 1) :=
    Real.rpow_le_rpow_of_exponent_ge hX hX1 (by linarith)
  have he : X ^ (β + 1) = X ^ β * X := by rw [Real.rpow_add hX, Real.rpow_one]
  calc
    |r - X / 2| = |(r - (v + X) / 2) + v / 2| := by congr 1; ring
    _ ≤ |r - (v + X) / 2| + |v / 2| := abs_add_le _ _
    _ ≤ A * X ^ 3 + |v| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    _ ≤ A * X ^ (β + 1) + K * X ^ (β + 1) / 2 := by rw [hv]; gcongr
    _ = _ := by rw [he]; ring

end CriticalCollapse.Rii283
