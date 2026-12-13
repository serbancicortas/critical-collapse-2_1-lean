module

public import CriticalCollapse.Proofs.RiiOwnerB.DvPhiEstimate

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node RII-DVPHI-B (RII-MAIN-GAPS §5.4): the radius comparison gives
the exact inverse-square-root factor in the scalar transport integrand. -/
theorem inverse_sqrt_radius_le {X r : ℝ} (hX : 0 < X) (hr : X / 4 ≤ r) :
    1 / (2 * Real.sqrt r) ≤ X ^ (-(1 / 2) : ℝ) := by
  have hs : Real.sqrt X / 2 ≤ Real.sqrt r := by
    have H := Real.sqrt_le_sqrt hr
    rw [Real.sqrt_div hX.le, show Real.sqrt (4 : ℝ) = 2 by norm_num] at H
    exact H
  have hx := Real.sqrt_pos.mpr hX
  have hrp : 0 < Real.sqrt r := (div_pos hx (by norm_num : (0 : ℝ) < 2)).trans_le hs
  rw [Real.rpow_neg hX.le, ← Real.sqrt_eq_rpow]
  rw [one_div, inv_le_inv₀ (by positivity : 0 < 2 * Real.sqrt r) hx]
  linarith

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3): the full scalar asymptotic
implies the incoming inverse-radius bound, uniformly for either sign of c. -/
theorem duPhi_bound_of_asymptotic {X c α P p : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hc : |c| ≤ 1) (hα : α ≤ 2)
    (hP : 0 ≤ P) (hp : |p - c / X| ≤ P * X ^ (1 - α)) :
    |p| ≤ (1 + P) * X ^ (-1 : ℝ) := by
  have hpow : X ^ (1 - α) ≤ X ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hX hX1 (by linarith)
  have hcX : |c / X| ≤ X ^ (-1 : ℝ) := by
    rw [abs_div, abs_of_pos hX, Real.rpow_neg_one]
    exact (div_le_div_of_nonneg_right hc hX.le).trans_eq (one_div X)
  calc
    |p| ≤ |p - c / X| + |c / X| := by
      simpa only [sub_add_cancel] using abs_add_le (p - c / X) (c / X)
    _ ≤ P * X ^ (-1 : ℝ) + X ^ (-1 : ℝ) :=
      add_le_add (hp.trans (mul_le_mul_of_nonneg_left hpow hP)) hcX
    _ = _ := by ring

/-- Graph node RII-DVPHI-B (RII-MAIN-GAPS §5.4): all actual integrand
factors reduce to precisely the two integrable source monomials. -/
theorem dvPhi_integrand_bound {X Y q N r rv pu C P : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hr : X / 4 ≤ r)
    (hC : 0 ≤ C)
    (hrv : |rv| ≤ C * (X ^ (q + 2) + Y ^ (2 * N - 1)))
    (hpu : |pu| ≤ P * X ^ (-1 : ℝ)) :
    |(1 / (2 * Real.sqrt r)) * rv * pu| ≤
      C * P * (X ^ (q + 1 / 2) + Y ^ (2 * N - 1) * X ^ (-(3 / 2) : ℝ)) := by
  have hrp : 0 < r := (by positivity : 0 < X / 4).trans_le hr
  have hroot : 0 ≤ 1 / (2 * Real.sqrt r) := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hroot]
  have H := mul_le_mul
    (mul_le_mul (inverse_sqrt_radius_le hX hr) hrv (abs_nonneg _) (by positivity : 0 ≤ X ^ (-(1 / 2) : ℝ)))
    hpu (abs_nonneg _) (by positivity : 0 ≤ X ^ (-(1 / 2) : ℝ) * (C * (X ^ (q + 2) + Y ^ (2 * N - 1))))
  apply H.trans_eq
  have h₁ : X ^ (-(1 / 2) : ℝ) * X ^ (q + 2) * X ^ (-1 : ℝ) = X ^ (q + 1 / 2) := by
    rw [← Real.rpow_add hX, ← Real.rpow_add hX]
    congr 1
    ring
  have h₂ : X ^ (-(1 / 2) : ℝ) * X ^ (-1 : ℝ) = X ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add hX]
    norm_num
  calc
    _ = C * P * ((X ^ (-(1 / 2) : ℝ) * X ^ (q + 2) * X ^ (-1 : ℝ)) +
      Y ^ (2 * N - 1) * (X ^ (-(1 / 2) : ℝ) * X ^ (-1 : ℝ))) := by ring
    _ = _ := by rw [h₁, h₂]

/-- Graph node RII-DVPHI-B (RII-MAIN-GAPS §5.4): division of the weighted
transport estimate by the source radius lower bound gives the literal two-term
pointwise estimate with a coefficient independent of the point. -/
theorem dvPhi_unweight {X Y q N r pv C : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hr : X / 4 ≤ r) (hC : 0 ≤ C)
    (hB : |Real.sqrt r * pv| ≤ C * (Y ^ (N - 1) + X ^ (q + 3 / 2))) :
    |pv| ≤ 2 * C * (Y ^ (N - 1) * X ^ (-(1 / 2) : ℝ) + X ^ (q + 1)) := by
  have hrp : 0 < r := (by positivity : 0 < X / 4).trans_le hr
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrp
  have hroot := inverse_sqrt_radius_le hX hr
  have hroot' : (Real.sqrt r)⁻¹ ≤ 2 * X ^ (-(1 / 2) : ℝ) := by
    have he : (Real.sqrt r)⁻¹ = 2 * (1 / (2 * Real.sqrt r)) := by field_simp
    rw [he]
    linarith only [hroot]
  have H := mul_le_mul_of_nonneg_left hB (inv_pos.mpr hs).le
  rw [abs_mul, abs_of_pos hs] at H
  have hcanc : (Real.sqrt r)⁻¹ * (Real.sqrt r * |pv|) = |pv| := by field_simp
  rw [hcanc] at H
  apply H.trans
  have hmul := mul_le_mul_of_nonneg_right hroot'
    (by positivity : 0 ≤ C * (Y ^ (N - 1) + X ^ (q + 3 / 2)))
  apply hmul.trans_eq
  have he : X ^ (-(1 / 2) : ℝ) * X ^ (q + 3 / 2) = X ^ (q + 1) := by
    rw [← Real.rpow_add hX]
    congr 1
    ring
  calc
    _ = 2 * C * (Y ^ (N - 1) * X ^ (-(1 / 2) : ℝ) +
      X ^ (-(1 / 2) : ℝ) * X ^ (q + 3 / 2)) := by ring
    _ = _ := by rw [he]

end CriticalCollapse.RiiOwnerB
