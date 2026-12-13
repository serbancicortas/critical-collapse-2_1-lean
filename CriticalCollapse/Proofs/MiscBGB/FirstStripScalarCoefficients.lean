module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.MiscBGB

/-- First-strip scalar transport (II-F-CLOSE §4.3).
The reciprocal radius term in a difference of quotients is controlled
by the radius difference itself. -/
theorem firstStrip_abs_quotient_sub {r re x xe : ℝ}
    (hr : 0 < r) (hre : 0 < re) :
    |xe / re - x / r| ≤ |xe - x| / re + |x| * |re - r| / (r * re) := by
  rw [show xe/re-x/r = (xe-x)/re - x*(re-r)/(r*re) by field_simp; ring]
  have hh : |(xe-x)/re - x*(re-r)/(r*re)| ≤ |(xe-x)/re| + |x*(re-r)/(r*re)| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((xe-x)/re) (-(x*(re-r)/(r*re)))
  simpa only [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hre] using hh

/-- First-strip scalar transport (II-F-CLOSE §4.3, c0 and c1').
The first two IIF-R estimates control the incoming coefficient and
the difference of incoming coefficients in the scalar wave equation. -/
theorem iifPhi_incoming_radius_coefficients {U a theta eps R r re u ue : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (ha : a ≤ 1) (ht : theta ≤ 2)
    (he : 0 ≤ eps) (he1 : eps ≤ 1) (hR : 0 ≤ R)
    (hr : U/3 ≤ r) (hre : U/4 ≤ re) (hu : |u| ≤ 1)
    (hDiff : |re-r| ≤ R * eps * U ^ (a+2-theta))
    (hDiffU : |ue-u| ≤ R * eps * U ^ (2-theta)) :
    |ue / re| ≤ (4 * (1+R)) * U⁻¹ ∧
    |ue / re - u / r| ≤ 16 * R * eps * U ^ (a-theta) := by
  have hr0 := (show 0 < U/3 by positivity).trans_le hr
  have hre0 := (show 0 < U/4 by positivity).trans_le hre
  have hp := Real.rpow_le_one hU.le hU1 (sub_nonneg.mpr ht)
  have hDiffU' : |ue-u| ≤ R := by
    calc
      _ ≤ R * eps * U ^ (2-theta) := hDiffU
      _ ≤ R * 1 * 1 := by gcongr
      _ = _ := by ring
  have hx : |ue| ≤ 1+R := by
    have hh := abs_add_le (ue-u) u
    rw [sub_add_cancel] at hh
    linarith only [hh,hDiffU',hu]
  have hFirst : |ue-u| / re ≤ 4 * R * eps * U ^ (a-theta) := by
    calc
      _ ≤ (R * eps * U ^ (2-theta)) / (U/4) := div_le_div₀ (by positivity) hDiffU (by positivity) hre
      _ = 4 * R * eps * U ^ (1-theta) := by
        rw [show (1-theta:ℝ) = (2-theta)-1 by ring, Real.rpow_sub hU (2-theta) 1, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [ha])) (by positivity)
  have hSecond : |u| * |re-r| / (r*re) ≤ 12 * R * eps * U ^ (a-theta) := by
    calc
      _ ≤ 1 * (R * eps * U ^ (a+2-theta)) / ((U/3)*(U/4)) := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul hu hDiff (abs_nonneg _) zero_le_one) (by positivity)
          (mul_le_mul hr hre (by positivity) hr0.le)
      _ = _ := by
        rw [show a-theta = (a+2-theta)-2 by ring, Real.rpow_sub hU (a+2-theta) 2, Real.rpow_two]
        ring
  refine ⟨?_, (firstStrip_abs_quotient_sub hr0 hre0).trans ?_⟩
  · rw [abs_div, abs_of_pos hre0]
    calc
      _ ≤ (1+R) / (U/4) := div_le_div₀ (by positivity) hx (by positivity) hre
      _ = _ := by ring
  · nlinarith only [hFirst, hSecond]

/-- First-strip scalar transport (II-F-CLOSE §4.3, c3 and c4).
Compare the outgoing radius quotients after substituting the exact
radial ratio e, in either the own chart or the common chart. -/
theorem iifPhi_outgoing_radius_coefficient_sub
    {U r re v e : ℝ} (hU : 0 < U) (hr : U/3 ≤ r) (hre : U/4 ≤ re) :
    |(e*v) / re - v / r| ≤ |v| * (4 / U) *
      (|e-1| + (3 / U) * |re-r|) := by
  have hr0 := (show 0 < U/3 by positivity).trans_le hr
  have hre0 := (show 0 < U/4 by positivity).trans_le hre
  have hEq : (e*v) / re - v / r = (v/re) * ((e-1) - (re-r)/r) := by
    field_simp
    ring
  rw [hEq, abs_mul, abs_div, abs_of_pos hre0]
  have hDiff : |re-r| / r ≤ (3/U) * |re-r| := by
    calc
      _ ≤ |re-r| / (U/3) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hr
      _ = _ := by ring
  have hCoeff : |v| / re ≤ |v| * (4/U) := by
    calc
      _ ≤ |v| / (U/4) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hre
      _ = _ := by ring
  have hSource : |(e-1) - (re-r)/r| ≤ |e-1| + (3/U) * |re-r| := by
    have hh : |(e-1) - (re-r)/r| ≤ |e-1| + |(re-r)/r| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (e-1) (-((re-r)/r))
    apply hh.trans
    rw [abs_div, abs_of_pos hr0]
    exact add_le_add_right hDiff _
  exact mul_le_mul hCoeff hSource (abs_nonneg _) (by positivity)

end CriticalCollapse.MiscBGB
