module

public import CriticalCollapse.Proofs.BondiConv2.Radial
public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE1-E, fixed-cone part of E4:
the three radial quotient formulas have a uniform bound whenever the chart
derivatives have a uniform bound and the outgoing radius derivative has a
positive uniform lower bound. The coefficients contain no epsilon. -/
theorem radial_quotient_bounds {f1 f2 f3 r1 r2 r3 A d : ℝ}
    (hA : 0 ≤ A) (hd : 0 < d) (hr1 : d ≤ r1)
    (hf1 : |f1| ≤ A) (hf2 : |f2| ≤ A) (hf3 : |f3| ≤ A)
    (hr2 : |r2| ≤ A) (hr3 : |r3| ≤ A) :
    |f1/r1| ≤ A/d ∧
    |f2/r1^2-r2*f1/r1^3| ≤ A/d^2+A^2/d^3 ∧
    |f3/r1^3-3*r2*f2/r1^4-r3*f1/r1^4+3*r2^2*f1/r1^5| ≤
      A/d^3+4*A^2/d^4+3*A^3/d^5 := by
  have hrpos : 0 < r1 := hd.trans_le hr1
  have h1 : |f1/r1| ≤ A/d := by
    rw [abs_div, abs_of_pos hrpos]
    exact (div_le_div_of_nonneg_right hf1 hrpos.le).trans
      (div_le_div_of_nonneg_left hA hd hr1)
  have h2 : |f2/r1^2-r2*f1/r1^3| ≤ A/d^2+A^2/d^3 := by
    calc
      _ ≤ |f2/r1^2| + |r2*f1/r1^3| := abs_sub _ _
      _ = |f2| / r1^2+|r2| * |f1| / r1^3 := by
        rw [abs_div, abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos hrpos]
      _ ≤ A/d^2+A*A/d^3 := by gcongr
      _ = _ := by ring
  have h3 : |f3/r1^3-3*r2*f2/r1^4-r3*f1/r1^4+3*r2^2*f1/r1^5| ≤
      A/d^3+4*A^2/d^4+3*A^3/d^5 := by
    calc
      _ ≤ |f3/r1^3| + |3*r2*f2/r1^4| + |r3*f1/r1^4| + |3*r2^2*f1/r1^5| := by
        have h := abs_add_le (f3/r1^3-3*r2*f2/r1^4-r3*f1/r1^4) (3*r2^2*f1/r1^5)
        have h' := abs_sub (f3/r1^3-3*r2*f2/r1^4) (r3*f1/r1^4)
        have h'' := abs_sub (f3/r1^3) (3*r2*f2/r1^4)
        linarith
      _ = |f3| / r1^3+3*|r2| * |f2| / r1^4+|r3| * |f1| / r1^4+
          3*|r2| ^ 2*|f1| / r1^5 := by
        simp only [abs_div, abs_mul, abs_pow, abs_of_pos hrpos]
        norm_num
      _ ≤ A/d^3+3*A*A/d^4+A*A/d^4+3*A^2*A/d^5 := by gcongr
      _ = _ := by ring
  exact ⟨h1,h2,h3⟩

/-- Graph node RIIE1-E, fixed-cone Bondi bounds:
the landed within-domain conversion formulas turn the preceding quotient
estimate into actual radial derivative estimates, with each original domain retained. -/
theorem fixed_cone_radial_bounds {I J : Set ℝ} {f r : ℝ → ℝ} {v A d : ℝ}
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J) (hv : v ∈ I)
    (hmap : MapsTo r I J) (hf : ContDiffOn ℝ 3 f J) (hr : ContDiffOn ℝ 3 r I)
    (hA : 0 ≤ A) (hd : 0 < d) (hr1 : d ≤ derivWithin r I v)
    (hf1 : |derivWithin (f ∘ r) I v| ≤ A)
    (hf2 : |iteratedDerivWithin 2 (f ∘ r) I v| ≤ A)
    (hf3 : |iteratedDerivWithin 3 (f ∘ r) I v| ≤ A)
    (hr2 : |iteratedDerivWithin 2 r I v| ≤ A)
    (hr3 : |iteratedDerivWithin 3 r I v| ≤ A) :
    |iteratedDerivWithin 1 f J (r v)| ≤ A/d ∧
    |iteratedDerivWithin 2 f J (r v)| ≤ A/d^2+A^2/d^3 ∧
    |iteratedDerivWithin 3 f J (r v)| ≤ A/d^3+4*A^2/d^4+3*A^3/d^5 := by
  have hne : derivWithin r I v ≠ 0 := (hd.trans_le hr1).ne'
  have hfv := hf (r v) (hmap hv)
  have hrv := hr v hv
  rw [iteratedDerivWithin_one,
    BondiConv2.radialFirst (hfv.differentiableWithinAt (by norm_num))
      (hrv.differentiableWithinAt (by norm_num)) hmap hne,
    BondiConv2.radialSecond (hfv.of_le (by norm_num)) (hrv.of_le (by norm_num)) hJ hI hv hmap hne,
    BondiConv2.radialThird hfv hrv hJ hI hv hmap hne]
  exact radial_quotient_bounds hA hd hr1 hf1 hf2 hf3 hr2 hr3

end CriticalCollapse.RiiEps
