module

public import CriticalCollapse.Proofs.Bt233.Setup

@[expose] public section
namespace CriticalCollapse.Pa236
open Set

/-- Graph node P52G-PA (P52-GAPS L60–68): a bootstrap error with a
nonnegative extra exponent is bounded uniformly in that exponent. -/
theorem p52gPa_weight_absorption {x V A δ : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (_hV : 0 ≤ V) (hV1 : V ≤ 1) (hδ : 0 ≤ δ) :
    V * x ^ (A + δ) ≤ x ^ A := by
  rw [Real.rpow_add hx]
  have hp : x ^ δ ≤ 1 := Real.rpow_le_one hx.le hx1 hδ
  calc
    V * (x ^ A * x ^ δ) ≤ 1 * (x ^ A * 1) :=
      mul_le_mul hV1 (mul_le_mul_of_nonneg_left hp (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

/-- Graph node P52G-PA (P52-GAPS L63–68): triangle inequality combines
the source background bound and either bootstrap assumption. -/
theorem p52gPa_bootstrap_bound {x V A δ C a b : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hV : 0 ≤ V) (hV1 : V ≤ 1) (hδ : 0 ≤ δ)
    (hb : |b| ≤ C * x ^ A) (ha : |a-b| ≤ V * x ^ (A+δ)) :
    |a| ≤ (C+1) * x ^ A := by
  calc
    |a| = |a-b+b| := by congr 1; ring
    _ ≤ |a-b| + |b| := abs_add_le _ _
    _ ≤ x ^ A + C * x ^ A := add_le_add
      (ha.trans (p52gPa_weight_absorption hx hx1 hV hV1 hδ)) hb
    _ = _ := by ring

/-- Graph node P52G-PA (P52-GAPS L70): the asymptotic error is uniform
in delta once delta is at least the source exponent 2-alpha. -/
theorem p52gPa_asymptotic_error {x V A δ γ C a b q : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (_hV : 0 ≤ V) (hV1 : V ≤ 1) (hγδ : γ ≤ δ)
    (hb : |b-q| ≤ C * x ^ A * x ^ γ)
    (ha : |a-b| ≤ V * x ^ (A+δ)) :
    |a-q| ≤ (C+1) * x ^ A * x ^ γ := by
  have hp := Real.rpow_le_rpow_of_exponent_ge hx hx1 hγδ
  have he : V * x ^ (A+δ) ≤ x ^ A * x ^ γ := by
    rw [Real.rpow_add hx]
    calc
      V * (x ^ A * x ^ δ) ≤ 1 * (x ^ A * x ^ γ) :=
        mul_le_mul hV1 (mul_le_mul_of_nonneg_left hp (by positivity))
          (by positivity) (by positivity)
      _ = _ := one_mul _
  calc
    |a-q| = |(a-b)+(b-q)| := by congr 1; ring
    _ ≤ |a-b| + |b-q| := abs_add_le _ _
    _ ≤ x ^ A * x ^ γ + C * x ^ A * x ^ γ := add_le_add (ha.trans he) hb
    _ = _ := by ring

end CriticalCollapse.Pa236
