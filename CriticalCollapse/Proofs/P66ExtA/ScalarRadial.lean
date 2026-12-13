module

public import CriticalCollapse.Proofs.BondiConv2.Radial
public import CriticalCollapse.Proofs.P66ExtA.Taylor

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node EXT-B3 (EXTE-CLOSE §4, scalar row): the first three
radial conversion polynomials cost exactly one power of x per radial
derivative. Here t = x^(c^2+1); the estimate holds for every positive t. -/
theorem scalarRadial_polynomial_bounds {x t C r₁ r₂ r₃ f₁ f₂ f₃ : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hC : 1 ≤ C)
    (hr₁ : x*t/C ≤ r₁) (hr₂ : |r₂| ≤ C*x*t^2) (hr₃ : |r₃| ≤ C*x*t^3)
    (hf₁ : |f₁| ≤ C*t) (hf₂ : |f₂| ≤ C*t^2) (hf₃ : |f₃| ≤ C*t^3) :
    |f₁/r₁| ≤ C^2/x ∧
    |f₂/r₁^2-r₂*f₁/r₁^3| ≤ 2*C^5/x^2 ∧
    |f₃/r₁^3-3*r₂*f₂/r₁^4-r₃*f₁/r₁^4+3*r₂^2*f₁/r₁^5| ≤ 8*C^8/x^3 := by
  have hC0 : 0 < C := by linarith
  have hbase : 0 < x*t/C := div_pos (mul_pos hx ht) hC0
  have hrpos : 0 < r₁ := hbase.trans_le hr₁
  have b₁ : |f₁/r₁| ≤ C^2/x := by
    rw [abs_div, abs_of_pos hrpos]
    calc
      _ ≤ (C*t)/(x*t/C) := by gcongr
      _ = _ := by field_simp
  have b₂a : |f₂/r₁^2| ≤ C^3/x^2 := by
    rw [abs_div, abs_pow, abs_of_pos hrpos]
    calc
      _ ≤ (C*t^2)/(x*t/C)^2 := by gcongr
      _ = _ := by field_simp
  have b₂b : |r₂*f₁/r₁^3| ≤ C^5/x^2 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hrpos]
    calc
      _ ≤ ((C*x*t^2)*(C*t))/(x*t/C)^3 := by gcongr
      _ = _ := by field_simp
  have h35 : C^3 ≤ C^5 := by
    have h2 : 1 ≤ C^2 := by nlinarith [sq_nonneg (C-1)]
    nlinarith [mul_nonneg (pow_nonneg hC0.le 3) (sub_nonneg.mpr h2)]
  have b₂ : |f₂/r₁^2-r₂*f₁/r₁^3| ≤ 2*C^5/x^2 := by
    calc
      _ ≤ |f₂/r₁^2| + |r₂*f₁/r₁^3| := abs_sub _ _
      _ ≤ C^3/x^2 + C^5/x^2 := add_le_add b₂a b₂b
      _ ≤ C^5/x^2 + C^5/x^2 := by gcongr
      _ = _ := by ring
  have b₃a : |f₃/r₁^3| ≤ C^4/x^3 := by
    rw [abs_div, abs_pow, abs_of_pos hrpos]
    calc
      _ ≤ (C*t^3)/(x*t/C)^3 := by gcongr
      _ = _ := by field_simp
  have b₃b : |3*r₂*f₂/r₁^4| ≤ 3*C^6/x^3 := by
    simp only [abs_div, abs_mul, abs_pow, abs_of_pos hrpos]
    norm_num only [abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    calc
      _ ≤ (3*(C*x*t^2)*(C*t^2))/(x*t/C)^4 := by gcongr
      _ = _ := by field_simp
  have b₃c : |r₃*f₁/r₁^4| ≤ C^6/x^3 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hrpos]
    calc
      _ ≤ ((C*x*t^3)*(C*t))/(x*t/C)^4 := by gcongr
      _ = _ := by field_simp
  have b₃d : |3*r₂^2*f₁/r₁^5| ≤ 3*C^8/x^3 := by
    simp only [abs_div, abs_mul, abs_pow, abs_of_pos hrpos]
    norm_num only [abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    calc
      _ ≤ (3*(C*x*t^2)^2*(C*t))/(x*t/C)^5 := by gcongr
      _ = _ := by field_simp
  have h48 : C^4 ≤ C^8 := by
    have h4 : 1 ≤ C^4 := one_le_pow₀ hC
    nlinarith [mul_nonneg (pow_nonneg hC0.le 4) (sub_nonneg.mpr h4)]
  have h68 : C^6 ≤ C^8 := by
    have h2 : 1 ≤ C^2 := one_le_pow₀ hC
    nlinarith [mul_nonneg (pow_nonneg hC0.le 6) (sub_nonneg.mpr h2)]
  refine ⟨b₁,b₂,?_⟩
  have htri : |f₃/r₁^3-3*r₂*f₂/r₁^4-r₃*f₁/r₁^4+3*r₂^2*f₁/r₁^5| ≤
      |f₃/r₁^3|+|3*r₂*f₂/r₁^4|+|r₃*f₁/r₁^4|+|3*r₂^2*f₁/r₁^5| := by
    linarith [abs_add_le (f₃/r₁^3-3*r₂*f₂/r₁^4-r₃*f₁/r₁^4) (3*r₂^2*f₁/r₁^5),
      abs_sub (f₃/r₁^3-3*r₂*f₂/r₁^4) (r₃*f₁/r₁^4),
      abs_sub (f₃/r₁^3) (3*r₂*f₂/r₁^4)]
  calc
    _ ≤ |f₃/r₁^3|+|3*r₂*f₂/r₁^4|+|r₃*f₁/r₁^4|+|3*r₂^2*f₁/r₁^5| := htri
    _ ≤ C^4/x^3+3*C^6/x^3+C^6/x^3+3*C^8/x^3 := by gcongr
    _ ≤ C^8/x^3+3*C^8/x^3+C^8/x^3+3*C^8/x^3 := by gcongr
    _ = _ := by ring

/-- Graph node P:exterior-region-epsilon-proposition#bondi-c3-exterior
(TeX L.2811–2812; EXT-B3 scalar row): apply the landed three radial
conversion formulas to within-domain chart derivatives. Both the source
and radial domains may be closed intervals; no open extension is assumed. -/
theorem scalarRadial_three_bounds {I J : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hJ : UniqueDiffOn ℝ J) {f r : ℝ → ℝ} {v x t C : ℝ}
    (hv : v ∈ I) (hmap : MapsTo r I J)
    (hf : ContDiffWithinAt ℝ 3 f J (r v)) (hr : ContDiffWithinAt ℝ 3 r I v)
    (hx : 0 < x) (ht : 0 < t) (hC : 1 ≤ C)
    (hr₁ : x*t/C ≤ derivWithin r I v)
    (hr₂ : |iteratedDerivWithin 2 r I v| ≤ C*x*t^2)
    (hr₃ : |iteratedDerivWithin 3 r I v| ≤ C*x*t^3)
    (hf₁ : |derivWithin (f ∘ r) I v| ≤ C*t)
    (hf₂ : |iteratedDerivWithin 2 (f ∘ r) I v| ≤ C*t^2)
    (hf₃ : |iteratedDerivWithin 3 (f ∘ r) I v| ≤ C*t^3) :
    |derivWithin f J (r v)| ≤ C^2/x ∧
    |iteratedDerivWithin 2 f J (r v)| ≤ 2*C^5/x^2 ∧
    |iteratedDerivWithin 3 f J (r v)| ≤ 8*C^8/x^3 := by
  have hC0 : 0 < C := by linarith
  have hr0 : derivWithin r I v ≠ 0 :=
    ne_of_gt ((div_pos (mul_pos hx ht) hC0).trans_le hr₁)
  rw [BondiConv2.radialFirst (hf.differentiableWithinAt (by norm_num))
      (hr.differentiableWithinAt (by norm_num)) hmap hr0,
    BondiConv2.radialSecond (hf.of_le (by norm_num)) (hr.of_le (by norm_num)) hJ hI hv hmap hr0,
    BondiConv2.radialThird hf hr hJ hI hv hmap hr0]
  exact scalarRadial_polynomial_bounds hx ht hC hr₁ hr₂ hr₃ hf₁ hf₂ hf₃

end CriticalCollapse.P66ExtA
