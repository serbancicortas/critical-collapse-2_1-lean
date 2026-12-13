module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps

private theorem log_abs_le_half_of_relative_error {x : ℝ}
    (hx : |x-1| ≤ 1/4) : |Real.log x| ≤ 1/2 := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hx
  have hx0 : 0 < x := by linarith
  have hInv : x⁻¹ ≤ 4/3 := by
    rw [inv_eq_one_div, div_le_iff₀ hx0]
    linarith
  have hLo := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
  rw [Real.log_inv] at hLo
  exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos hx0]⟩

/-- Graph node RIIE2-M (L.2675–2677 and STRIP2-CLOSE §2.3):
the printed A3 and A4 dispersion rows imply the logarithmic smallness
used in the zero-order strip transport. The approximate comparisons
are positive, and the uniform cutoff depends on the two coefficients
and the positive decay exponent before the cone or its fields. -/
theorem strip_log_bounds_from_dispersion (A B t : ℝ)
    (hB : 1 ≤ B) (ht : 0 < t) :
    ∃ U0 > 0, U0 ≤ 1 ∧
      ∀ U d gamma approxGamma rv approxRv norm : ℝ,
      0 < U → U ≤ U0 → 0 < d → 0 < norm →
      d/B ≤ norm/approxGamma → d/B ≤ approxRv →
      |norm/gamma-norm/approxGamma| ≤ A*d*U^t →
      |rv-approxRv| ≤ A*d*U^t →
      |Real.log (gamma/approxGamma)| ≤ 1/2 ∧ |Real.log (rv/approxRv)| ≤ 1/2 := by
  let K := max 1 (A*B)
  let U0 := (1/(4*K))^(t⁻¹)
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hb : 0 < 1/(4*K) := by positivity
  have hb1 : 1/(4*K) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨U0, Real.rpow_pos_of_pos hb _, Real.rpow_le_one hb.le hb1 (by positivity), ?_⟩
  intro U d gamma approxGamma rv approxRv norm hU hU0 hd hnorm hG hRv hA3 hA4
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hAB : A*B ≤ K := le_max_right _ _
  have hSmall : U^t ≤ 1/(4*K) := calc
    _ ≤ U0^t := Real.rpow_le_rpow hU.le hU0 ht.le
    _ = _ := by
      dsimp only [U0]
      rw [← Real.rpow_mul hb.le, inv_mul_cancel₀ ht.ne', Real.rpow_one]
  have hAd : A*d*U^t ≤ (d/B)/4 := by
    apply (le_div_iff₀ (show 0 < (4 : ℝ) by norm_num)).mpr
    apply (le_div_iff₀ hB0).mpr
    have hcoeff : (A*B)*U^t ≤ 1/4 := calc
      _ ≤ K*(1/(4*K)) := mul_le_mul hAB hSmall (by positivity) hK0.le
      _ = _ := by field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hcoeff hd.le]
  have hG0 : 0 < norm/approxGamma := (div_pos hd hB0).trans_le hG
  have hRv0 : 0 < approxRv := (div_pos hd hB0).trans_le hRv
  have hrel (x y : ℝ) (hy : 0 < y) (h : |x-y| ≤ y/4) : |x/y-1| ≤ 1/4 := by
    rw [div_sub_one hy.ne', abs_div, abs_of_pos hy, div_le_iff₀ hy]
    linarith
  have hLg := log_abs_le_half_of_relative_error
    (hrel (norm/gamma) (norm/approxGamma) hG0 (hA3.trans (hAd.trans (by gcongr))))
  have hinv : (norm/gamma)/(norm/approxGamma) = (gamma/approxGamma)⁻¹ := by
    rw [div_div_div_comm, div_self hnorm.ne', one_div, inv_div]
  rw [hinv, Real.log_inv, abs_neg] at hLg
  exact ⟨hLg,log_abs_le_half_of_relative_error
    (hrel rv approxRv hRv0 (hA4.trans (hAd.trans (by gcongr))))⟩

end CriticalCollapse.RiiEps
