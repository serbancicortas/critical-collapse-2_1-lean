module

public import CriticalCollapse.Proofs.Upg277.GaugeGlueBound
public import CriticalCollapse.Proofs.Upg277.JetInterpolation

@[expose] public section
namespace CriticalCollapse.Upg277
open Set YClass ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), uniform fourth-gauge gluing
(619–622): a low third-jet cap and the two tracked
fourth-Holder caps supply the fourth sup internally by interpolation.
The full gauge Holder bound is affine in the piece caps, with coefficients
fixed by eta and beta; no compact fourth-order cap remains an input. -/
theorem c3Upg_restartGauge_uniform_holder_le {τ t eta β B H1 H2 : ℝ} {G : ℝ → ℝ}
    (hη : 0 < eta) (hβ : 0 ≤ β) (hτt : τ < t) (ht : t ≤ τ+7*eta)
    (hB : 0 ≤ B) (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2)
    (hG : ContDiffOn ℝ 4 G (Icc (τ-eta) t))
    (hLow : ∀ x ∈ Icc (τ-eta) t, |iteratedDerivWithin 3 G (Icc (τ-eta) t) x| ≤ B)
    (hOld : holderSemi1 β (Icc (τ-eta) τ) (iteratedDerivWithin 4 G (Icc (τ-eta) τ)) ≤ ENNReal.ofReal H1)
    (hFar : holderSemi1 β (Icc (τ-eta/2) t) (iteratedDerivWithin 4 G (Icc (τ-eta/2) t)) ≤ ENNReal.ofReal H2) :
    holderSemi1 β (Icc (τ-eta) t) (iteratedDerivWithin 4 G (Icc (τ-eta) t)) ≤
      ENNReal.ofReal (2*max H1 H2+2*(2/eta)^β*(4*B/eta+(H1+H2)*(8*eta)^β)) := by
  let S := 4*B/eta+(H1+H2)*(8*eta)^β
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have piece {a b H : ℝ} (hab : a < b) (ha : τ-eta ≤ a) (hb : b ≤ t)
      (hH : 0 ≤ H) (hHol : holderSemi1 β (Icc a b) (iteratedDerivWithin 4 G (Icc a b)) ≤ ENNReal.ofReal H) :
      ∀ x ∈ Icc a b, |iteratedDerivWithin 4 G (Icc a b) x| ≤ 2*B/(b-a)+H*(b-a)^β := by
    have hf := hG.mono (Icc_subset_Icc ha hb)
    have hu := uniqueDiffOn_Icc hab
    apply c3Upg_top_sup_of_lower_and_holder hab hβ hH
      (hf.continuousOn_iteratedDerivWithin (m := 3) (by norm_num) hu)
      (fun x hx => by simpa only [← iteratedDerivWithin_succ] using
        ((hf.differentiableOn_iteratedDerivWithin (m := 3) (by norm_num) hu) x hx).hasDerivWithinAt)
      (fun x hx => by
        rw [MiscSmall.sw2Yglue_derivative_restrict hab ha hb hG (by norm_num : 3 ≤ 4) hx]
        exact hLow x (Icc_subset_Icc ha hb hx))
      (fun x hx y hy => by
        have hh := abs_sub_le_holderSemi1 (hHol.trans_lt ENNReal.ofReal_lt_top).ne hx hy
        have hc : (holderSemi1 β (Icc a b) (iteratedDerivWithin 4 G (Icc a b))).toReal ≤ H := by
          simpa only [ENNReal.toReal_ofReal hH] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hHol
        exact hh.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (abs_nonneg _) _)))
  have hOldSup := piece (by linarith : τ-eta < τ) le_rfl hτt.le hH1 hOld
  have hFarSup := piece (by linarith : τ-eta/2 < t) (by linarith) le_rfl hH2 hFar
  have hmax : ∀ x ∈ Icc (τ-eta) t, |iteratedDerivWithin 4 G (Icc (τ-eta) t) x| ≤ S := by
    intro x hx
    by_cases hxτ : x ≤ τ
    · have hxx : x ∈ Icc (τ-eta) τ := ⟨hx.1,hxτ⟩
      rw [← MiscSmall.sw2Yglue_derivative_restrict (by linarith : τ-eta < τ) le_rfl hτt.le hG (by norm_num : 4 ≤ 4) hxx]
      have hh := hOldSup x hxx
      have he : τ-(τ-eta)=eta := by ring
      rw [he] at hh
      have hp := Real.rpow_le_rpow hη.le (show eta ≤ 8*eta by linarith) hβ
      have hp' := mul_le_mul_of_nonneg_left hp hH1
      have hn := mul_nonneg hH2 (Real.rpow_nonneg (by positivity : 0 ≤ 8*eta) β)
      have hd : 2*B/eta ≤ 4*B/eta := div_le_div_of_nonneg_right (by linarith) hη.le
      dsimp [S]
      exact hh.trans ((add_le_add hd hp').trans (by nlinarith only [hn]))
    · have hxx : x ∈ Icc (τ-eta/2) t := ⟨by linarith,hx.2⟩
      rw [← MiscSmall.sw2Yglue_derivative_restrict (by linarith : τ-eta/2 < t) (by linarith) le_rfl hG (by norm_num : 4 ≤ 4) hxx]
      have hh := hFarSup x hxx
      have hd : 2*B/(t-(τ-eta/2)) ≤ 4*B/eta := by
        calc _ ≤ 2*B/(eta/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          _ = _ := by ring
      have hp := Real.rpow_le_rpow (show 0 ≤ t-(τ-eta/2) by linarith)
        (show t-(τ-eta/2) ≤ 8*eta by linarith) hβ
      have hp' := mul_le_mul_of_nonneg_left hp hH2
      have hn := mul_nonneg hH1 (Real.rpow_nonneg (by positivity : 0 ≤ 8*eta) β)
      dsimp [S]
      nlinarith
  have hh := c3Upg_restartGauge_holder_le hη hβ (by linarith : τ-eta ≤ τ-eta/2) hτt
    hH1 hH2 (by positivity : 0 ≤ S/2) hG hOld hFar (fun x hx => by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_right (hmax x hx) (by norm_num))
  apply hh.trans_eq
  congr 1
  dsimp [S]
  ring

end CriticalCollapse.Upg277
