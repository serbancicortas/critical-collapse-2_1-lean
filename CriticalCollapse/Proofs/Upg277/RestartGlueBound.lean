module

public import CriticalCollapse.Proofs.Cxt273.ThirdDatumGlue

@[expose] public section
namespace CriticalCollapse.Upg277
open Set YClass ZClass MiscSmall Cxt273
open scoped ENNReal

/-- Graph node C3-UPG(iv), quantitative restart-data gluing
(619–622): numerical old Y3,
far C3 and far Holder caps bound the full physical restart Y3 norm.
The overlap coefficient is explicit; every dependence on high data
is linear, including pairs that straddle the two pieces. -/
theorem c3Upg_restartDatum_glue_norm_le {α L b c A B H : ℝ} {f : ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hc : 0 < c) (hcb : c < b) (hbL : b ≤ L)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hH : 0 ≤ H)
    (hOld : MemY3 α b f) (hOldN : y3Norm α b f ≤ A)
    (hFar : ContDiffOn ℝ 3 f (Icc c L))
    (hFarN : ∀ j ≤ 3, ∀ x ∈ Icc c L, |iteratedDerivWithin j f (Icc c L) x| ≤ B)
    (hHol : holderSemi1 α (Icc c L) (iteratedDerivWithin 3 f (Icc c L)) ≤ ENNReal.ofReal H) :
    MemY3 α L f ∧
      y3Norm α L f ≤ max A B+max A (L^(1/2:ℝ)*H)+
        2*L^(1/2:ℝ)*(b-c)^(-α)*max A B := by
  have hL : 0 < L := (hc.trans hcb).trans_le hbL
  have hbc : 0 < b-c := sub_pos.mpr hcb
  have hfin := hHol.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hFull,hSemi⟩ := c3Upg_restartDatum_glue hα hc hcb hbL hOld hFar hfin
  have hck : ckNorm 3 b f ≤ A := (le_add_of_nonneg_right wSemi_nonneg).trans hOldN
  have hsemi : y3Semi α b f ≤ A := (le_add_of_nonneg_left ckNorm_nonneg).trans hOldN
  have hmax : 0 ≤ max A B := hA.trans (le_max_left _ _)
  have hder (j : ℕ) (hj : j ≤ 3) (x : ℝ) (hx : x ∈ Icc 0 L) :
      |iteratedDerivWithin j f (Icc 0 L) x| ≤ max A B := by
    by_cases hxb : x ≤ b
    · have hx' : x ∈ Icc 0 b := ⟨hx.1,hxb⟩
      rw [← sw2Yglue_derivative_restrict (hc.trans hcb) le_rfl hbL hFull.1 hj hx']
      exact ((abs_le_ckNorm hOld.1 hj hx').trans hck).trans (le_max_left _ _)
    · have hx' : x ∈ Icc c L := ⟨by linarith,hx.2⟩
      rw [← sw2Yglue_derivative_restrict (hcb.trans_le hbL) hc.le le_rfl hFull.1 hj hx']
      exact (hFarN j hj x hx').trans (le_max_right _ _)
  have hckFull := ckNorm_le hmax hder
  have hsup : YClass.supNorm L (iteratedDerivWithin 3 f (Icc 0 L)) ≤ max A B := by
    apply Real.sSup_le _ hmax
    rintro _ ⟨x,hx,rfl⟩
    exact hder 3 le_rfl x hx
  have hHolReal : (holderSemi1 α (Icc c L) (iteratedDerivWithin 3 f (Icc c L))).toReal ≤ H := by
    simpa only [ENNReal.toReal_ofReal hH] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hHol
  have hs : y3Semi α L f ≤ max A (L^(1/2:ℝ)*H)+2*L^(1/2:ℝ)*(b-c)^(-α)*max A B := by
    apply hSemi.trans
    apply add_le_add
    · exact max_le_max hsemi (mul_le_mul_of_nonneg_left hHolReal (Real.rpow_nonneg (by linarith) _))
    · exact mul_le_mul_of_nonneg_left hsup (by positivity)
  exact ⟨hFull,by unfold y3Norm; linarith⟩

end CriticalCollapse.Upg277
