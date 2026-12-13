module

public import CriticalCollapse.Proofs.Core239.VcContraction

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GAb1 ReadyD179 Ctr220 Inv216 GtCt14

/-- The constant part c₀(K) of C_SN2(K,R), CTX-VC L.634. -/
noncomputable def vcC0 (Λ α K : ℝ) : ℝ := cSN2 Λ α K 0

/-- The coefficient c₁(K) of R in C_SN2(K,R), CTX-VC L.634, after expanding Z₂*. -/
noncomputable def vcC1 (Λ α K : ℝ) : ℝ :=
  1296 * smallL2 Λ K ^ 2 * (1 + 72 * K) * cA α

/-- The full allowed triangle length 2η̄ of CTX-VC. The last two entries are the explicit power forms of δ_c's
two inequalities. K denotes the source K₂′=K₂+1. -/
noncomputable def vcDelta (Λ α K : ℝ) : ℝ :=
  min (1 / bigM2 Λ K) (min (delta14 (bigM2 Λ K)) (min (deltaH2 Λ α K)
    (min (deltaL1 α (vcK Λ K)) (min (GtMisc.deltaX1 (vcK Λ K) (vcL Λ α K) (α - 1 / 2))
      (min ((16 * cA2 α * vcC1 Λ α K) ^ (-(1 / (1 - (α - 1 / 2)))))
        ((8 * ctxAb1CA α * vcCX Λ α K) ^ (-(1 / (1 - (α - 1 / 2))))))))))

/-- Graph node CTX-VC, threshold definition:
η̄ is half the whole-triangle threshold, fixed before the top norm,
the cone datum, its radius gap, and the old interval are chosen. -/
noncomputable def vcEtaBar (Λ α K : ℝ) : ℝ := vcDelta Λ α K / 2

/-- Graph node CTX-VC, top-order constants:
the trace constant is exactly affine in the top Holder bound. -/
theorem ctxVc_traceConstant (Λ α K R : ℝ) :
    cSN2 Λ α K R = vcC0 Λ α K + vcC1 Λ α K * R := by
  unfold vcC0 vcC1 cSN2 z2Star
  ring

/-- Graph node CTX-VC, smallness: the power
threshold has the precise absorption inequality used by the source. -/
theorem powerThreshold {B e d : ℝ} (hB : 0 < B) (he : 0 < e)
    (hd : 0 ≤ d) (hsmall : d ≤ B ^ (-(1 / e))) : B * d ^ e ≤ 1 := by
  have hp := Real.rpow_le_rpow hd hsmall he.le
  have hpow : (B ^ (-(1 / e))) ^ e = B⁻¹ := by
    rw [← Real.rpow_mul hB.le]
    have hm : -(1 / e) * e = -1 := by field_simp
    rw [hm, Real.rpow_neg_one]
  rw [hpow] at hp
  calc B * d ^ e ≤ B * B⁻¹ := mul_le_mul_of_nonneg_left hp hB.le
    _ = 1 := mul_inv_cancel₀ hB.ne'

/-- Graph node CTX-VC: all constants and
the small-width threshold are positive using only the lower C² bound. -/
theorem vc_constants_pos {Λ α K : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hK : 1 ≤ K) :
    0 < vcK Λ K ∧ 0 < vcL Λ α K ∧ 0 < vcCX Λ α K ∧
      0 < vcC0 Λ α K ∧ 0 < vcC1 Λ α K ∧ 0 < vcEtaBar Λ α K := by
  have hk : 0 < vcK Λ K := by unfold vcK; have := abs_nonneg Λ; positivity
  have ha : 0 < cA α := cA_pos hα.2
  have hl : 0 < vcL Λ α K := by unfold vcL; positivity
  have hx : 0 < vcCX Λ α K := by unfold vcCX; positivity
  have hM4 := bigM2_ge_four Λ K
  have hM : 0 < bigM2 Λ K := by linarith
  have hsl : 0 < smallL2 Λ K := by unfold smallL2 bigL2; positivity
  have hc0 : 0 < vcC0 Λ α K := cSN2_pos hα.2 hK le_rfl
  have hc1 : 0 < vcC1 Λ α K := by unfold vcC1; positivity
  have hA : 0 < cA2 α := by linarith [cA2_ge_four hα.1]
  have hA1 : 0 < ctxAb1CA α := (ctxAb1_constants_nonneg hα).2.2
  have hd14 := (delta14_properties hM4 (le_refl _)).1
  have hdH := Znorm186.deltaH2_pos Λ α K
  have hdL : 0 < deltaL1 α (vcK Λ K) := by unfold deltaL1; positivity
  have hdX : 0 < GtMisc.deltaX1 (vcK Λ K) (vcL Λ α K) (α - 1 / 2) := by
    unfold GtMisc.deltaX1
    positivity
  have hd : 0 < vcEtaBar Λ α K := by unfold vcEtaBar vcDelta; positivity
  exact ⟨hk, hl, hx, hc0, hc1, hd⟩

/-- Graph node CTX-VC: every
whole-triangle length δ≤2η̄ satisfies all analytic thresholds, and
both top-order and trace-difference absorption conditions. -/
theorem ctxVc_widthBounds {Λ α K δ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hK : 1 ≤ K)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 2 * vcEtaBar Λ α K) :
    δ ≤ min 1 (min (delta14 (bigM2 Λ K)) (min (1 / bigM2 Λ K)
      (min (deltaL1 α (vcK Λ K)) (GtMisc.deltaX1 (vcK Λ K) (vcL Λ α K) (α - 1 / 2))))) ∧
    δ ≤ deltaH2 Λ α K ∧
    8 * cA2 α * vcC1 Λ α K * δ ^ (1 - (α - 1 / 2)) ≤ 1 / 2 ∧
    2 * ctxAb1CA α * vcCX Λ α K * δ ^ (1 - (α - 1 / 2)) ≤ 1 / 4 := by
  have hp := vc_constants_pos (Λ := Λ) hα hK
  have hc₁ := hp.2.2.2.2.1
  have hcx := hp.2.2.1
  have hA : 0 < cA2 α := by linarith [cA2_ge_four hα.1]
  have hA1 : 0 < ctxAb1CA α := (ctxAb1_constants_nonneg hα).2.2
  have hd : δ ≤ vcDelta Λ α K := by simpa only [vcEtaBar, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hsmall
  unfold vcDelta at hd
  simp only [le_min_iff] at hd
  obtain ⟨hdM, hd14, hdH, hdL, hdX, hdT, hdC⟩ := hd
  have hM4 := bigM2_ge_four Λ K
  have hd1 : δ ≤ 1 := hdM.trans ((div_le_one (by linarith : 0 < bigM2 Λ K)).2 (by linarith))
  have he : 0 < 1 - (α - 1 / 2) := by linarith [hα.2]
  have ht := powerThreshold (by positivity : 0 < 16 * cA2 α * vcC1 Λ α K) he hδ hdT
  have hc := powerThreshold (by positivity : 0 < 8 * ctxAb1CA α * vcCX Λ α K) he hδ hdC
  exact ⟨by simpa only [le_min_iff] using And.intro hd1 ⟨hd14, hdM, hdL, hdX⟩,
    hdH, by nlinarith, by nlinarith⟩

end CriticalCollapse.Core239
