module

public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
public import CriticalCollapse.Proofs.Prio12.FirstStripCurveSource

@[expose] public section

namespace CriticalCollapse.Prio12

open Set B0 B0x287 Elem NCData RrChainA Rrx294 MiscBGB

/-- RR-64-A (A4)–(A6) and (B1) radius and gamma estimates for a
Region I solution with the standing B0 cone trace in the physical chart. -/
theorem rr64A_curveRadiusGammaOfStandingBackground {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U₀ > 0, ∃ e > 0, ∃ C > 0, ∃ B > 0,
    ∀ uIn ∈ Ico (-U₀) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let S := regionIEps uIn t (b0c n) Λ eps
      let ce := cEps (b0c n) eps
      let x := ce^2
      let α := alphaEps (b0c n) eps
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ S Ω r φ → HasCenterData S (phiCenterLog ce) Ω r φ →
        (∀ v, (t,v) ∈ S →
          r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        ∀ u ∈ Icc uIn t,
          let p := (u,vCurveEps (b0c n) Λ eps u)
          let W := |u|
          let Y := |p.2|
          let γ := Ω p / partialV S r p
          let γa := 4/|Λ| * W^(-α)
          |r p-(W-Y)/2| ≤ C*W^3 ∧
          |partialU S r p+1/2| ≤ C*W^2 ∧ |partialV S r p-1/2| ≤ C*W^(2-α) ∧
          W/8 ≤ r p ∧ r p ≤ W ∧
          |Real.log γ-(Real.log 2-2*x*Real.log (4*Real.sqrt (Y/W)))| ≤ B*W^(2-α) ∧
          |γ/γa-1| ≤ (Real.exp B*B)*W^(2-α) ∧
          |γ-γa| ≤ (4/|Λ| * (Real.exp B*B))*W^(2-2*α) := by
  obtain ⟨U,hU,e,he,C,hC,B,hB,H⟩ := rr64A_curveRadiusGammaOnPrescribedRegionI hn hΛ
  refine ⟨min U (bgSourceCutoff hn hΛ),lt_min hU (bgSourceCutoff_pos hn hΛ),
    min e (1/16),lt_min he (by norm_num),C,hC,B,hB,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps heps t S ce x α Ω r φ hS hCS hTrace
  have huU : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huBg : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have heE : eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)) :=
    ⟨heps.1,heps.2.trans_le (le_min ((min_le_left _ _).trans (min_le_left _ _))
      (min_le_right _ _))⟩
  have he16 : eps ≤ 1/16 := heps.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcb := b0Par_c_pos n hn
  have hce : ce ≠ 0 := mul_ne_zero (by linarith only [he16]) hcb.ne'
  have hTop := vCurveEps_neg (b0c n) Λ eps t hΛ hce (uEps_neg heps.1)
  have hBg := rr64A_standingBackgroundNegative hn hΛ huBg hV0 hSb hCb
  refine H (b0c n) (b0c_sq_eq n hn) uIn huU eps heE Ω r φ hS hCS ?_
  intro v hv
  have hVD : (t,v) ∈ b0D uIn := ⟨hv.1,hv.2.2.1,hv.2.2.2.trans_lt hTop⟩
  obtain ⟨_,hr,hφ⟩ := hBg (t,v) hVD
  obtain ⟨hR,hP⟩ := hTrace v hv
  exact ⟨hR.trans hr,by rw [hP,hφ,div_self hcb.ne',one_mul]⟩

end CriticalCollapse.Prio12
