module

public import CriticalCollapse.Proofs.RrChainE.SharpnessAnomaly
public import CriticalCollapse.Proofs.RrChainA.ClippedMixedData
public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem NCData Rrx294 RrChainA RrChainB RrChainC RrChainE
  DoubleNull GammaCe B0 B0x287

set_option autoImplicit false

/-- The terminal lower bound for the anomaly depends only on the
prescribed background radius trace, even if the carrier for that trace
is another source solution and the chart uses a larger interval. -/
theorem rrF1FA_terminal_anomaly {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ k > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo 0 (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let v := epsilonSeam c Λ eps
      let m := firstStripIndex c eps
      let V := firstStripPowerV c eps v
      let σ := firstStripPowerV c eps t
      ∀ s : NonCollapsingSolutionData t v eps Λ,
        (∀ x ∈ Icc t v, s.radiusEps (t,x) = rb (toUV n (t,x))) →
        let H := fun W =>
          let x := outgoingPowerInverse m (max σ W)
          eps*(2-eps)*Real.log (2*partialV s.domain s.radius (t,x))
        ∀ z < σ, ContDiffOn ℝ 1 H (Icc z V) →
          k*eps ≤ derivWithin H (Icc z V) V := by
  obtain ⟨k,hk,UA,hUA,hUA₁,hLower⟩ := rrF1FA_prescribedAnomalyLower hn hΛ
  obtain ⟨UB,hUB,eB,heB,heBmax,hB⟩ := r63b1_source hn hΛ
  let U := min (min (1/2 : ℝ) UA) (min UB (MiscBGB.bgSourceCutoff hn hΛ))
  let e := min (1/16 : ℝ) eB
  refine ⟨U,lt_min (lt_min (by norm_num) hUA) (lt_min hUB (MiscBGB.bgSourceCutoff_pos hn hΛ)),
    e,lt_min (by norm_num) heB,k,hk,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hcenter eps he c t v m V σ s hs H z hz hH
  have hU' (u : ℝ) (h : U ≤ u) : uIn ∈ Ico (-u) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have hU₁ : U ≤ 1/2 := (min_le_left ..).trans (min_le_left ..)
  have hIn : uIn < t := ((bn01_between_iff hu.2 (by linarith only [hu.1,hU₁]) he.1).mpr
    (he.2.trans_le (min_le_right ..))).1
  have hcEq := b0c_sq_eq n hn
  have he16 := he.2.le.trans ((min_le_left ..).trans (min_le_left ..))
  obtain ⟨D,hDom,hCenter,_,hRad,_,_⟩ := hB c hcEq uIn hu.2
    (hAbs.trans ((min_le_right ..).trans (min_le_left ..))) eps he.1
    (he.2.trans_le ((min_le_left ..).trans (min_le_right ..))) hIn
  have hStand := Prio12.rr64A_standingBackgroundNegative hn hΛ
    (hU' _ ((min_le_right ..).trans (min_le_right ..))) hV₀ hsol hcenter
  have ht : t < 0 := uEps_neg he.1
  have hPar := rrP_sourceParameterBounds hn hcEq
  have ha := (rrP_parameterShifts hPar.1 hPar.2 he.1.le he16).2.2.2.2.1.trans_lt hPar.2
  have hd : cEps c eps ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hv : v < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hm : 0 < m := one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr ha))
  have hv0 : V < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  have hσV : σ < V := by
    apply neg_lt_neg
    exact Real.rpow_lt_rpow (abs_nonneg v)
      (by rw [abs_of_neg hv,abs_of_neg ht]; exact neg_lt_neg s.hab) (by positivity)
  have hEq (x : ℝ) (hx : x ∈ Icc t v) : s.radius (t,x) = D.radius (t,x) := by
    have hPaper : (t,x) ∈ b0D uIn := ⟨hIn.le,hx.1,hx.2.trans_lt hv⟩
    exact (s.radius_data x hx).symm.trans
      ((hs x hx).trans ((hStand _ hPaper).2.1.trans (hRad (D.cone x hx)).symm))
  have hDV : EqOn (fun x => partialV s.domain s.radius (t,x))
      (fun x => partialV D.domain D.radius (t,x)) (Icc t v) := by
    intro x hx
    simpa only [one_mul] using
      partialV_eq_of_scaled_cone_data s.hab D.cone s.cone
        (D.solution.2.2.2.1.differentiableOn (by norm_num))
        (s.solution.2.2.2.1.differentiableOn (by norm_num))
        (c := 1) (fun y hy => by rw [one_mul]; exact hEq y hy) hx
  let H₀ := fun x => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (t,x))
  let J₀ := Icc σ V
  have hMaps : MapsTo (outgoingPowerInverse m) J₀ (Icc t v) := by
    intro W hW
    have hmOn := (rrF1ChDef_powerInverseGeometry hm).2.monotoneOn
    have hW0 := hW.2.trans_lt hv0
    have h₁ := hmOn (hσV.trans hv0) hW0 hW.1
    have h₂ := hmOn hW0 hv0 hW.2
    rw [show outgoingPowerInverse m σ = t from rrF1ChDef_powerInverse_left hm ht] at h₁
    rw [show outgoingPowerInverse m V = v from rrF1ChDef_powerInverse_left hm hv] at h₂
    exact ⟨h₁,h₂⟩
  have hEqu : EqOn H (H₀ ∘ outgoingPowerInverse m) J₀ := by
    intro W hW
    dsimp only [H,H₀,Function.comp_apply]
    rw [max_eq_right hW.1]
    have heq := hDV (hMaps hW)
    simp only at heq
    rw [heq]
  have hEnd : V ∈ J₀ := ⟨hσV.le,le_rfl⟩
  have hSub : J₀ ⊆ Icc z V := fun _ hw => ⟨hz.le.trans hw.1,hw.2⟩
  have hDer := (hH.differentiableOn one_ne_zero V (hSub hEnd)).hasDerivWithinAt.mono hSub
  have hDer' := (hDer.congr hEqu.symm (hEqu hEnd).symm).derivWithin (uniqueDiffOn_Icc hσV V hEnd)
  rw [← hDer']
  exact hLower c hcEq uIn (hU' _ ((min_le_left ..).trans (min_le_right ..))) eps
    ⟨he.1,he.2.trans_le (min_le_min (min_le_left ..) le_rfl)⟩ D hDom hCenter

end CriticalCollapse.Cond
