module

public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergyDomain

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set RiiEps

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2, 2.5).
The original outgoing magnitude is bounded by the incoming magnitude
throughout the prescribed first strip for one uniform cone threshold. -/
theorem rr64c1_physicalBulkWidth {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ L > 0, ∃ U₀ ∈ Ioc (0 : ℝ) 1, ∀ {uIn eps : ℝ}, 0 < eps → eps ≤ 1/16 →
      uIn < sourceConeCutoff eps → |uIn| ≤ U₀ →
      ∀ q ∈ firstStripSourceDomain n Λ uIn eps,
        0 < |q.1| ∧ |q.1| ≤ 1 ∧ 0 < |q.2| ∧ |q.2|^(2*(n : ℝ)) ≤ |q.1| ∧
        eps*Real.log (1/|q.1|) ≤ Real.log 2 ∧
        eps*Real.log (1/(|q.2|^(2*(n : ℝ)))) ≤ L := by
  let c := Elem.b0c n
  have hn₀ : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := by
    dsimp [c]
    rw [Elem.b0Par_c_sq n hn]
    field_simp
  obtain ⟨KL,hKL,KH,hKH,hCurve⟩ := rr64c1_prescribedCurveWidth hn hΛ
  let W := KH^(2*(n : ℝ))
  have hW : 0 < W := Real.rpow_pos_of_pos hKH _
  let U₀ := min 1 W⁻¹
  have hU₀ : U₀ ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min zero_lt_one (inv_pos.mpr hW),min_le_left _ _⟩
  let L := 1+2*(n : ℝ)*|Real.log KL|+(c^2+2)*Real.log 2
  have hLog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L,hL,U₀,hU₀,?_⟩
  intro uIn eps he he₁ hIn hSmall q hq
  let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
  have heLt : eps < 1 := he₁.trans_lt (by norm_num)
  have hEnd := Elem.uEps_neg he
  have hcE : NCData.cEps c eps ≠ 0 :=
    mul_ne_zero (sub_pos.mpr heLt).ne' (Elem.b0Par_c_pos n hn).ne'
  have hBounds : uIn ≤ q.1 ∧ q.1 ≤ sourceConeCutoff eps ∧
      t q.1 ≤ q.2 ∧ q.2 ≤ t (sourceConeCutoff eps) := by
    simpa only [firstStripSourceDomain,sourceStripEndpoint,t,c,B0.b0Vchart,
      Eps290.vCurveEps_eq_vCurve,NCData.cEps,mem_ofPred_eq] using hq
  obtain ⟨hqIn,hqEnd,hLower,hUpper⟩ := hBounds
  obtain ⟨_,_,hEnds,_,_,hNegative,_,_⟩ :=
    rr64c1_matchingGeometry (n := n) hΛ hcE hn₀ hIn.le hEnd
  have hEnd₂ : t (sourceConeCutoff eps) < 0 := hNegative (right_mem_Icc.mpr hEnds)
  have hq₂ : q.2 < 0 := hUpper.trans_lt hEnd₂
  have hy : 0 < |q.2| := abs_pos.mpr hq₂.ne
  have hq₁ : q.1 < 0 := hqEnd.trans_lt hEnd
  have hw : 0 < |q.1| := abs_pos.mpr hq₁.ne
  have hwSmall : |q.1| ≤ U₀ := by
    refine le_trans ?_ hSmall
    rw [abs_of_neg hq₁, abs_of_neg (hIn.trans hEnd)]
    exact neg_le_neg hqIn
  have hw₁ : |q.1| ≤ 1 := hwSmall.trans hU₀.2
  have hqLo : -1 ≤ q.1 := by rw [abs_of_neg hq₁] at hw₁; linarith only [hw₁]
  obtain ⟨_,hCurveHigh⟩ := hCurve hc he he₁ ⟨hqLo,hqEnd⟩
  have hY : |q.2| ≤ |NCData.vCurveEps c Λ eps q.1|^(1/(2*(n : ℝ))) := by
    rw [abs_of_neg hq₂]
    simpa only [t, neg_neg] using neg_le_neg hLower
  have hPower := Real.rpow_le_rpow (abs_nonneg q.2) (hY.trans hCurveHigh)
    (show 0 ≤ 2*(n : ℝ) by positivity)
  rw [Real.mul_rpow hKH.le (Real.rpow_nonneg hw.le _),← Real.rpow_mul hw.le,
    show (c^2+2)/(2*(n : ℝ))*(2*(n : ℝ)) = c^2+2 by field_simp] at hPower
  have hWPower : W*|q.1|^(c^2+1) ≤ 1 := by
    have hOrder : |q.1|^(c^2+1) ≤ |q.1| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hw hw₁
        (show 1 ≤ c^2+1 by linarith only [sq_nonneg c])
    have h := mul_le_mul_of_nonneg_left
      (hOrder.trans (hwSmall.trans (min_le_right 1 W⁻¹))) hW.le
    rwa [mul_inv_cancel₀ hW.ne'] at h
  have hyw : |q.2|^(2*(n : ℝ)) ≤ |q.1| := by
    refine hPower.trans ?_
    change W*|q.1|^(c^2+2) ≤ |q.1|
    rw [show c^2+2 = (c^2+1)+1 by ring, Real.rpow_add hw, Real.rpow_one, ← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hWPower hw.le
  have hIncomingCut : |Elem.uEps eps| ≤ |q.1| := by
    rw [abs_of_neg hEnd, abs_of_neg hq₁]
    exact neg_le_neg hqEnd
  have hLogIn := Rrx294.rrP_logWidth he hIncomingCut hw₁
  have hLogIn' : eps*Real.log (1/|q.1|) ≤ Real.log 2 := by
    rwa [Real.log_div one_ne_zero hw.ne',Real.log_one,zero_sub,
      ← abs_of_nonpos (Real.log_nonpos hw.le hw₁)]
  have hEndLo : -1 ≤ Elem.uEps eps := hqLo.trans hqEnd
  obtain ⟨hCurveLow,_⟩ := hCurve hc he he₁ ⟨hEndLo,le_rfl⟩
  have hCurveAbs : |t (sourceConeCutoff eps)| ≤ |q.2| := by
    rw [abs_of_neg hEnd₂, abs_of_neg hq₂]
    exact neg_le_neg hUpper
  have hEnd₀ : 0 < |Elem.uEps eps| := abs_pos.mpr hEnd.ne
  let beta := (c^2+2)/(2*(n : ℝ))
  have hEndAbs : |t (sourceConeCutoff eps)| =
      |NCData.vCurveEps c Λ eps (Elem.uEps eps)|^(1/(2*(n : ℝ))) := by
    rw [abs_of_neg hEnd₂]
    simp only [t,neg_neg,sourceConeCutoff,Elem.uEps]
  have hCurveLow' : KL*|Elem.uEps eps|^beta ≤ |q.2| :=
    hCurveLow.trans (hEndAbs ▸ hCurveAbs)
  have hLog := Real.log_le_log (mul_pos hKL (Real.rpow_pos_of_pos hEnd₀ _)) hCurveLow'
  rw [Real.log_mul hKL.ne' (Real.rpow_pos_of_pos hEnd₀ _).ne',
    Real.log_rpow hEnd₀, show Real.log |Elem.uEps eps| = -(1/eps)*Real.log 2 by
      rw [Elem.abs_uEps, Real.log_rpow (by norm_num)]] at hLog
  have hFactor : 0 ≤ eps*(2*(n : ℝ)) := by positivity
  have hScaled := mul_le_mul_of_nonneg_left hLog hFactor
  have hCancel : eps*(2*(n : ℝ))*(Real.log KL+beta*(-(1/eps)*Real.log 2)) =
      eps*(2*(n : ℝ))*Real.log KL-(c^2+2)*Real.log 2 := by
    dsimp [beta]
    field_simp
    ring
  rw [hCancel] at hScaled
  have hLogKL : -eps*(2*(n : ℝ))*Real.log KL ≤ 2*(n : ℝ)*|Real.log KL| := by
    calc
      _ = (2*(n : ℝ))*(eps*(-Real.log KL)) := by ring
      _ ≤ (2*(n : ℝ))*(1*|Real.log KL|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul_of_nonneg_left (neg_le_abs _) he.le).trans
          (mul_le_mul_of_nonneg_right (he₁.trans (by norm_num)) (abs_nonneg _))
      _ = _ := by rw [one_mul]
  refine ⟨hw,hw₁,hy,hyw,hLogIn',?_⟩
  rw [Real.log_div one_ne_zero (Real.rpow_pos_of_pos hy _).ne', Real.log_one, zero_sub,
    Real.log_rpow hy]
  dsimp [L]
  linarith only [hScaled,hLogKL]

end CriticalCollapse.RrChainE
