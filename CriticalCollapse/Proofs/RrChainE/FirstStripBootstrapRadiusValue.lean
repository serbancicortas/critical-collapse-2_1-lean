module

public import CriticalCollapse.Proofs.RrChainE.FirstStripRadiusBootstrap
public import CriticalCollapse.Proofs.Geom.BPast

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Geom RiiEps DoubleNull

/-- Graph node RR-64-C1 (RR-O2 §4.0, K3).
Integrating the common-chart outgoing radius slope difference from the
matching curve yields the radius value bound used in the energy step.
The slope logarithm is used only along the relative past of the evaluation point. -/
theorem rr64c1_radiusValueOnBootstrapPast {n : ℕ} (hn : 4 ≤ n) {Λ eta R M B : ℝ}
    (hΛ : Λ < 0) (heta : 0 < eta) (heta₁ : eta ≤ 1)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ C > 0, ∃ U₀ ∈ Ioc (0 : ℝ) 1,
      ∀ {uIn eps : ℝ} {O r phi OE rE phiE : ℝ × ℝ → ℝ},
      0 < eps → eps ≤ 1/16 → uIn < sourceConeCutoff eps → |uIn| ≤ U₀ →
      let c := Elem.b0c n
      let a := c^2
      let ae := (NCData.cEps c eps)^2
      let theta := eta/(40*(n : ℝ))
      let D := firstStripSourceDomain n Λ uIn eps
      let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
      let mu := fun y : ℝ => ((1-a)/(1-ae))*|y|^(2*(n : ℝ)*(ae-a))
      IsDoubleNullSolution 3 Λ D O r phi →
      IsDoubleNullSolution 3 Λ D OE rE phiE →
      (∀ x ∈ Icc uIn (sourceConeCutoff eps), |rE (x,t x)-r (x,t x)| ≤ B*eps*|x|^3) →
      ∀ S : Set (ℝ × ℝ), IsBPast D S →
      (∀ q ∈ S,
        let w := |q.1|
        let rv := partialV D r q
        let rvE := partialV D rE q
        0 < rv ∧ 0 < rvE ∧
        rv ≤ R*(|q.2|^(2*(n : ℝ)-1)+w^(a+2)) ∧
        |Real.log (mu q.2*rvE)-Real.log rv| ≤ M*eps*(1+Real.log (1/w))) →
      ∀ p ∈ S, |rE p-r p| ≤ C*eps*|p.1|^(a+2-theta) := by
  let a₀ := (Elem.b0c n)^2
  let beta := (a₀+2)*(1-a₀)
  let theta₀ := eta/(40*(n : ℝ))
  let m := 2*(n : ℝ)-1
  let K := 2*a₀/(1-a₀)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have ha₀ : 7/8 ≤ a₀ := (Elem.b0Par_c_sq_mem n hn).1.1
  have ha₁ : a₀ < 1 := (Elem.b0Par_c_sq_mem n hn).1.2
  have haEq : a₀ = (2*(n : ℝ)-1)/(2*(n : ℝ)) := by
    dsimp [a₀]
    rw [Elem.b0Par_c_sq n hn]
    field_simp
  have hBeta : beta ≤ 1 := by
    dsimp only [beta]
    have h := mul_le_mul (show a₀+2 ≤ 3 by linarith) (show 1-a₀ ≤ 1/8 by linarith)
      (sub_nonneg.mpr ha₁.le) (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h]
  have hBetaPower : beta*m = a₀+2-beta := by
    have hFactor : (1-a₀)*(2*(n : ℝ)) = 1 := by
      rw [haEq]
      field_simp
      ring
    dsimp only [beta,m]
    linear_combination (a₀+2)*hFactor
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have ht : theta₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by dsimp [theta₀]; positivity, ?_⟩
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hK : 0 ≤ K := div_nonneg (by linarith) (sub_nonneg.mpr ha₁.le)
  obtain ⟨W,hW,k,hk,hCurves⟩ := rr64c1_triangleCurveWidths hn hΛ
  obtain ⟨L,hL,U₀,hU₀,hWidth⟩ := rr64c1_physicalBulkWidth hn hΛ
  let R₀ := R*(W^m+1)
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  obtain ⟨F,hF,hForcing⟩ := rr64c1_mixedRadiusForcing (a := 1-beta) (Λ := 2)
    (J := max (Real.log 2) L) (K := K*(2*(n : ℝ))) hR₀ hM (by positivity)
  let C := B+F/theta₀*(W+W^(1-theta₀)/(1-theta₀))
  have ht₀ : 0 < theta₀ := ht.1
  have htGap : 0 < 1-theta₀ := sub_pos.mpr ht.2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,U₀,hU₀,?_⟩
  intro uIn eps O r phi OE rE phiE he he₁ hIn hSmall c a ae theta D t mu
    hSol hSolE hCurve S hPast hData p hp
  have hpD := hPast.1 hp
  set w := |p.1|
  obtain ⟨hw,hw₁,_,_,_,_⟩ := hWidth he he₁ hIn hSmall p hpD
  have heLt : eps < 1 := he₁.trans_lt (by norm_num)
  let b := Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) p.2
  obtain ⟨hub,hbEnd,hAt,hSub,_,_⟩ := rr64c1_energyDomain hn hΛ he heLt hIn p hpD
  change p.1 ≤ b at hub
  change b ≤ sourceConeCutoff eps at hbEnd
  change t b = p.2 at hAt
  have hbNeg : b < 0 := hbEnd.trans_lt (Elem.uEps_neg he)
  have hpNeg := hub.trans_lt hbNeg
  have hpLo : -1 ≤ p.1 := by rw [abs_of_neg hpNeg] at hw₁; linarith
  have hcE : NCData.cEps c eps ≠ 0 :=
    mul_ne_zero (sub_pos.mpr heLt).ne' (Elem.b0Par_c_pos n hn).ne'
  have hnNat : 0 < n := by omega
  obtain ⟨_,_,hEnds,_,_,hNegative,_,_⟩ :=
    rr64c1_matchingGeometry (n := n) hΛ hcE hnNat hub hbNeg
  have hyNeg : p.2 < 0 := by rw [← hAt]; exact hNegative (right_mem_Icc.mpr hEnds)
  have hY : t p.1 ≤ p.2 := hAt ▸ hEnds
  have hCurveWidth := (hCurves he he₁ hpLo hub hbEnd).1
  have hLine : MapsTo (fun y : ℝ => (p.1,y)) (Icc (t p.1) p.2) D := by
    intro y hy
    have hy' : y ∈ Icc (t p.1) (t b) := ⟨hy.1,hy.2.trans_eq hAt.symm⟩
    exact hSub ⟨⟨left_mem_Icc.mpr hub,hy'⟩,hy.1⟩
  let wa := w^a
  have hwa : 0 < wa := Real.rpow_pos_of_pos hw _
  let g := fun y : ℝ => (rE (p.1,y)-r (p.1,y))/wa
  let dg := fun y : ℝ => (partialV D rE (p.1,y)-partialV D r (p.1,y))/wa
  have hDer (y : ℝ) (hy : y ∈ Icc (t p.1) p.2) :
      HasDerivWithinAt g (dg y) (Icc (t p.1) p.2) y := by
    have hq := hLine hy
    have hPath : HasDerivWithinAt (fun z : ℝ => (p.1,z)) ((0 : ℝ),(1 : ℝ))
        (Icc (t p.1) p.2) y :=
      (hasDerivWithinAt_const y _ p.1).prodMk (hasDerivWithinAt_id y _)
    have hJet (f : ℝ × ℝ → ℝ) (hf : DifferentiableWithinAt ℝ f D (p.1,y)) :
        HasDerivWithinAt (fun z : ℝ => f (p.1,z)) (partialV D f (p.1,y))
          (Icc (t p.1) p.2) y :=
      hf.hasFDerivWithinAt.comp_hasDerivWithinAt y hPath hLine
    have hd := hJet r (hSol.2.2.2.1.differentiableOn (by norm_num) _ hq)
    have hdE := hJet rE (hSolE.2.2.2.1.differentiableOn (by norm_num) _ hq)
    exact (hdE.sub hd).div_const wa
  have hContinuous : ContinuousOn dg (Icc (t p.1) p.2) := by
    have hReg (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ (3+1 : ℕ) f D) :
        ContinuousOn (fun y : ℝ => partialV D f (p.1,y)) (Icc (t p.1) p.2) :=
      (Calc.contDiffOn_partialV hSol.2.1 hf).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hLine
    exact ((hReg rE hSolE.2.2.2.1).sub (hReg r hSol.2.2.2.1)).div_const wa
  have hInitial : |g (t p.1)| ≤ B*eps*w^2 := by
    dsimp only [g]
    rw [abs_div,abs_of_pos hwa,div_le_iff₀ hwa]
    refine (hCurve p.1 ⟨hpD.1,hub.trans hbEnd⟩).trans ?_
    have hp3 : w^(3 : ℝ) = w^3 := by exact_mod_cast Real.rpow_natCast w 3
    have hPow := Real.rpow_le_rpow_of_exponent_ge hw hw₁
      (show 2+a ≤ (3 : ℝ) by linarith only [ha₁])
    calc
      B*eps*w^3 = B*eps*w^(3 : ℝ) := by rw [hp3]
      _ ≤ B*eps*w^(2+a) := mul_le_mul_of_nonneg_left hPow (mul_nonneg hB he.le)
      _ = B*eps*w^2*wa := by dsimp only [wa]; rw [Real.rpow_add hw,Real.rpow_two]; ring
  have hSource (y : ℝ) (hy : y ∈ Icc (t p.1) p.2) :
      |dg y| ≤ F*eps*w^((1-beta)+1)*
        ((1+Real.log (1/w))+(1+Real.log (1/|y|))) := by
    let q := (p.1,y)
    have hq : q ∈ D := hLine hy
    let z := |y|
    obtain ⟨_,_,hz,hvw,hULog,hVLog⟩ := hWidth he he₁ hIn hSmall q hq
    have hAe : ae = (1-eps)^2*a := by dsimp [ae,a,NCData.cEps]; ring
    have hChart := rr64c1_commonChartLogBound ((by norm_num : (0 : ℝ) ≤ 7/8).trans ha₀)
      ha₁ he.le (he₁.trans (by norm_num)) hz (show 1 ≤ 2*(n : ℝ) by linarith)
      (hvw.trans hw₁) hVLog
    dsimp only at hChart
    rw [← hAe] at hChart
    obtain ⟨hMu,hz₁,hZLog,hMuBound⟩ := hChart
    let rv := partialV D r q
    let rvE := partialV D rE q
    have hqS : q ∈ S := hPast.2 p hp q hq ⟨le_rfl,hy.2⟩
    obtain ⟨hrv,hrvE,hBound,hLog⟩ := hData q hqS
    have hzUpper : z ≤ W*w^beta := by
      have hNeg := hy.2.trans_lt hyNeg
      have hNegCurve := hY.trans_lt hyNeg
      change |t p.1| ≤ W*w^beta at hCurveWidth
      rw [abs_of_neg hNegCurve] at hCurveWidth
      dsimp only [z]
      rw [abs_of_neg hNeg]
      exact (neg_le_neg hy.1).trans hCurveWidth
    have hBg : rv/wa ≤ R₀*w^((1-beta)+1) := by
      apply (div_le_iff₀ hwa).mpr
      rw [show R₀*w^((1-beta)+1)*wa = R₀*w^(a+2-beta) by
        dsimp only [wa]
        rw [mul_assoc,← Real.rpow_add hw]
        congr 2
        ring]
      have hzPow := Real.rpow_le_rpow hz.le hzUpper hm
      rw [Real.mul_rpow hW.le (Real.rpow_nonneg hw.le _),← Real.rpow_mul hw.le,hBetaPower] at hzPow
      change rv ≤ R*(z^m+w^(a+2)) at hBound
      have hPow : w^(a+2) ≤ w^(a+2-beta) :=
        Real.rpow_le_rpow_of_exponent_ge hw hw₁ (by
          exact sub_le_self _ (mul_nonneg (by linarith : 0 ≤ a₀+2)
            (sub_nonneg.mpr ha₁.le)))
      refine hBound.trans ((mul_le_mul_of_nonneg_left (add_le_add hzPow hPow) hR).trans_eq ?_)
      dsimp only [R₀]
      change R*(W^m*w^(a+2-beta)+w^(a+2-beta)) = _
      ring
    have hPos := div_pos hrv hwa
    have hPosE := div_pos hrvE hwa
    have hSlope : |Real.log (mu y*(rvE/wa))-Real.log (rv/wa)| ≤
        M*eps*(1+Real.log (1/w)) := by
      rw [← mul_div_assoc,Real.log_div (mul_pos hMu hrvE).ne' hwa.ne',
        Real.log_div hrv.ne' hwa.ne', sub_sub_sub_cancel_right]
      exact hLog
    have hAbs := hForcing (rE := 1) he.le (he₁.trans (by norm_num)) hw hw₁ hz hz₁
      hPos hPosE hPos hPosE hMu (zero_lt_one : (0 : ℝ) < 1)
      (hULog.trans (le_max_left _ _)) (hZLog.trans (le_max_right _ _))
      (by simpa only [div_self hPos.ne',div_self hPosE.ne',Real.log_one,sub_self,abs_zero] using
        (show 0 ≤ M*eps*(1+Real.log (1/w)) by
          exact mul_nonneg (mul_nonneg hM he.le) (add_nonneg zero_le_one
            (Real.log_nonneg ((le_div_iff₀ hw).mpr (by simpa using hw₁))))))
      hSlope hMuBound
      (by simpa using mul_nonneg hR₀ he.le)
      (by simpa only [mul_one] using hBg)
    change |(rvE-rv)/wa| ≤ _
    simpa only [div_sub_div_same,mul_one,div_self (by norm_num : (2 : ℝ) ≠ 0),one_mul] using hAbs
  have h := rr64c1_radiusTransport hY hyNeg ⟨hw,hw₁⟩ hBeta (by ring_nf; norm_num) ht
    hW hF.le he.le hCurveWidth hDer hContinuous hInitial hSource
  change |(rE p-r p)/wa| ≤ _ at h
  rw [abs_div,abs_of_pos hwa,div_le_iff₀ hwa] at h
  change |rE p-r p| ≤ C*eps*w^(a+2-theta)
  exact h.trans_eq (by
    change C*eps*w^(2-theta)*wa = _
    dsimp only [wa]
    rw [mul_assoc,← Real.rpow_add hw]
    congr 2
    ring)

end CriticalCollapse.RrChainE
