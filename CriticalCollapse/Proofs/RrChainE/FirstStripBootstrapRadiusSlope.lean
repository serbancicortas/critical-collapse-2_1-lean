module

public import CriticalCollapse.Proofs.RrChainE.FirstStripMixedRadiusForcing
public import CriticalCollapse.Proofs.RrChainE.FirstStripRadiusTransport
public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergyDomain
public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangleRestriction
public import CriticalCollapse.Proofs.RrChainE.FirstStripPointwiseWidth
public import CriticalCollapse.Proofs.Geom.BPast

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Geom RiiEps DoubleNull

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2–2.3).
On the relative bootstrap past the logarithmic bootstrap controls the
mixed-radius source term. The incoming radius derivative then obeys
the claimed power estimate using its value on the matching curve. -/
theorem rr64c1_radiusSlopeOnBootstrapPast {n : ℕ} (hn : 4 ≤ n) {Λ eta R M B : ℝ}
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
      (∀ x ∈ Icc uIn (sourceConeCutoff eps),
        |partialU D rE (x,t x)-partialU D r (x,t x)| ≤ B*eps*|x|^2) →
      ∀ S : Set (ℝ × ℝ), IsBPast D S →
      (∀ q ∈ S,
        let w := |q.1|
        let rv := partialV D r q
        let rvE := partialV D rE q
        0 < r q ∧ 0 < rv ∧ 0 < rvE ∧
        (r q)⁻¹ ≤ R*w^(-1 : ℝ) ∧ |rE q-r q| ≤ R*eps*w^(a+2-theta) ∧
        O q*r q ≤ R*w^(a+1) ∧
        |Real.log (OE q/rvE)-Real.log (O q/rv)| ≤ M*eps*(1+Real.log (1/w)) ∧
        |Real.log (mu q.2*rvE)-Real.log rv| ≤ M*eps*(1+Real.log (1/w))) →
      ∀ p ∈ S, |partialU D rE p-partialU D r p| ≤ C*eps*|p.1|^(2-theta) := by
  let a₀ := (Elem.b0c n)^2
  let theta₀ := eta/(40*(n : ℝ))
  let K := 2*a₀/(1-a₀)
  let R₀ := max R (R^2)
  have ha₀ : 0 ≤ a₀ := sq_nonneg _
  have ha₁ : a₀ < 1 := (Elem.b0Par_c_sq_mem n hn).1.2
  have hK : 0 ≤ K := div_nonneg (by positivity) (sub_nonneg.mpr ha₁.le)
  have hR₀ : 0 ≤ R₀ := hR.trans (le_max_left _ _)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ht₁ : theta₀ ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨L,hL,U₀,hU₀,hWidth⟩ := rr64c1_physicalBulkWidth hn hΛ
  obtain ⟨F,hF,hForcing⟩ := rr64c1_mixedRadiusForcing (a := a₀) (Λ := Λ)
    (J := max (Real.log 2) L) (K := K*(2*(n : ℝ))) hR₀ hM (by positivity)
  let beta := (a₀+2)*(1-a₀)
  have ha₈ : 7/8 ≤ a₀ := (Elem.b0Par_c_sq_mem n hn).1.1
  have hBeta : beta ≤ 1 := by
    dsimp only [beta]
    have h := mul_le_mul (show a₀+2 ≤ 3 by linarith) (show 1-a₀ ≤ 1/8 by linarith)
      (sub_nonneg.mpr ha₁.le) (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h]
  have hMargin : 1 ≤ a₀+beta := by
    dsimp only [beta]
    nlinarith only [mul_nonneg (show 0 ≤ 1-a₀ by linarith) (show 0 ≤ 1+a₀ by linarith)]
  have ht : theta₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by dsimp [theta₀]; positivity, ?_⟩
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨W,hW,k,hk,hCurves⟩ := rr64c1_triangleCurveWidths hn hΛ
  let C := B+F/theta₀*(W+W^(1-theta₀)/(1-theta₀))
  have hC : 0 < C := by
    dsimp only [C]
    have ht₀ := ht.1
    have htGap := sub_pos.mpr ht.2
    positivity
  refine ⟨C,hC,U₀,hU₀,?_⟩
  intro uIn eps O r phi OE rE phiE he he₁ hIn hSmall c a ae theta D t mu hSol hSolE hCurve S hPast hData
  have hForce (q : ℝ × ℝ) (hqS : q ∈ S) :
      |(Λ/2)*(OE q*rE q-O q*r q)| ≤ F*eps*|q.1|^(a+1)*
        ((1+Real.log (1/|q.1|))+(1+Real.log (1/|q.2|))) := by
    have hq := hPast.1 hqS
    let w := |q.1|
    let y := |q.2|
    obtain ⟨hw,hw₁,hy,hvw,hULog,hVLog⟩ := hWidth he he₁ hIn hSmall q hq
    have hAe : ae = (1-eps)^2*a := by dsimp [ae,a,NCData.cEps]; ring
    have hChart := rr64c1_commonChartLogBound ha₀ ha₁ he.le (he₁.trans (by norm_num))
      hy (show 1 ≤ 2*(n : ℝ) by linarith) (hvw.trans hw₁) hVLog
    dsimp only at hChart
    rw [← hAe] at hChart
    obtain ⟨hMu,hy₁,hYLog,hMuBound⟩ := hChart
    obtain ⟨hr,hrv,hrvE,hInv,hDiff,hBg,hLapse,hSlope⟩ := hData q hqS
    have hRel : |rE q/r q-1| ≤ R₀*eps := by
      have hEq : rE q/r q-1 = (rE q-r q)*(r q)⁻¹ := by
        field_simp [hr.ne']
      rw [hEq,abs_mul,abs_of_pos (inv_pos.mpr hr)]
      calc
        _ ≤ (R*eps*w^(a+2-theta))*(R*w^(-1 : ℝ)) :=
          mul_le_mul hDiff hInv (inv_nonneg.mpr hr.le) (by positivity)
        _ = (R^2*eps)*w^(a+1-theta) := by
          rw [show (a+1-theta) = (a+2-theta)+(-1) by ring,Real.rpow_add hw]
          ring
        _ ≤ R^2*eps := by
          have hp := Real.rpow_le_one hw.le hw₁
            (show 0 ≤ a+1-theta by linarith only [ha₀,ht₁])
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ R^2*eps)
        _ ≤ R₀*eps := mul_le_mul_of_nonneg_right (le_max_right _ _) he.le
    exact hForcing he.le (he₁.trans (by norm_num)) hw hw₁ hy hy₁
      (hSol.2.2.2.2.2.1 q hq) (hSolE.2.2.2.2.2.1 q hq) hrv hrvE hMu hr
      (hULog.trans (le_max_left _ _)) (hYLog.trans (le_max_right _ _))
      hLapse hSlope hMuBound hRel (hBg.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hw.le _)))

  intro p hp
  have hpD := hPast.1 hp
  obtain ⟨hw,hw₁,_,_,_,_⟩ := hWidth he he₁ hIn hSmall p hpD
  have heLt : eps < 1 := he₁.trans_lt (by norm_num)
  let b := Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) p.2
  obtain ⟨hub,hbEnd,hAt,hSub,hClosure,_⟩ := rr64c1_energyDomain hn hΛ he heLt hIn p hpD
  change p.1 ≤ b at hub
  change b ≤ sourceConeCutoff eps at hbEnd
  change t b = p.2 at hAt
  have hbNeg := hbEnd.trans_lt (Elem.uEps_neg he)
  have hpNeg := hub.trans_lt hbNeg
  have hpLo : -1 ≤ p.1 := by rw [abs_of_neg hpNeg] at hw₁; linarith
  have hcE : NCData.cEps c eps ≠ 0 :=
    mul_ne_zero (sub_pos.mpr heLt).ne' (Elem.b0Par_c_pos n hn).ne'
  obtain ⟨_,_,hEnds,_,_,hNegative,_,_⟩ :=
    rr64c1_matchingGeometry (n := n) hΛ hcE (by omega) hub hbNeg
  have hyNeg : p.2 < 0 := hAt ▸ hNegative (right_mem_Icc.mpr hEnds)
  have hY : t p.1 ≤ p.2 := hAt ▸ hEnds
  have hLine (y : ℝ) (hy : y ∈ Icc (t p.1) p.2) :
      (p.1,y) ∈ (Icc p.1 b ×ˢ Icc (t p.1) (t b)) ∩ {q | t q.1 ≤ q.2} :=
    ⟨⟨left_mem_Icc.mpr hub,hAt ▸ hy⟩,hy.1⟩
  exact rr64c1_radiusTransportOnSlice (d := a) (beta := beta)
    hSol hSolE hY hyNeg ⟨hw,hw₁⟩ hBeta hMargin ht hW hF.le he.le
    (hCurves he he₁ hpLo hub hbEnd).1
    (fun y hy => hSub (hLine y hy)) (fun y hy => hClosure (hLine y hy))
    (hCurve p.1 ⟨hpD.1,hub.trans hbEnd⟩)
    (fun y hy => hForce (p.1,y) (hPast.2 p hp _ (hSub (hLine y hy)) ⟨le_rfl,hy.2⟩))

end CriticalCollapse.RrChainE
