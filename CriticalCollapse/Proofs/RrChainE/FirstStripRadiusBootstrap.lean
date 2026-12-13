module

public import CriticalCollapse.Proofs.RrChainE.FirstStripMixedRadiusForcing
public import CriticalCollapse.Proofs.RrChainE.FirstStripPhysicalRadius
public import CriticalCollapse.Proofs.RrChainE.FirstStripPointwiseWidth

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set RiiEps DoubleNull

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2–2.3).
On the actual first strip the logarithmic bootstrap controls the
mixed-radius source term. The incoming radius derivative then obeys
the claimed power estimate using its value on the matching curve. -/
theorem rr64c1_physicalRadiusOfLogBootstrap {n : ℕ} (hn : 4 ≤ n) {Λ eta R M B : ℝ}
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
      (∀ q ∈ D,
        let w := |q.1|
        let rv := partialV D r q
        let rvE := partialV D rE q
        0 < r q ∧ 0 < rv ∧ 0 < rvE ∧
        (r q)⁻¹ ≤ R*w^(-1 : ℝ) ∧ |rE q-r q| ≤ R*eps*w^(a+2-theta) ∧
        O q*r q ≤ R*w^(a+1) ∧
        |Real.log (OE q/rvE)-Real.log (O q/rv)| ≤ M*eps*(1+Real.log (1/w)) ∧
        |Real.log (mu q.2*rvE)-Real.log rv| ≤ M*eps*(1+Real.log (1/w))) →
      ∀ p ∈ D, |partialU D rE p-partialU D r p| ≤ C*eps*|p.1|^(2-theta) := by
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
  obtain ⟨C,hC,hTransport⟩ := rr64c1_physicalRadiusTransport hn hΛ heta heta₁ hF.le hB
  refine ⟨C,hC,U₀,hU₀,?_⟩
  intro uIn eps O r phi OE rE phiE he he₁ hIn hSmall c a ae theta D t mu hSol hSolE hCurve hData
  refine hTransport he he₁ hIn (hSmall.trans hU₀.2) hSol hSolE hCurve ?_
  intro q hq
  let w := |q.1|
  let y := |q.2|
  obtain ⟨hw,hw₁,hy,hvw,hULog,hVLog⟩ := hWidth he he₁ hIn hSmall q hq
  have hAe : ae = (1-eps)^2*a := by dsimp [ae,a,NCData.cEps]; ring
  have hChart := rr64c1_commonChartLogBound ha₀ ha₁ he.le (he₁.trans (by norm_num))
    hy (show 1 ≤ 2*(n : ℝ) by linarith) (hvw.trans hw₁) hVLog
  dsimp only at hChart
  rw [← hAe] at hChart
  obtain ⟨hMu,hy₁,hYLog,hMuBound⟩ := hChart
  obtain ⟨hr,hrv,hrvE,hInv,hDiff,hBg,hLapse,hSlope⟩ := hData q hq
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

end CriticalCollapse.RrChainE
