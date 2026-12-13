module

public import CriticalCollapse.Proofs.RrChainE.FirstStripBootstrapRadiusValue
public import CriticalCollapse.Proofs.RrChainE.FirstStripBootstrapRadiusSlope
public import CriticalCollapse.Proofs.RrChainE.FirstStripBootstrapLocalEnergy

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Geom RiiEps DoubleNull MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.1–2.9).
The outgoing slope and the mixed-radius wave equation propagate the
radius value and incoming slope differences from the matching curve. Both
logarithmic assumptions are only used inside the relative bootstrap past. -/
theorem rr64c1_energyOfLogBootstrapOnPast {n : ℕ} (hn : 4 ≤ n)
    {Λ eta CD Cmu Cp Cu : ℝ} (hΛ : Λ < 0)
    (heta : 0 < eta) (heta₁ : eta ≤ 1) (hCD : 0 ≤ CD) (hCmu : 0 ≤ Cmu) :
    ∃ B₁ > 0, ∃ B₂ > 0, ∀ {R M Bvalue Bslope : ℝ}, 0 ≤ R → 0 ≤ M → 0 ≤ Bvalue → 0 ≤ Bslope →
    ∃ U₀ ∈ Ioc (0 : ℝ) 1, ∀ {uIn eps : ℝ} {O r phi OE rE phiE : ℝ × ℝ → ℝ},
      0 < eps → eps ≤ 1/16 → uIn < sourceConeCutoff eps → |uIn| ≤ U₀ →
      let c := Elem.b0c n
      let a := c^2
      let ae := (NCData.cEps c eps)^2
      let theta := eta/(40*(n : ℝ))
      let D := firstStripSourceDomain n Λ uIn eps
      let mu := fun y : ℝ => ((1-a)/(1-ae))*|y|^(2*(n : ℝ)*(ae-a))
      IsDoubleNullSolution 3 Λ D O r phi →
      IsDoubleNullSolution 3 Λ D OE rE phiE →
      (∀ x ∈ Icc uIn (sourceConeCutoff eps),
        let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
        |rE (x,t x)-r (x,t x)| ≤ Bvalue*eps*|x|^3 ∧
        |partialU D rE (x,t x)-partialU D r (x,t x)| ≤ Bslope*eps*|x|^2) →
      (∀ q ∈ D, 0 < r q ∧ 0 < rE q ∧ 0 ≤ partialV D rE q) →
      ∀ S : Set (ℝ × ℝ), IsBPast D S →
      (∀ q ∈ S,
        let w := |q.1|
        let y := |q.2|
        let ru := partialU D r q
        let rv := partialV D r q
        let rvE := partialV D rE q
        0 < r q ∧ 0 < rE q ∧ 0 < rv ∧ 0 < rvE ∧
        (r q)⁻¹ ≤ R*w^(-1 : ℝ) ∧ (rE q)⁻¹ ≤ R*w^(-1 : ℝ) ∧
        |r q-w/2| ≤ R*w^(a+2) ∧ |ru+1/2| ≤ R*w^2 ∧ |ru| ≤ R ∧
        O q*r q ≤ R*w^(a+1) ∧
        |Real.log (OE q/rvE)-Real.log (O q/rv)| ≤ M*eps*(1+Real.log (1/w)) ∧
        |rv| ≤ R*(y^(2*(n : ℝ)-1)+w^(a+2)) ∧
        |Real.log (mu q.2*rvE)-Real.log rv| ≤ M*eps*(1+Real.log (1/w)) ∧
        |partialV D phi q| ≤ R*(y^((n : ℝ)-1)*w^(-1/2 : ℝ)+w^(a+1)) ∧
        |partialU D phi q| ≤ R*w^(-1 : ℝ)) →
      ∀ p ∈ S,
        let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
        let b := Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) p.2
        let s := Function.invFunOn t (Icc p.1 b)
        let T := (Icc p.1 b ×ˢ Icc (t p.1) (t b)) ∩ {q | t q.1 ≤ q.2}
        let P := fun q => mu q.2*partialV D phiE q-(1-eps)*partialV D phi q
        let Q := fun q => partialU D phiE q-(1-eps)*partialU D phi q
        let J := fun y : ℝ => 2*(n : ℝ)*|y|^(2*(n : ℝ)*a)
        let pe := fun y => partialV D phiE (s y,y)/J y
        let p₀ := fun y => partialV D phi (s y,y)/J y
        let e₁ := 2-(8*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta
        let e₂ := (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta
        let d₁ := a^2+2*a-1-4*theta
        let d₂ := (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-4*theta
        (∀ y ∈ Icc (t p.1) p.2,
          let w := |y|^(2*(n : ℝ))
          |pe y-(1-eps)*p₀ y| ≤ CD*eps*(|s y|^(a+1)*w^(-a)*(|s y|/w)^theta+
            |s y|^((3-a-2*a^2)/2-4*theta)) ∧
          |mu y-1| ≤ Cmu*eps*|s y|^(-theta) ∧
          |pe y| ≤ Cp*w^(-1/2 : ℝ)*|s y|^(-1/2 : ℝ)) →
        (∀ x ∈ Icc p.1 b,
          |Q (x,t x)| ≤ Cu*eps*|x|^(1+(a+1)/2-a*(a+1)-4*theta)) →
        (∫ y in t p.1..t b, (P (p.1,y))^2)+(∫ q in T, (P q)^2/|q.1|) ≤
          (8*B₁)*eps^2*|p.1|^d₁ →
        (∀ q ∈ T,
          (∫ x in q.1..Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) q.2,
            |x|^a*(Q (x,q.2))^2) ≤ (4*B₂)*eps^2*|q.1|^d₂) →
        t b = p.2 ∧
        (∫ y in t p.1..t b, (P (p.1,y))^2)+(∫ q in T, (P q)^2/|q.1|) ≤
          ((8*B₁)/2)*eps^2*|p.1|^d₁ ∧
        (∫ x in p.1..b, |x|^a*(Q (x,t b))^2) ≤ ((4*B₂)/2)*eps^2*|p.1|^d₂ ∧
        (∫ y in t p.1..t b, (P (p.1,y))^2)+(∫ q in T, (P q)^2/|q.1|) ≤
          ((8*B₁)/2)*eps^2*|p.1|^e₁ ∧
        (∫ x in p.1..b, |x|^a*(Q (x,t b))^2) ≤ ((4*B₂)/2)*eps^2*|p.1|^e₂ := by
  obtain ⟨B₁,hB₁,B₂,hB₂,hEnergy⟩ :=
    rr64c1_improveEnergyOnBootstrapPast (Cp := Cp) (Cu := Cu) hn hΛ heta heta₁ hCD hCmu
  refine ⟨B₁,hB₁,B₂,hB₂,?_⟩
  intro R M Bvalue Bslope hR hM hBvalue hBslope
  obtain ⟨V,hV,Uvalue,hUvalue,hValue⟩ :=
    rr64c1_radiusValueOnBootstrapPast hn hΛ heta heta₁ hR hM hBvalue
  let Rvalue := max R V
  have hRV : R ≤ Rvalue := le_max_left _ _
  have hVV : V ≤ Rvalue := le_max_right _ _
  obtain ⟨C,hC,Uradius,hUradius,hRadius⟩ :=
    rr64c1_radiusSlopeOnBootstrapPast hn hΛ heta heta₁ (hR.trans hRV) hM hBslope
  let Rall := max Rvalue C
  have hVA : Rvalue ≤ Rall := le_max_left _ _
  have hRA : R ≤ Rall := hRV.trans hVA
  have hVAll : V ≤ Rall := hVV.trans hVA
  have hCA : C ≤ Rall := le_max_right _ _
  obtain ⟨Uenergy,hUenergy,hImprove⟩ := hEnergy (R := Rall) (hR.trans hRA) hM
  refine ⟨min (min Uvalue Uradius) Uenergy,
    ⟨lt_min (lt_min hUvalue.1 hUradius.1) hUenergy.1,(min_le_right _ _).trans hUenergy.2⟩,?_⟩
  intro uIn eps O r phi OE rE phiE he he₁ hIn hSmall c a ae theta D mu hSol hSolE hCurve hPos S hPast hData
  have hSmallValue : |uIn| ≤ Uvalue := hSmall.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hSmallRadius : |uIn| ≤ Uradius := hSmall.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hDiff := hValue he he₁ hIn hSmallValue hSol hSolE (fun x hx => (hCurve x hx).1) S hPast
    (fun q hq => by
      obtain ⟨_,_,hrv,hrvE,_,_,_,_,_,_,_,hRv,hSlope,_,_⟩ := hData q hq
      exact ⟨hrv,hrvE,(le_abs_self _).trans hRv,hSlope⟩)
  have hRu := hRadius he he₁ hIn hSmallRadius hSol hSolE (fun x hx => (hCurve x hx).2) S hPast
    (fun q hq => by
      obtain ⟨hr,_,hrv,hrvE,hInv,_,_,_,_,hBg,hLapse,_,hSlope,_,_⟩ := hData q hq
      exact ⟨hr,hrv,hrvE,hInv.trans (by gcongr),
        (hDiff q hq).trans (by gcongr),hBg.trans (by gcongr),hLapse,hSlope⟩)
  refine hImprove he he₁ hIn (hSmall.trans (min_le_right _ _)) hSol hSolE hPos S hPast (fun q hq => ?_)
  obtain ⟨hr,hrE,hrv,hrvE,hInv,hInvE,hApprox,hRuApprox,hRuSize,_,_,hRv,hSlope,hPhiV,hPhiU⟩ :=
    hData q hq
  have hRadiusDiff := hDiff q hq
  have hRuDiff := hRu q hq
  exact ⟨hr,hrE,hrv,hrvE,hInv.trans (by gcongr),hInvE.trans (by gcongr),
    hApprox.trans (by gcongr),hRuApprox.trans (by gcongr),hRuSize.trans hRA,
    hRadiusDiff.trans (by gcongr),hRuDiff.trans (by gcongr),hRv.trans (by gcongr),hSlope,
    hPhiV.trans (by gcongr),hPhiU.trans (by gcongr)⟩

end CriticalCollapse.RrChainE
