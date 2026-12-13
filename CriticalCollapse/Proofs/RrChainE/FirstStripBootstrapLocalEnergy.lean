module

public import CriticalCollapse.Proofs.RrChainE.FirstStripPhysicalBulk
public import CriticalCollapse.Proofs.RrChainE.FirstStripPhysicalCurveWeights
public import CriticalCollapse.Proofs.RrChainE.FirstStripPhysicalImprovement
public import CriticalCollapse.Proofs.RrChainE.FirstStripBootstrapPast

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Geom RiiEps DoubleNull MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.1–2.9).
The first-strip energy improvement needs the quantitative bulk bounds only on
the relative bootstrap past. The flux constants precede the bulk coefficient
and cone cutoff, and the derivatives are taken on the physical strip. -/
theorem rr64c1_improveEnergyOnBootstrapPast {n : ℕ} (hn : 4 ≤ n)
    {Λ eta CD Cmu Cp Cu : ℝ} (hΛ : Λ < 0)
    (heta : 0 < eta) (heta₁ : eta ≤ 1) (hCD : 0 ≤ CD) (hCmu : 0 ≤ Cmu) :
    ∃ B₁ > 0, ∃ B₂ > 0, ∀ {R M : ℝ}, 0 ≤ R → 0 ≤ M →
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
      (∀ q ∈ D, 0 < r q ∧ 0 < rE q ∧ 0 ≤ partialV D rE q) →
      ∀ S : Set (ℝ × ℝ), IsBPast D S →
      (∀ q ∈ S,
        let w := |q.1|
        let y := |q.2|
        let ru := partialU D r q
        let ruE := partialU D rE q
        let rv := partialV D r q
        let rvE := partialV D rE q
        0 < r q ∧ 0 < rE q ∧ 0 < rv ∧ 0 < rvE ∧
        (r q)⁻¹ ≤ R*w^(-1 : ℝ) ∧ (rE q)⁻¹ ≤ R*w^(-1 : ℝ) ∧
        |r q-w/2| ≤ R*w^(a+2) ∧ |ru+1/2| ≤ R*w^2 ∧ |ru| ≤ R ∧
        |rE q-r q| ≤ R*eps*w^(a+2-theta) ∧ |ruE-ru| ≤ R*eps*w^(2-theta) ∧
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
  obtain ⟨Ucurve,hUcurve,B₁,hB₁,B₂,hB₂,hCurve⟩ :=
    rr64c1_physicalCurveFluxes (Cp := Cp) (Cu := Cu) hn hΛ heta heta₁ hCD hCmu
  refine ⟨B₁,hB₁,B₂,hB₂,?_⟩
  intro R M hR hM
  obtain ⟨L,hL,Ubulk,hUbulk,hBulk⟩ := rr64c1_physicalBulkOfRadiusBounds hn hΛ heta heta₁ hR hM
  obtain ⟨Uenergy,hUenergy,hEnergy⟩ :=
    rr64c1_improvePhysicalTriangle hn hΛ heta heta₁ hB₁ hB₂ hL.le
  let U₀ := min (min Ucurve Ubulk) Uenergy
  refine ⟨U₀,⟨lt_min (lt_min hUcurve.1 hUbulk.1) hUenergy.1,
    (min_le_right _ _).trans hUenergy.2⟩,?_⟩
  intro uIn eps O r phi OE rE phiE he he₁ hIn hSmall c a ae theta D mu
    hSol hSolE hPos S hPast hRadius p hp t b s T P Q J pe p₀ e₁ e₂ d₁ d₂ hOut hInc hBootP hBootQ
  have hcd := hSmall.trans (min_le_left _ _)
  have hSmallCurve := hcd.trans (min_le_left _ _)
  have hSmallBulk := hcd.trans (min_le_right _ _)
  have hSmallEnergy := hSmall.trans (min_le_right _ _)
  have heLt : eps < 1 := he₁.trans_lt (by norm_num)
  have hpD := hPast.1 hp
  obtain ⟨_,_,hAt,hSub,_,_⟩ := rr64c1_energyDomain hn hΛ he heLt hIn p hpD
  change t b = p.2 at hAt
  have hTriangle : T = D ∩ bCone p := rr64c1_triangleEqRelativePast hn hΛ he heLt hIn p hpD
  have hLocal : T ⊆ S := by
    intro q hq
    rw [hTriangle] at hq
    exact hPast.2 p hp q hq.1 hq.2
  have hBulkAt (q : ℝ × ℝ) (hq : q ∈ T) :=
    let hm := hSub hq
    let ⟨hr,hrE,hrv,hrvE,hrInv,hrEInv,hrw,hruw,hru,hrDiff,hruDiff,hV,hLog,hPhiV,hPhiU⟩ :=
      hRadius q (hLocal hq)
    hBulk he he₁ hIn hSmallBulk q hm hr hrE hrv hrvE hrInv hrEInv
      hrw hruw hru hrDiff hruDiff hV hLog hPhiV hPhiU
  obtain ⟨hFluxP,hFluxQ⟩ := hCurve he he₁ hIn hSmallCurve hSol hSolE p hpD hOut hInc
  change (∫ y in t p.1..p.2, (P (s y,y))^2) ≤ B₁*eps^2*|p.1|^d₁ at hFluxP
  rw [← hAt] at hFluxP
  exact hEnergy he he₁ hIn hSmallEnergy hSol hSolE hPos p hpD
    (fun q hq => (hBulkAt q hq).1) (fun q hq => (hBulkAt q hq).2)
    hFluxP hFluxQ hBootP hBootQ

end CriticalCollapse.RrChainE
