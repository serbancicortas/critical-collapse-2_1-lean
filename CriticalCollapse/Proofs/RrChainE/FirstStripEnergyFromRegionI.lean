module

public import CriticalCollapse.Proofs.RrChainE.FirstStripRadiusAndEnergy
public import CriticalCollapse.Proofs.RrChainE.FirstStripRegionIRadiusTraces
public import CriticalCollapse.Proofs.RrChainE.FirstStripRegionITraceBounds
public import CriticalCollapse.Proofs.RrChainE.FirstStripPhysicalChartTrace
public import CriticalCollapse.Proofs.RrChainE.FirstStripBackgroundScalarTrace

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set B0 Elem NCData RiiEps DoubleNull MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2, 2.6–2.9).
On the full physical first strip, the energy improvement uses radius and scalar
estimates stated in the original Region I coordinates. The prescribed curve
supplies the chart correction and converts the background slope and the
scalar difference into the absolute perturbed slope estimate. -/
theorem rr64c1_energyFromRegionITraces {n : ℕ} (hn : 4 ≤ n)
    {Λ eta C Cbg Cr Cδ : ℝ} (hΛ : Λ < 0)
    (heta : 0 < eta) (heta₁ : eta ≤ 1) (hC : 0 ≤ C) (hCr : 0 ≤ Cr) (hCδ : 0 ≤ Cδ) :
    ∃ B₁ > 0, ∃ B₂ > 0, ∀ {R M : ℝ}, 0 ≤ R → 0 ≤ M →
    ∃ U₀ ∈ Ioc (0 : ℝ) 1, ∀ {uIn eps : ℝ} {O r phi OE rE phiE : ℝ × ℝ → ℝ},
      0 < eps → eps ≤ 1/16 → eps < eps1 uIn → uIn < sourceConeCutoff eps → |uIn| ≤ U₀ →
      let c := b0c n
      let a := c^2
      let ae := (cEps c eps)^2
      let theta := eta/(40*(n : ℝ))
      let d := 1+(a+1)/2-a*(a+1)
      let v := vCurveEps c Λ eps
      let I := regionIEps uIn (uEps eps) c Λ eps
      let T₀ := {p : ℝ × ℝ | p.1 ∈ Icc uIn (uEps eps) ∧
        v p.1 ≤ p.2 ∧ p.2 ≤ v (uEps eps)}
      let D := firstStripSourceDomain n Λ uIn eps
      let F := fun p : ℝ × ℝ => (p.1,b0vOfV n p.2)
      let mu := fun y : ℝ => ((1-a)/(1-ae))*|y|^(2*(n : ℝ)*(ae-a))
      DifferentiableOn ℝ r (I ∪ T₀) → DifferentiableOn ℝ rE (I ∪ T₀) →
      DifferentiableOn ℝ phi (I ∪ T₀) → DifferentiableOn ℝ phiE (I ∪ T₀) →
      IsDoubleNullSolution 3 Λ D O (r ∘ F) (phi ∘ F) →
      IsDoubleNullSolution 3 Λ D OE (rE ∘ F) (phiE ∘ F) →
      (∀ p ∈ I, |r p| ≤ Cr*|p.1| ∧
        |RiEps.radiusDifference r rE p| ≤ Cδ*eps*(r p)^2*|p.1| ∧
        |partialU I (RiEps.radiusDifference r rE) p| ≤ Cδ*eps*r p*|p.1|) →
      (∀ x ∈ Icc uIn (uEps eps),
        let q := (x,v x)
        let f := RiEps.scalarDifference phi phiE eps
        |partialU I f q| ≤ C*eps*|x|^(d-4*theta) ∧
        |partialV I f q| ≤ C*eps*(|x|^(a+1)*|v x|^(-a)*|x/v x|^theta+
          |x|^(d-4*theta)) ∧
        |partialV I phi q| ≤ Cbg*|v x|^(-1/2 : ℝ)*|x|^(-1/2 : ℝ)) →
      (∀ q ∈ D,
        let w := |q.1|
        let y := |q.2|
        let ru := partialU D (r ∘ F) q
        let rv := partialV D (r ∘ F) q
        let rvE := partialV D (rE ∘ F) q
        0 < (r ∘ F) q ∧ 0 < (rE ∘ F) q ∧ 0 < rv ∧ 0 < rvE ∧
        ((r ∘ F) q)⁻¹ ≤ R*w^(-1 : ℝ) ∧ ((rE ∘ F) q)⁻¹ ≤ R*w^(-1 : ℝ) ∧
        |(r ∘ F) q-w/2| ≤ R*w^(a+2) ∧ |ru+1/2| ≤ R*w^2 ∧ |ru| ≤ R ∧
        O q*(r ∘ F) q ≤ R*w^(a+1) ∧
        |Real.log (OE q/rvE)-Real.log (O q/rv)| ≤ M*eps*(1+Real.log (1/w)) ∧
        |rv| ≤ R*(y^(2*(n : ℝ)-1)+w^(a+2)) ∧
        |Real.log (mu q.2*rvE)-Real.log rv| ≤ M*eps*(1+Real.log (1/w)) ∧
        |partialV D (phi ∘ F) q| ≤ R*(y^((n : ℝ)-1)*w^(-1/2 : ℝ)+w^(a+1)) ∧
        |partialU D (phi ∘ F) q| ≤ R*w^(-1 : ℝ)) →
      ∀ p ∈ D,
        let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
        let b := Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) p.2
        let T := (Icc p.1 b ×ˢ Icc (t p.1) (t b)) ∩ {q | t q.1 ≤ q.2}
        let P := fun q => mu q.2*partialV D (phiE ∘ F) q-(1-eps)*partialV D (phi ∘ F) q
        let Q := fun q => partialU D (phiE ∘ F) q-(1-eps)*partialU D (phi ∘ F) q
        let e₁ := 2-(8*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta
        let e₂ := (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta
        let d₁ := a^2+2*a-1-4*theta
        let d₂ := (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-4*theta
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
        (∫ x in p.1..b, |x|^a*(Q (x,t b))^2) ≤ ((4*B₂)/2)*eps^2*|p.1|^e₂ ∧
        (∫ y in t p.1..t b, (P (p.1,y))^2)+(∫ q in T, (P q)^2/|q.1|) ≤
          ((8*B₁)/2)*eps^2*|p.1|^(2-(8*(n : ℝ)-1)/(2*(n : ℝ)^2)-2*eta) := by
  obtain ⟨UC,hUC,Cmu,hCmu,hChart⟩ := rr64c1_physicalChartTrace hn hΛ heta heta₁
  obtain ⟨Us,hs,hScalar⟩ := rr64c1_regionITraceBounds (eta := eta) hn hΛ
  obtain ⟨Ua,haU,Cphi,hAbsTrace⟩ :=
    rr64c1_backgroundToPerturbedScalarTrace (Cbg := Cbg) hn hΛ heta heta₁ hC
  obtain ⟨Ur,hr,hRadius⟩ := rr64c1_regionIRadiusTraces hn hΛ
  obtain ⟨B₁,hB₁,B₂,hB₂,hEnergy⟩ :=
    rr64c1_energyOfRadiusLogBootstrap (CD := C) (Cp := Cphi) (Cu := C)
      hn hΛ heta heta₁ hC hCmu.le
  refine ⟨B₁,hB₁,B₂,hB₂,?_⟩
  intro R M hR hM
  obtain ⟨UE,hUE,hImprove⟩ := hEnergy hR hM
    (show 0 ≤ Cδ*Cr^2 by positivity) (mul_nonneg hCδ hCr)
  let U := min (min UC UE) (min Us (min Ur Ua))
  have hUC' : U ≤ UC := (min_le_left _ _).trans (min_le_left _ _)
  have hUE' : U ≤ UE := (min_le_left _ _).trans (min_le_right _ _)
  have hUs' : U ≤ Us := (min_le_right _ _).trans (min_le_left _ _)
  have hUr' : U ≤ Ur := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUa' : U ≤ Ua := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨U,⟨lt_min (lt_min hUC.1 hUE.1) (lt_min hs (lt_min hr haU.1)),
    hUE'.trans hUE.2⟩,?_⟩
  intro uIn eps O r phi OE rE phiE he he₁ heRange hIn hSmall
    c a ae theta d v I T₀ D F mu hDr hDrE hDf hDfE hSol hSolE hRI hTrace hData p hp
    t b T P Q e₁ e₂ d₁ d₂ hBoot₁ hBoot₂
  have huNeg := hIn.trans (uEps_neg he)
  have hu {V : ℝ} (hV : U ≤ V) : uIn ∈ Ico (-V) 0 := by
    refine ⟨?_,huNeg⟩
    have h : |uIn| ≤ V := hSmall.trans hV
    rwa [abs_of_neg huNeg, neg_le] at h
  have hRad := hRadius hCr hCδ (hu hUr') he he₁ heRange hDr hDrE hRI
  have hAbsolute := hAbsTrace (hu hUa') he he₁ heRange hDf hDfE
  have hSc := hScalar (hu hUs') he he₁ heRange hIn hDf hDfE (fun x hx => by
    obtain ⟨hUTrace,hVTrace,hBgTrace⟩ := hTrace x hx
    exact ⟨hUTrace,hVTrace,hAbsolute x hx hBgTrace hVTrace⟩) p hp
  have hMu := hChart he he₁ hIn (hSmall.trans hUC') p hp
  obtain ⟨hAt,hB₁',hB₂',hStrong,hPrinted₂⟩ := hImprove he he₁ hIn (hSmall.trans hUE')
    hSol hSolE hRad hData p hp
    (fun y hy => ⟨(hSc.1 y hy).1,(hMu y hy).1,(hSc.1 y hy).2⟩) hSc.2 hBoot₁ hBoot₂
  have heLt : eps < 1 := he₁.trans_lt (by norm_num)
  obtain ⟨hpb,hbEnd,_,_,_,_⟩ := rr64c1_energyDomain hn hΛ he heLt hIn p hp
  have hpNeg := hpb.trans_lt (hbEnd.trans_lt (uEps_neg he))
  have hpLo : uIn ≤ p.1 := hp.1
  have hpOne : |p.1| ≤ 1 := by
    calc
      |p.1| ≤ |uIn| := by rw [abs_of_neg hpNeg,abs_of_neg huNeg]; exact neg_le_neg hpLo
      _ ≤ 1 := hSmall.trans (hUE'.trans hUE.2)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hNum : 0 ≤ 8*(n:ℝ)-1 := by linarith only [hnR]
  have hDen : (8*(n:ℝ)-1)/(2*(n:ℝ)^2) = 2*((8*(n:ℝ)-1)/(4*(n:ℝ)^2)) := by
    have hn₀ : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hExp : 2-(8*(n:ℝ)-1)/(2*(n:ℝ)^2)-2*eta ≤ e₁ := by
    dsimp only [e₁]
    rw [hDen]
    linarith only [div_nonneg hNum (show 0 ≤ 4*(n:ℝ)^2 by positivity)]
  exact ⟨hAt,hB₁',hB₂',hStrong,hPrinted₂,hStrong.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
      (abs_pos.mpr hpNeg.ne) hpOne hExp) (by positivity))⟩

end CriticalCollapse.RrChainE
