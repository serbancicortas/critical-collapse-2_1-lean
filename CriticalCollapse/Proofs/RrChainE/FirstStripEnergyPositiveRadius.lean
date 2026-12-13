module

public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergyWithLandedBackground
public import CriticalCollapse.Proofs.RrChainE.FirstStripPositiveRadius

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set B0 Elem NCData RiiEps MiscBGB MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.1–2.9).
The physical energy improvement with the perturbed reciprocal radius
derived from the matching radius and positive outgoing derivative. -/
theorem rr64c1_energyOfPositiveOutgoingRadius {n : ℕ} (hn : 4 ≤ n)
    {Λ eta C Cδ : ℝ} (hΛ : Λ < 0)
    (heta : 0 < eta) (heta₁ : eta ≤ 1) (hC : 0 ≤ C) (hCδ : 0 ≤ Cδ) :
    ∃ B₁ > 0, ∃ B₂ > 0, ∀ {M : ℝ}, 0 ≤ M →
    ∃ U ∈ Ioc (0 : ℝ) 1, ∃ E > 0, ∀ {uIn eps : ℝ} {OIE OE rE phiE : ℝ × ℝ → ℝ},
      0 < eps → eps ≤ E → eps < eps1 uIn → uIn < sourceConeCutoff eps → |uIn| ≤ U →
      let c := b0c n
      let a := c^2
      let ae := (cEps c eps)^2
      let theta := eta/(40*(n : ℝ))
      let d := 1+(a+1)/2-a*(a+1)
      let v := vCurveEps c Λ eps
      let I := regionIEps uIn (uEps eps) c Λ eps
      let T := {p : ℝ × ℝ | p.1 ∈ Icc uIn (uEps eps) ∧
        v p.1 ≤ p.2 ∧ p.2 ≤ v (uEps eps)}
      let D := firstStripSourceDomain n Λ uIn eps
      let F := fun p : ℝ × ℝ => (p.1,b0vOfV n p.2)
      let r := bgSourceRadius hn hΛ uIn
      let phi := bgSourceScalar hn hΛ uIn
      let O := bgCommonLapse hn hΛ uIn
      let mu := fun y : ℝ => ((1-a)/(1-ae))*|y|^(2*(n : ℝ)*(ae-a))
      IsDoubleNullSolution 3 Λ I OIE rE phiE →
      DifferentiableOn ℝ rE (I ∪ T) → DifferentiableOn ℝ phiE (I ∪ T) →
      IsDoubleNullSolution 3 Λ D OE (rE ∘ F) (phiE ∘ F) →
      (∀ p ∈ I,
        |RiEps.radiusDifference r rE p| ≤ Cδ*eps*(r p)^2*|p.1| ∧
        |partialU I (RiEps.radiusDifference r rE) p| ≤ Cδ*eps*r p*|p.1|) →
      (∀ x ∈ Icc uIn (uEps eps),
        let q := (x,v x)
        let f := RiEps.scalarDifference phi phiE eps
        |partialU I f q| ≤ C*eps*|x|^(d-4*theta) ∧
        |partialV I f q| ≤ C*eps*(|x|^(a+1)*|v x|^(-a)*|x/v x|^theta+
          |x|^(d-4*theta))) →
      (∀ q ∈ D,
        let w := |q.1|
        let rv := partialV D (r ∘ F) q
        let rvE := partialV D (rE ∘ F) q
        0 < rvE ∧
        |Real.log (OE q/rvE)-Real.log (O q/rv)| ≤ M*eps*(1+Real.log (1/w)) ∧
        |Real.log (mu q.2*rvE)-Real.log rv| ≤ M*eps*(1+Real.log (1/w))) →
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
  obtain ⟨B₁,hB₁,B₂,hB₂,HE⟩ := rr64c1_energyWithLandedBackground hn hΛ heta heta₁ hC hCδ
  obtain ⟨UB,hUB,EB,hEB,hEB16,_,_,HB⟩ := rr64c1_landedEnergyBackground hn hΛ
  obtain ⟨UT,hUT,HT⟩ := rr64c1_regionIRadiusTraces hn hΛ
  have hCoef : 0 ≤ Cδ*(1:ℝ)^2 := by positivity
  obtain ⟨EP,hEP,HP⟩ := rr64c1_positiveRadiusOfMatching (n := n) (Λ := Λ) hCoef
  refine ⟨B₁,hB₁,B₂,hB₂,?_⟩
  intro M hM
  obtain ⟨UE,hUE,EE,hEE,run⟩ := HE (R := 6) (by norm_num) hM
  let U := min UE (min UB UT)
  let E := min EE (min EB EP)
  have hUE' : U ≤ UE := min_le_left _ _
  have hUB' : U ≤ UB := (min_le_right _ _).trans (min_le_left _ _)
  have hUT' : U ≤ UT := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨U,⟨lt_min hUE.1 (lt_min hUB hUT),hUE'.trans hUE.2⟩,
    E,lt_min hEE (lt_min hEB hEP),?_⟩
  intro uIn eps OIE OE rE phiE he heE heRange hIn hSmall
    c a ae theta d v I T D F r phi O mu hSolI hDrE hDphiE hSolE hRI hTrace hBoot
  have heB := heE.trans ((min_le_right EE _).trans (min_le_left EB EP))
  have heP := heE.trans ((min_le_right EE _).trans (min_le_right EB EP))
  have hNeg := hIn.trans (uEps_neg he)
  have hu {U' : ℝ} (hU' : U ≤ U') : uIn ∈ Ico (-U') 0 := by
    refine ⟨?_,hNeg⟩
    have h := hSmall.trans hU'
    rwa [abs_of_neg hNeg,neg_le] at h
  obtain ⟨_,hBackground,hValue,hDr,_,_⟩ :=
    HB uIn eps (hu hUB') he heB hSolE.2.1 hSolI.2.1
  have hRegionI p (hp : p ∈ I) :
      |r p| ≤ (1:ℝ)*|p.1| ∧
        |RiEps.radiusDifference r rE p| ≤ Cδ*eps*(r p)^2*|p.1| ∧
        |partialU I (RiEps.radiusDifference r rE) p| ≤ Cδ*eps*r p*|p.1| :=
    ⟨by simpa only [one_mul] using hValue p hp,(hRI p hp).1,(hRI p hp).2⟩
  have hMatch := HT (Cr := 1) (Cδ := Cδ) (by norm_num) hCδ (hu hUT') he
    (heB.trans hEB16) heRange hDr hDrE hRegionI
  have hPositive := HP he heP hIn (hSmall.trans (hUE'.trans hUE.2))
    (hSolE.2.2.2.1.differentiableOn (by norm_num))
    (fun p hp => (hBoot p hp).1) (fun p hp => (hBackground p hp).1)
    (fun x hx => (hMatch x hx).1)
  apply run he (heE.trans (min_le_left _ _)) heRange hIn (hSmall.trans hUE')
    hSolI hDrE hDphiE hSolE hRI hTrace
  intro p hp
  exact ⟨(hPositive p hp).2.1,(hBoot p hp).1,(hPositive p hp).2.2,
    (hBoot p hp).2.1,(hBoot p hp).2.2⟩

end CriticalCollapse.RrChainE
