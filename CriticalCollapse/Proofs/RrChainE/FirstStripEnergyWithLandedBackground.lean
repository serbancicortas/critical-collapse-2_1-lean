module

public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergyFromRegionI
public import CriticalCollapse.Proofs.RrChainE.FirstStripLandedEnergyBackground
public import CriticalCollapse.Proofs.RrChainE.FirstStripLandedRadiusBackground

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set B0 Elem NCData RiiEps MiscBGB MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.1–2.9). The physical strip
energy improvement specialized to the selected background. Its PDE,
all bulk coefficients, and the raw matching scalar trace follow from
the landed background on a common cone and epsilon range. -/
theorem rr64c1_energyWithLandedBackground {n : ℕ} (hn : 4 ≤ n)
    {Λ eta C Cδ : ℝ} (hΛ : Λ < 0)
    (heta : 0 < eta) (heta₁ : eta ≤ 1) (hC : 0 ≤ C) (hCδ : 0 ≤ Cδ) :
    ∃ B₁ > 0, ∃ B₂ > 0, ∀ {R M : ℝ}, 0 ≤ R → 0 ≤ M →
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
        0 < (rE ∘ F) q ∧ 0 < rvE ∧ ((rE ∘ F) q)⁻¹ ≤ R*w^(-1 : ℝ) ∧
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
  obtain ⟨UB,hUB,EB,hEB,hEB16,CB,hCB,HB⟩ := rr64c1_landedEnergyBackground hn hΛ
  obtain ⟨UR,hUR,ER,hER,_,CR,hCR,HR⟩ := rr64c1_landedRadiusBackground hn hΛ
  obtain ⟨B₁,hB₁,B₂,hB₂,HE⟩ :=
    rr64c1_energyFromRegionITraces (Cbg := CB) hn hΛ heta heta₁ hC (show 0 ≤ (1:ℝ) by norm_num) hCδ
  refine ⟨B₁,hB₁,B₂,hB₂,?_⟩
  intro R M hR hM
  let R' := max (max CB CR) (max 1 R)
  have hCBR : CB ≤ R' := (le_max_left _ _).trans (le_max_left _ _)
  have hCRR : CR ≤ R' := (le_max_right _ _).trans (le_max_left _ _)
  have hOneR : 1 ≤ R' := (le_max_left _ _).trans (le_max_right _ _)
  have hRR : R ≤ R' := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨UE,hUE,H⟩ := HE (R := R') (hR.trans hRR) hM
  let U := min UE (min UB UR)
  let E := min EB ER
  have hUU : U ≤ UE := min_le_left _ _
  have hUB' : U ≤ UB := (min_le_right _ _).trans (min_le_left _ _)
  have hUR' : U ≤ UR := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨U,⟨lt_min hUE.1 (lt_min hUB hUR),hUU.trans hUE.2⟩,
    E,lt_min hEB hER,?_⟩
  intro uIn eps OIE OE rE phiE he heE heRange hIn hSmall
    c a ae theta d v I T D F r phi O mu hSolI hDrE hDphiE hSolE hRI hTrace hBoot
  have hEB' := heE.trans (min_le_left EB ER)
  have hER' := heE.trans (min_le_right EB ER)
  have he16 := hEB'.trans hEB16
  have huNeg := hIn.trans (uEps_neg he)
  have hu {U' : ℝ} (hU' : U ≤ U') : uIn ∈ Ico (-U') 0 := by
    refine ⟨?_,huNeg⟩
    have h := hSmall.trans hU'
    rwa [abs_of_neg huNeg,neg_le] at h
  obtain ⟨hSol,hBackground,hValue,hDr,hDphi,hScalar⟩ :=
    HB uIn eps (hu hUB') he hEB' hSolE.2.1 hSolI.2.1
  have hSharp := HR uIn eps (hu hUR') he hER' hSolE.2.1
  have hRows : ∀ q ∈ D,
      let w := |q.1|
      let y := |q.2|
      let ru := partialU D (r ∘ F) q
      let rv := partialV D (r ∘ F) q
      let rvE := partialV D (rE ∘ F) q
      0 < (r ∘ F) q ∧ 0 < (rE ∘ F) q ∧ 0 < rv ∧ 0 < rvE ∧
      ((r ∘ F) q)⁻¹ ≤ R'*w^(-1 : ℝ) ∧ ((rE ∘ F) q)⁻¹ ≤ R'*w^(-1 : ℝ) ∧
      |(r ∘ F) q-w/2| ≤ R'*w^(a+2) ∧ |ru+1/2| ≤ R'*w^2 ∧ |ru| ≤ R' ∧
      O q*(r ∘ F) q ≤ R'*w^(a+1) ∧
      |Real.log (OE q/rvE)-Real.log (O q/rv)| ≤ M*eps*(1+Real.log (1/w)) ∧
      |rv| ≤ R'*(y^(2*(n : ℝ)-1)+w^(a+2)) ∧
      |Real.log (mu q.2*rvE)-Real.log rv| ≤ M*eps*(1+Real.log (1/w)) ∧
      |partialV D (phi ∘ F) q| ≤ R'*(y^((n : ℝ)-1)*w^(-1/2 : ℝ)+w^(a+1)) ∧
      |partialU D (phi ∘ F) q| ≤ R'*w^(-1 : ℝ) := by
    intro q hq w y ru rv rvE
    obtain ⟨hrLo,_,hrInv,hru,hOr,hrv,hpv,hpu⟩ := hBackground q hq
    obtain ⟨hrvPos,hrErr,hruErr⟩ := hSharp q hq
    obtain ⟨hrE,hrvE,hrInvE,hLog1,hLog2⟩ := hBoot q hq
    have hU : q.1 < 0 := hq.2.1.trans_lt (uEps_neg he)
    have hr : 0 < (r ∘ F) q := lt_of_lt_of_le (by
      have := abs_pos.mpr hU.ne
      positivity : 0 < |q.1|/3) hrLo
    have hrvAbs : |rv| = rv := abs_of_pos hrvPos
    refine ⟨hr,hrE,hrvPos,hrvE,
      hrInv.trans (mul_le_mul_of_nonneg_right hCBR (by positivity)),
      hrInvE.trans (mul_le_mul_of_nonneg_right hRR (by positivity)),
      hrErr.trans (mul_le_mul_of_nonneg_right hCRR (by positivity)),
      hruErr.trans (mul_le_mul_of_nonneg_right hCRR (by positivity)),hru.trans hOneR,
      hOr.trans (mul_le_mul_of_nonneg_right hCBR (by positivity)),hLog1,?_,hLog2,
      hpv.trans (mul_le_mul_of_nonneg_right hCBR (by positivity)),
      hpu.trans (mul_le_mul_of_nonneg_right hCBR (by positivity))⟩
    rw [hrvAbs]
    exact hrv.trans (mul_le_mul_of_nonneg_right hCBR (by positivity))
  exact H he he16 heRange hIn (hSmall.trans hUU) hDr hDrE hDphi hDphiE hSol hSolE
    (fun p hp => ⟨by simpa only [one_mul] using hValue p hp, (hRI p hp).1, (hRI p hp).2⟩)
    (fun x hx => ⟨(hTrace x hx).1,(hTrace x hx).2,hScalar x hx⟩) hRows

end CriticalCollapse.RrChainE
