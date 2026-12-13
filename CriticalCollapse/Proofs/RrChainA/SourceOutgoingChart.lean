module

public import CriticalCollapse.Proofs.RrChainA.SourceOutgoingWeights
public import CriticalCollapse.Proofs.RrChainA.InverseBounds
public import CriticalCollapse.Proofs.RrChainA.LapseCoordinateDerivatives

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Elem NCData GammaCe Rrx294

/-- Graph node RR-P, P7 (P63-65-RERUNS L161–170): the source
background radius stays nonnegative on the closed outgoing interval.
The endpoint is obtained by continuity in the exterior chart. -/
private theorem outgoingRadiusNonneg {n : ℕ} (hn : 1 ≤ n)
    {a eps Λ uIn vC VC V0 : ℝ}
    (D : NonCollapsingInteriorData a eps Λ)
    (E : NonCollapsingExteriorData D vC VC V0)
    (hVC : VC < 0) (hV0 : 0 ≤ V0) (huIn : uIn ≤ a)
    (hmatch : vC = inverseOutgoingChart n VC)
    {S : Set (ℝ × ℝ)}
    (hS : S = {p | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0})
    (hSol : IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi)
    {datum : ℝ → ℝ}
    (hData : HasCenterData S datum D.OmegaSq D.radius D.phi)
    (hradius : ∀ V ∈ Icc VC 0, V < 0 →
      E.radius (a,V) = D.radius (Eiib299.chartW n (a,V)))
    (hlapse : ∀ V ∈ Icc VC 0, V < 0 →
      E.OmegaSq (a,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n (a,V))) :
    ∀ V ∈ Icc VC 0, 0 ≤ E.radius (a,V) := by
  subst S
  have hChart := rr651_coneChart hn D E hVC hV0 huIn hmatch hSol hradius hlapse
  have hneg (V : ℝ) (hV : V ∈ Ico VC 0) : 0 ≤ E.radius (a,V) := by
    rw [hradius V (Ico_subset_Icc_self hV) hV.2]
    exact (hData.1 _ (by
      simpa only [Eiib299.chartW,inverseOutgoingChart,abs_of_neg hV.2] using
        (hChart V hV).1)).1
  have hpath : ContinuousOn (fun V : ℝ => (a,V)) (Icc VC 0) := by fun_prop
  have hcont : ContinuousOn (fun V => E.radius (a,V)) (Icc VC 0) :=
    E.solution.2.2.2.1.continuousOn.comp hpath
      (fun V hV => E.cone V ⟨hV.1,hV.2.trans hV0⟩)
  intro V hV
  have hcl : V ∈ closure (Ico VC (0 : ℝ)) := by rwa [closure_Ico hVC.ne]
  have : NeBot (nhdsWithin V (Ico VC (0 : ℝ))) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact ge_of_tendsto ((hcont V hV).mono Ico_subset_Icc_self)
    (eventually_mem_nhdsWithin.mono hneg)

/-- Graph node RR-P, P6, P6′ and P7 (P63-65-RERUNS L147–170):
uniform forward and inverse chart estimates on the full negative
outgoing interval, with the exact two lapse derivative relations.
The weight is supplied by the actual Region I/II overlap estimates. -/
theorem rrP_sourceOutgoingChart (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ κ > 0, ∃ K > 0,
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*n) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ, 0 < eps → eps ≤ 1/16 →
    uIn ≤ uEps eps → ∀ V0 : ℝ, 0 ≤ V0 →
    ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
      (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps) (epsilonVSeam n c Λ eps) V0),
    let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
    HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
      E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
      E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
        D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
    let a := uEps eps
    let VC := epsilonVSeam n c Λ eps
    let J := Icc VC 0
    let g := fun V => E.OmegaSq (a,V)/partialV E.domain E.radius (a,V)
    let w := tildeV eps (c^2) |a| g
    let inv := inverseV w VC
    let I := Icc (w VC) 0
    let ell := fun x => Real.log (g (inv x))
    let normal := fun x => E.OmegaEpsSq (a,inv x)/derivWithin w J (inv x)
    (∀ V ∈ J,
      derivWithin w J V = (2*|a|^(c^2)/g V)^(eps*(2-eps)) ∧
      derivWithin w J V ∈ Icc κ K ∧
      κ*|V| ≤ |w V| ∧ |w V| ≤ K*|V| ∧
      E.OmegaEpsSq (a,V)/derivWithin w J V =
        |a|^(-(c^2)*eps*(2-eps))*E.OmegaSq (a,V) ∧
      derivWithin (fun t => Real.log (E.OmegaEpsSq (a,t))) J V =
        derivWithin (fun t => Real.log (E.OmegaSq (a,t))) J V -
          eps*(2-eps)*derivWithin (fun t => Real.log (g t)) J V) ∧
    (∀ x ∈ I,
      0 < derivWithin inv I x ∧ derivWithin inv I x ≤ κ⁻¹ ∧
      0 ≤ derivWithin ell I x ∧
      derivWithin (fun y => Real.log (normal y)) I x =
        derivWithin inv I x * partialV E.domain (fun q => Real.log (E.OmegaSq q)) (a,inv x) ∧
      derivWithin (derivWithin inv I) I x =
        eps*(2-eps)*derivWithin inv I x*derivWithin ell I x ∧
      derivWithin (derivWithin (derivWithin inv I) I) I x =
        eps*(2-eps)*derivWithin inv I x*
          (eps*(2-eps)*(derivWithin ell I x)^2 + derivWithin (derivWithin ell I) I x) ∧
      |derivWithin (derivWithin inv I) I x| ≤
        2*κ⁻¹*eps*derivWithin ell I x ∧
      |derivWithin (derivWithin (derivWithin inv I) I) I x| ≤
        2*κ⁻¹*(eps*|derivWithin (derivWithin ell I) I x| +
          2*eps^2*(derivWithin ell I x)^2)) := by
  obtain ⟨U,hU,_,A,hA,HA⟩ := rr651_sourceOutgoingWeights n hn Λ hΛ
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  let κ := A⁻¹*(4 : ℝ)^(-(3 : ℝ))
  refine ⟨U,hU,κ,by dsimp [κ]; positivity,4*A,by positivity,?_⟩
  intro c hc uIn huIn eps heps he16 hu V0 hV0 D E S hSol hData hradius hlapse a VC J g w inv I ell normal
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 ≤ 2*(n : ℝ)-1 := by linarith
  have he1 : eps < 1 := he16.trans_lt (by norm_num)
  obtain ⟨hVC,hVC1⟩ := rrP_actualVSeamUnit D E heps
  have hWeights := HA c hc uIn huIn eps heps hu V0 hV0 D E hSol hData hradius hlapse
  have hF := rrP_actualCoordinateComparison D E heps he1 hVC hV0 hVC1 hA hm
    (fun V hV => (hWeights V hV).1)
  have hκ : κ ≤ A⁻¹*(4 : ℝ)^(-(c^2+2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [(rrP_sourceParameterBounds hn hc).2]
  have hJ := rrP_actualCoordinateNormalization (c := c) D E heps hVC hV0
  have hLog := rrP_actualOutgoingLapseLogDerivative E hVC hV0
  have hNormLog := rrP_actualNormalizedLapseLogDerivative (c := c) D E heps hVC hV0
  have hn1 : 1 ≤ n := by omega
  have hR := outgoingRadiusNonneg hn1 D E hVC hV0 hu
    (rr651_inverseSeam hn1 E.hvC.2) rfl hSol hData hradius hlapse
  have hInv := rrP_actualInverseJetBounds (c := c) D E heps he1.le hVC hV0
    (show 0 < κ by dsimp [κ]; positivity) hR
    (fun V hV => hκ.trans (hF V hV).1)
  constructor
  · intro V hV
    obtain ⟨hlo,hhi,hvlo,hvhi⟩ := hF V hV
    obtain ⟨_,heq,_,hnorm⟩ := hJ V hV
    exact ⟨heq,⟨hκ.trans hlo,hhi⟩,
      (mul_le_mul_of_nonneg_right hκ (abs_nonneg V)).trans hvlo,hvhi,hnorm,hLog V hV⟩
  · intro x hx
    obtain ⟨hPos,hUpper,hEll,hSecond,hThird⟩ := hInv x hx
    obtain ⟨hSecondEq,hThirdEq⟩ := rrP_actualInverseJets (c := c) D E heps hVC hV0 x hx
    exact ⟨hPos,hUpper,hEll,hNormLog x hx,hSecondEq,hThirdEq,hSecond,hThird⟩

end CriticalCollapse.RrChainA
