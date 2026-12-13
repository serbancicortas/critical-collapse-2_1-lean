module

public import CriticalCollapse.Proofs.Upg277.ForwardAreaSobolev
public import CriticalCollapse.Proofs.Upg277.AreaJetL2
public import CriticalCollapse.Proofs.Upg277.AreaWeakJets

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory CextO intervalIntegral
open scoped ENNReal

/-- Graph nodes H4-AREA and C3-D1 (wcc.tex L.593–601): the actual forward area datum satisfies the direct
H4 and Holder conclusions. Its four distributional derivative identities,
Lebesgue L2 jets, radial weighted integrals, AC third jet and sharp finite
Lp fourth range are all explicit. The source physical predecessors remain
inputs under this conditional name, with no stronger regularity premise. -/
theorem h4Area_forwardDatum_regularity_of_fourth_inputs {n : ℕ} {V0 ε : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hd : ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      HasDerivWithinAt
        (iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
        (iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t)
        (forwardConeInterval n V0 ε) t)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤
        C*(1+|t|^(forwardHolderExponent n-1))) :
    let J := Icc 0 (forwardRadius rbg V0 ε)
    let f := forwardDatum n rbg φbg V0 ε
    ContDiffOn ℝ 3 f J ∧
    (∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
      |iteratedDerivWithin 3 f J x-iteratedDerivWithin 3 f J y| ≤ K*|x-y|^forwardHolderExponent n) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f J) 0 (forwardRadius rbg V0 ε) ∧
    (∀ j : ℕ, j ≤ 4 → MemLp (iteratedDerivWithin j f J) 2 (volume.restrict J)) ∧
    (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ J → ψ 0=0 → ψ (forwardRadius rbg V0 ε)=0 →
      (∫ x in 0..forwardRadius rbg V0 ε, iteratedDerivWithin j f J x*derivWithin ψ J x) =
        -(∫ x in 0..forwardRadius rbg V0 ε, iteratedDerivWithin (j+1) f J x*ψ x)) ∧
    (∀ j : ℕ, j ≤ 4 → IntegrableOn (fun r => (1+r^2)^j*(iteratedDerivWithin j f J r)^2*r) J) ∧
    (∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 f J)
      (ENNReal.ofReal p) (volume.restrict J)) := by
  dsimp only
  obtain ⟨hf,hac,hw,hp⟩ := h4Area_forwardDatum_sobolev_of_fourth_inputs hε hV0 hr hcentre hderiv hφ hd hbound
  have hH := (h4Area_forwardDatum_of_fourth_inputs hε hV0 hr hcentre hderiv hφ hd hbound).2
  have hR := Mga268.mgApp_forwardRadius_pos hε hV0 hr.continuousOn hcentre hderiv
  have h4 : MemLp (iteratedDerivWithin 4 (forwardDatum n rbg φbg V0 ε)
      (Icc 0 (forwardRadius rbg V0 ε))) 2 (volume.restrict (Icc 0 (forwardRadius rbg V0 ε))) := by
    simpa only [ENNReal.ofReal_ofNat] using hp 2 (by norm_num) (by norm_num)
  exact ⟨hf,hH,hac,h4Area_all_jets_L2 hR hf h4,h4Area_weak_H4_of_ac hR hf hac,hw,hp⟩

end CriticalCollapse.Upg277
