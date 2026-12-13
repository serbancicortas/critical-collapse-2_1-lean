module

public import CriticalCollapse.Proofs.Upg277.InteriorSmoothInverse
public import CriticalCollapse.Proofs.Upg277.ForwardAreaRegularity
public import CriticalCollapse.Proofs.Upg277.AreaJetL2
public import CriticalCollapse.Proofs.Upg277.AreaWeakJets

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory CextO intervalIntegral
open scoped ENNReal

/-- Graph node H4-AREA, all source regularity clauses
(44–49,259–273; wcc.tex L.593–601): the physical
one-sided estimates, matched C3 cone and positive C4 radius chart give
the complete area-radius Sobolev/Holder statement, smoothness including
the centre, and the source n=4 pointwise bound. The physical predecessor
outputs remain explicit under this conditional name. -/
theorem h4Area_forwardDatum_full_of_physical_inputs {n : ℕ} {V0 ε : ℝ}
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
        C*(1+|t|^(forwardHolderExponent n-1)))
    (hrs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => rbg (Elem.uEps ε,V))
      (Ico (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) 0))
    (hφs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => φbg (Elem.uEps ε,V))
      (Ico (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) 0)) :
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
      (ENNReal.ofReal p) (volume.restrict J)) ∧
    (n=4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ forwardConeInterval n V0 ε,
      |iteratedDerivWithin 4 (fun W => φbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V| ≤
        C*(1+|V|^(-(9/23:ℝ)))) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f (Ico 0 (rbg (Elem.uEps ε,0))) := by
  dsimp only
  have hreg := h4Area_forwardDatum_regularity_of_fourth_inputs hε hV0 hr hcentre hderiv hφ hd hbound
  have hs := h4Area_forwardDatum_smooth_of_interior_inputs hε hV0 (hr.of_le (by norm_num)) hcentre hderiv hrs hφs
  refine ⟨hreg.1,hreg.2.1,hreg.2.2.1,hreg.2.2.2.1,hreg.2.2.2.2.1,hreg.2.2.2.2.2.1,
    hreg.2.2.2.2.2.2,?_,hs⟩
  intro hn
  obtain ⟨C,hC,hbound⟩ := hbound
  let F := iteratedDerivWithin 4 (fun W => φbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε)
  let B := C+|F 0|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro V hV
  by_cases hV0 : V=0
  · subst V
    have hh : |F 0| ≤ B := by dsimp [B]; linarith only [hC]
    calc |F 0| ≤ B := hh
         _ ≤ B*(1+|(0:ℝ)|^(-(9/23:ℝ))) := by
           simpa only [mul_one] using mul_le_mul_of_nonneg_left
             (show 1 ≤ 1+|(0:ℝ)|^(-(9/23:ℝ)) from le_add_of_nonneg_right (by positivity)) hB
  · have hh := hbound V hV hV0
    have he : forwardHolderExponent n-1=-(9/23:ℝ) := by
      simp only [forwardHolderExponent,hn,ite_true]
      norm_num
    rw [he] at hh
    have hCB : C ≤ B := by dsimp [B]; linarith only [abs_nonneg (F 0)]
    exact hh.trans (mul_le_mul_of_nonneg_right hCB (by positivity))

end CriticalCollapse.Upg277
