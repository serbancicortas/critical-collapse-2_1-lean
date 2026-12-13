module

public import CriticalCollapse.Proofs.Upg277.Forward
public import CriticalCollapse.Proofs.Upg277.ForwardDatum
public import CriticalCollapse.Proofs.Mga268.SourceApplication

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CextO

/-- Graph node C3-FWD, source-bound conditional export
(466–467,527):
the actual background radius chart and H4-GLUE scalar outputs give
C3-D1, and GT-MAX2 constructs the maximal C2 development. MG-APP's
domain identification then yields the maximal classical C3 solution
on the whole closed T. The three analytic/geometric predecessors
remain explicit inputs; no upgrade or existence premise is added. -/
theorem c3Fwd_of_source_inputs {n : ℕ} (hn : 4 ≤ n) {Λ εfam ε V0 : ℝ}
    (hΛ : Λ < 0) (hV0 : 0 < V0) (hε : ε ∈ Ioo 0 εfam) {rbg φbg : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hHol : ∃ K : ℝ, ∀ x ∈ forwardConeInterval n V0 ε,
      ∀ y ∈ forwardConeInterval n V0 ε,
      |iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) x-
        iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) y| ≤
        K*|x-y|^forwardHolderExponent n)
    (hMG : ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε) D Ω r φ →
      D = domainOfDependence (forwardRadius rbg V0 ε)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 3 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ ∧
      ContDiffOn ℝ 3 Ω (domainOfDependence (forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 4 r (domainOfDependence (forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 3 φ (domainOfDependence (forwardRadius rbg V0 ε)) := by
  obtain ⟨hd,hHolder⟩ := h4Area_forwardDatum_of_glue_inputs hε.1 hV0 hr hcentre hderiv hφ hHol
  obtain ⟨D,Ω,r,φ,hm,_⟩ := (Mga268.mgApp_nonVacuity hn hΛ hV0 hε hr hcentre hderiv hd).2
  have hD := hMG D Ω r φ hm
  rw [hD] at hm
  exact ⟨Ω,r,φ,c3Fwd_of_area_inputs hn hΛ hε hd hHolder hm.1⟩

end CriticalCollapse.Upg277
