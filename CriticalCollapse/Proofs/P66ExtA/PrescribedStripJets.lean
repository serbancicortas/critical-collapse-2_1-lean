module

public import CriticalCollapse.Proofs.P66ExtA.PrescribedStripBridge
public import CriticalCollapse.Proofs.RrChainC.DTActual

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set DoubleNull GammaCe Geom LocRi191 RrChainC Rrx294

set_option autoImplicit false

/-- STRIP2-G and Proposition 6.6 L.2789–2802. The native fields composed
with the full exterior chart have the same closed-strip jets as the
fields in the negative-strip chart. The lapse equality includes the
Jacobian factor, and applies at both endpoints. -/
theorem exteriorStrip_fullChartJets
    {a b ε Λ vC S V₀ q : ℝ} (hS : S < 0) (hTop : 0 < V₀)
    {B : NonCollapsingInteriorData b ε Λ}
    (E : NonCollapsingExteriorData B vC S V₀)
    {K J : ℝ → ℝ} (hK : ∀ v, HasDerivAt K (J v) v)
    (Ω r φ : ℝ × ℝ → ℝ) :
    let g := fun v =>
      (2*|b|^q/(E.OmegaSq (b,v)/partialV E.domain E.radius (b,v)))^(ε*(2-ε))
    let F := tildeV ε q |b| (fun v => E.OmegaSq (b,v)/partialV E.domain E.radius (b,v))
    let V := Function.invFunOn F (Icc S V₀)
    let χ := K ∘ V
    let Vneg := Function.invFunOn F (Icc S 0)
    let D := kR a b (F S) 0
    let Ωneg := fun p : ℝ × ℝ => Ω (p.1,K (Vneg p.2)) *
      derivWithin K (Icc S 0) (Vneg p.2) * Real.exp (-coneLogJacobian E q (Vneg p.2))
    let rneg := fun p : ℝ × ℝ => r (p.1,K (Vneg p.2))
    let φneg := fun p : ℝ × ℝ => φ (p.1,K (Vneg p.2))
    let Ωfull := outgoingChartLapse (Icc (F S) (F V₀)) χ Ω
    let rfull := outgoingChartField χ r
    let φfull := outgoingChartField χ φ
    IsIncrDiffeoOn 4 F V (Icc S V₀) (Icc (F S) (F V₀)) →
    (∀ v ∈ Icc S V₀, derivWithin F (Icc S V₀) v = g v) →
    EqOn Ωneg Ωfull D ∧
    (∀ j : ℕ, EqOn ((partialV D)^[j] (fun p => Real.log (Ωneg p)))
      ((partialV D)^[j] (fun p => Real.log (Ωfull p))) D) ∧
    (∀ j : ℕ, EqOn ((partialV D)^[j] rneg) ((partialV D)^[j] rfull) D) ∧
    (∀ j : ℕ, EqOn ((partialV D)^[j] φneg) ((partialV D)^[j] φfull) D) ∧
    EqOn (partialU D φneg) (partialU D φfull) D := by
  intro g F V χ Vneg D Ωneg rneg φneg Ωfull rfull φfull hF hFderiv
  have hZero : F 0 = 0 := intervalIntegral.integral_same
  obtain ⟨_,hΩ,hr,hφ⟩ :=
    exteriorStrip_negativeChart_eq_full (a := a) (b := b) hS hTop
      hZero hF hFderiv hK Ω r φ
  have hΩ' : EqOn Ωneg Ωfull D := hΩ
  have jets {f f' : ℝ × ℝ → ℝ} (hEq : EqOn f f' D) (j : ℕ) :
      EqOn ((partialV D)^[j] f) ((partialV D)^[j] f') D := by
    induction j with
    | zero => exact hEq
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact fun _ hp => partialV_congr ih hp
  exact ⟨hΩ',jets (fun _ hp => congrArg Real.log (hΩ' hp)),
    jets hr,jets hφ,fun _ hp => partialU_congr hφ hp⟩

end CriticalCollapse.P66ExtA
