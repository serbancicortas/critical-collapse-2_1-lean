module

public import CriticalCollapse.Proofs.Mgp282.ModelRadialChart
public import CriticalCollapse.Proofs.Mgp282.AllTransport

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 BondiS210 MeasureTheory

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L627–641):
initial-radius charts are C² diffeomorphisms with positive normalized
Jacobian, Liouville ODE and the exact change-of-variables identity. The
continuous radial Ψ jet is C¹ along every incoming generator, with H/2
as its classical within-domain derivative and the integrated identity
extending to the initial cone and both boundary generator labels. The
chart clauses are local on any closed generator neighborhood below a
positive-time off-centre endpoint; the transport clauses cover the full
source parameter sections. -/
theorem mgPsiRegStepE {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let g := partialV U (psi U w)
    ((∀ p ∈ P \ centerLine, 0 < p.1 → ∀ c u₀ : ℝ, p.1 < c → c < p.2 → u₀ ∈ Icc 0 p.1 →
      let ρ := straighteningRadius D P r
      let f := fun v => r (u₀,v)
      let I := Icc c p.2
      let A := Icc (uB D r 0) (uB D r p.1) ×ˢ I
      let W := radiusRelabelMap f '' A
      let Q := flowMap ρ '' A
      let Rn := radiusLabelFlow f I ρ
      let ψn := radiusRelabelMap f ∘ straighteningInverse D P r
      ContDiffOn ℝ 2 Rn W ∧ BijOn (flowMap Rn) W Q ∧
        LeftInvOn ψn (flowMap Rn) W ∧ RightInvOn ψn (flowMap Rn) Q ∧
        ContDiffOn ℝ 2 ψn Q ∧
        (ContDiffOn ℝ 1 (partialV W Rn) W ∧ ∀ q ∈ W, 0 < partialV W Rn q ∧
          (fderivWithin ℝ (flowMap Rn) W q).toLinearMap.det = partialV W Rn q) ∧
        (∀ y ∈ f '' I, Rn (uB D r u₀,y) = y ∧ partialV W Rn (uB D r u₀,y) = 1) ∧
        (∀ F : ℝ × ℝ → ℝ, (∫ q in Q, F q) =
          ∫ q in W, partialV W Rn q * F (flowMap Rn q)) ∧
        (∀ q ∈ W, partialU W Rn q = -(gb (flowMap Rn q)) / 2 ∧
          partialU W (partialV W Rn) q =
            -(1 / 2) * partialV U gb (flowMap Rn q) * partialV W Rn q))) ∧
    (∀ v : ℝ, let χ := incomingCurve D P r v
      let I := incomingTimes D P r v
      ContDiffOn ℝ 1 (fun s => g (χ s)) I ∧
        (∀ s ∈ I, HasDerivWithinAt (fun t => g (χ t)) (sourceH Λ U gb gam X w (χ s) / 2) I s) ∧
        (∀ s ∈ I, g (χ s) - g (χ 0) = ∫ t in (0 : ℝ)..s, sourceH Λ U gb gam X w (χ t) / 2)) := by
  dsimp only
  refine ⟨?_,mgPsiRegStepE_transport hΛ h hf hP hpast hv hSU⟩
  intro p hp hp0 c u₀ hc hcv hu₀
  exact mgPsiRegStepE_radialChart hΛ h hP hpast hv hSU hp hp0 hc hcv hu₀

end CriticalCollapse.Mgp282
