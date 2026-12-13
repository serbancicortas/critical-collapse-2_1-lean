module

public import CriticalCollapse.Proofs.Mgp282.AllTransport
public import CriticalCollapse.Proofs.Mgp282.PsiRegular

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210

/-- Graph node MG-PSI-REG (MASS-GAP L564–572): Ψ has its
continuous classical radial derivative, H is continuous, and along every
incoming generator the radial Ψ jet is C¹ with derivative H/2. Its square
is C¹ with the energy derivative gH. The generator intervals include the
initial cone and the source label boundaries, with within-domain derivatives. -/
theorem mgPsiReg {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    let g := partialV U (psi U w)
    (ContDiffOn ℝ 1 (psi U w) U ∧ ContinuousOn g U) ∧
    (∀ v : ℝ, let χ := incomingCurve D P r v
      let I := incomingTimes D P r v
      ContDiffOn ℝ 1 (fun s => g (χ s)) I ∧
      ∀ s ∈ I, HasDerivWithinAt (fun t => g (χ t)) (sourceH Λ U gb gam X w (χ s) / 2) I s) ∧
    ContinuousOn (sourceH Λ U gb gam X w) U ∧
    (∀ v : ℝ, let χ := incomingCurve D P r v
      let I := incomingTimes D P r v
      ContDiffOn ℝ 1 (fun s => g (χ s) ^ 2) I ∧
      ∀ s ∈ I, HasDerivWithinAt (fun t => g (χ t) ^ 2)
        (g (χ s) * sourceH Λ U gb gam X w (χ s)) I s) := by
  dsimp only
  have hA := mgPsiRegStepA hΛ h hf hP hpast hv hSU
  have hE := mgPsiRegStepE_transport hΛ h hf hP hpast hv hSU
  refine ⟨⟨mgPsiReg_psiC1 hΛ h hf hP hpast hv hSU,hA.1.2.2⟩,fun v => ⟨(hE v).1,(hE v).2.1⟩,hA.2.2.1,?_⟩
  intro v
  refine ⟨(hE v).1.pow 2,?_⟩
  intro s hs
  have hd := ((hE v).2.1 s hs).pow 2
  convert! hd using 1
  ring

end CriticalCollapse.Mgp282
