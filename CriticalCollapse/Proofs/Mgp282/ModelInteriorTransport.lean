module

public import CriticalCollapse.Proofs.Mgp282.ModelStraightened
public import CriticalCollapse.Proofs.Mgp282.WeakLocal

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L634–635): the model's
transported radial Ψ jet has derivative H/2 at every interior flow point. -/
lemma mgPsiRegStepE_interior {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let V := timeLabelMap D r '' (P \ centerLine)
    let U := bondiImage D r (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    let g := partialV U (psi U w)
    let χ := flowMap (straighteningRadius D P r)
    ∀ p ∈ interior V, HasDerivAt (fun s => g (χ (s,p.2)))
      (sourceH Λ U gb gam X w (χ p) / 2) p.1 := by
  dsimp only
  let V := timeLabelMap D r '' (P \ centerLine)
  let U := bondiImage D r (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  let gam := bondiGam D Ω2 r (P \ centerLine)
  let g := partialV U (psi U w)
  let χ := flowMap (straighteningRadius D P r)
  have hA := mgPsiRegStepA hΛ h hf hP hpast hv hSU
  obtain ⟨hb,-,-,hc,-⟩ := straightening_regular hΛ h hP hpast hv
  have hgc : ContinuousOn (fun p => g (χ p)) (interior V) :=
    (hA.1.2.2.comp hc.continuousOn hb.mapsTo).mono interior_subset
  have hhc : ContinuousOn (fun p => sourceH Λ U gb gam X w (χ p) / 2) (interior V) :=
    ((hA.2.2.1.comp hc.continuousOn hb.mapsTo).div_const 2).mono interior_subset
  exact fun p hp => weak_transport_derivative_on isOpen_interior hgc hhc
    (mgPsiRegStepE_straightened hΛ h hf hP hpast hv hSU) hp

end CriticalCollapse.Mgp282
