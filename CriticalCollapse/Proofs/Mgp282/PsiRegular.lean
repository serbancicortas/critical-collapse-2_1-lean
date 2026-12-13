module

public import CriticalCollapse.Proofs.Mgp282.StepCD

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210

/-- Graph node MG-PSI-REG (MASS-GAP L564–570): the source mixed
continuity inputs give joint C¹ regularity of Ψ, in particular its asserted
classical C¹ regularity in r. No fourth scalar derivative is used. -/
lemma mgPsiReg_psiC1 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    ContDiffOn ℝ 1 (psi U w) U := by
  dsimp only
  have hu := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  obtain ⟨_,_,_,_,_,hwr,_,_,hwu,_,_,_⟩ := mgW3vBondiForms hΛ h hf hP hpast hv hSU
  have hw1 : ContDiffOn ℝ 1
      (partialV (bondiImage D r (P \ centerLine)) (bondiW D r φ (P \ centerLine)))
      (bondiImage D r (P \ centerLine)) := by
    simpa using SmallSet2.loc4S_contDiffOn_of_partials hu hwr.1 0
      (contDiffOn_zero.2 hwu) (contDiffOn_zero.2 hwr.2)
  apply psi_contDiffOn_one _ hw1
  rintro q ⟨p,hp,rfl⟩
  have hz := h.2.2.2.2.2.2.1 p (hP hp.1)
  exact lt_of_le_of_ne hz.1 (fun he => hp.2 (hz.2.mp he.symm))

end CriticalCollapse.Mgp282
