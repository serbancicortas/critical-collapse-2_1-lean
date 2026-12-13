module

public import CriticalCollapse.Proofs.Mgp282.StepD

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L601–625):
(i) the expanded Step C identity with the source weighted flux;
(ii) `2n(∂_rΨ)=H` in distributions, with n written in its equivalent
nonconservative distributional form; (iii) H is continuous. All
classical derivatives are within the Bondi image and all distributional
derivatives are on its interior. No fourth scalar derivative is used. -/
theorem mgPsiRegStepCD {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
    (3 • regularDist U (partialU U (partialV U w)) +
      2 • distMulRadius (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0)
        (regularDist U (partialV U (partialV U w)))) -
      Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1)
        (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1)
          (regularDist U (fun q => q.2 ^ (-1 / 2 : ℝ) * gb q * psi U w q))) =
      regularDist U (fun q => q.2 ^ (-1 / 2 : ℝ) * sourceG U gb X q)) ∧
    (2 • Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0) (regularDist U g) -
      Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1)
        (regularDist U (fun q => gb q * g q)) +
      regularDist U (fun q => partialV U gb q * g q) =
      regularDist U (sourceH Λ U gb gam X w)) ∧
    ContinuousOn (sourceH Λ U gb gam X w) U := by
  dsimp only
  refine ⟨?_, mgPsiRegStepD hΛ h hf hP hpast hv hSU,
    (mgPsiRegStepA hΛ h hf hP hpast hv hSU).2.2.1⟩
  have he : EqOn
      (fun q => q.2 * bondiGamBar D r (P \ centerLine) q *
        partialV (bondiImage D r (P \ centerLine)) (bondiW D r φ (P \ centerLine)) q)
      (fun q => q.2 ^ (-1 / 2 : ℝ) * bondiGamBar D r (P \ centerLine) q *
        psi (bondiImage D r (P \ centerLine)) (bondiW D r φ (P \ centerLine)) q)
      (bondiImage D r (P \ centerLine)) := by
    rintro q ⟨p, hp, hq⟩
    have hz := h.2.2.2.2.2.2.1 p (hP hp.1)
    have hr : 0 < q.2 := by
      rw [← hq]
      exact lt_of_le_of_ne hz.1 (fun he => hp.2 (hz.2.mp he.symm))
    have hpow : q.2 ^ (-1 / 2 : ℝ) * q.2 ^ (3 / 2 : ℝ) = q.2 := by
      rw [← Real.rpow_add hr]
      norm_num
    unfold psi
    calc
      _ = q.2 * (bondiGamBar D r (P \ centerLine) q *
        partialV (bondiImage D r (P \ centerLine)) (bondiW D r φ (P \ centerLine)) q) := by ring
      _ = (q.2 ^ (-1 / 2 : ℝ) * q.2 ^ (3 / 2 : ℝ)) *
        (bondiGamBar D r (P \ centerLine) q *
          partialV (bondiImage D r (P \ centerLine)) (bondiW D r φ (P \ centerLine)) q) := by rw [hpow]
      _ = _ := by ring
  rw [← regularDist_congr he]
  exact mgPsiRegStepC hΛ h hf hP hpast hv hSU

end CriticalCollapse.Mgp282
