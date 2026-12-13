module

public import CriticalCollapse.Proofs.Mgp282.Commute
public import CriticalCollapse.Proofs.Mgp282.Calculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210 Cont180 Mixed204

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L580): differentiate (B3) in
Bondi time and commute the two geometric partials. -/
lemma gammaBar_radial_time {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    ∀ q ∈ U, partialV U (partialU U gb) q = |Λ| * q.2 * partialU U gam q := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  let gam := bondiGam D Ω2 r (P \ centerLine)
  have hu : UniqueDiffOn ℝ U := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  have hc : ∀ q ∈ U, partialU U (partialV U gb) q = partialV U (partialU U gb) q :=
    bondi_partials_commute hΛ h hP hpast hv hSU
    (gammaBarSourceC2 hΛ h hP hpast hv hSU)
  have hgam2 : ContDiffOn ℝ 2 gam U := (mgPsiRegStepA_geometry hΛ h hP hpast hv hSU).2
  have he : EqOn (partialV U gb) (fun p => |Λ| * p.2 * gam p) U :=
    clause_B3 hΛ h hSU hP hpast hv
  intro q hq
  rw [← hc q hq, Calc.partialU_congr he hq,
    DoubleNull.partialU_mul (f := fun p => |Λ| * p.2) (hu q hq)
      (differentiableWithinAt_snd.const_mul |Λ|) (hgam2.differentiableOn (by norm_num) q hq),
    partialU_const_mul' (hu q hq) differentiableWithinAt_snd, radial_partialU (hu q hq)]
  ring

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L580): the source's explicit
formula `∂_r²B = 2|Λ|r∂_uγ + r∂_r²∂_uγ̄`, on the full Bondi image. -/
lemma sourceB_second_eq {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    ∀ q ∈ U, partialV U (partialV U (sourceB U gb)) q =
      2 * |Λ| * q.2 * partialU U gam q + q.2 * partialV U (partialV U (partialU U gb)) q := by
  dsimp only
  have hu := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  obtain ⟨_, _, _, _, _, _, _, _, _, hgb, _, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  intro q hq
  rw [sourceB_partialV_two hu hgb.2.1 hgb.2.2.1 hq,
    gammaBar_radial_time hΛ h hP hpast hv hSU q hq]
  ring

end CriticalCollapse.Mgp282
