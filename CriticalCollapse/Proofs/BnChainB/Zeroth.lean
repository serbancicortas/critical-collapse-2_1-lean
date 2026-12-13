module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import Mathlib

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph node BNCD-Z, order-zero scalar bound (BNCD-CLOSE §3.3).
Integrate the actual frozen outgoing derivative from the centre, on the
whole ray segment. An exterior-only derivative bound is insufficient. -/
theorem bncdZ_scalar_bound {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    {u ξ M M₀ L : ℝ}
    (hφ : ContDiffOn ℝ 1 φ D) (huξ : u ≤ ξ) (hL : ξ-u ≤ L)
    (hM : 0 ≤ M) (hcentre : |φ (u,u)| ≤ M₀)
    (hseg : ∀ s ∈ Icc u ξ, (u,s) ∈ D)
    (hbound : ∀ s ∈ Icc u ξ, |partialV D φ (u,s)| ≤ M) :
    |φ (u,ξ)| ≤ M₀+M*L := by
  have hd (s : ℝ) (hs : s ∈ Icc u ξ) :
      HasDerivWithinAt (fun y => φ (u,y)) (partialV D φ (u,s)) (Icc u ξ) s := by
    have hl : HasDerivWithinAt (fun y : ℝ => (u,y)) ((0 : ℝ),1) (Icc u ξ) s :=
      (hasDerivWithinAt_const s _ u).prodMk (hasDerivWithinAt_id s _)
    exact (hφ.differentiableOn (by norm_num) _ (hseg s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt
      s hl hseg
  have he := (convex_Icc u ξ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun s hs => by simpa only [Real.norm_eq_abs] using hbound s hs)
    (show u ∈ Icc u ξ from ⟨le_rfl,huξ⟩) (show ξ ∈ Icc u ξ from ⟨huξ,le_rfl⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr huξ)] at he
  calc
    |φ (u,ξ)| ≤ |φ (u,u)|+|φ (u,ξ)-φ (u,u)| := by
      have h := abs_add_le (φ (u,u)) (φ (u,ξ)-φ (u,u))
      rw [show φ (u,u)+(φ (u,ξ)-φ (u,u))=φ (u,ξ) by ring] at h
      exact h
    _ ≤ M₀+M*L := add_le_add hcentre
      (he.trans (mul_le_mul_of_nonneg_left hL hM))

/-- Graph node BNCD-Z, completing the first-order package with the
scalar value (BNCD-CLOSE §3.3). The same single solution is used on all
ray segments, and one constant precedes the parameter and the point. -/
theorem bncdZ_from_first_order {E : Set ℝ} {D : ℝ → Set (ℝ × ℝ)}
    {Λ M M₀ L : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hM : 0 < M) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L)
    (hsol : ∀ ε ∈ E, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε))
    (hgeom : ∀ ε ∈ E, ∀ p ∈ D ε,
      p.1 ≤ p.2 ∧ p.2-p.1 ≤ L ∧ ∀ s ∈ Icc p.1 p.2, (p.1,s) ∈ D ε)
    (hcentre : ∀ ε ∈ E, ∀ p ∈ D ε, |φ ε (p.1,p.1)| ≤ M₀)
    (hfirst : ∀ ε ∈ E, ∀ p ∈ D ε,
      M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
      |partialV (D ε) (r ε) p|+|partialV (D ε) (φ ε) p|+
        |partialV (D ε) (fun q => Real.log (Ω ε q)) p| ≤ M) :
    ∃ C > 0, ∀ ε ∈ E, ∀ p ∈ D ε,
      C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C ∧ 0 ≤ r ε p ∧ r ε p ≤ C ∧
      |partialV (D ε) (r ε) p|+|partialV (D ε) (φ ε) p|+
        |partialV (D ε) (fun q => Real.log (Ω ε q)) p|+|φ ε p| ≤ C := by
  let C := M+M₀+M*L+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hMC : M ≤ C := by dsimp [C]; nlinarith
  refine ⟨C,hC,?_⟩
  intro ε hε p hp
  have hf := hfirst ε hε p hp
  have hg := hgeom ε hε p hp
  have hscalar := bncdZ_scalar_bound
    ((hsol ε hε).2.2.2.2.1.of_le (by norm_num)) hg.1 hg.2.1 hM.le
    (hcentre ε hε p hp) hg.2.2 (fun s hs => by
      have hh := (hfirst ε hε _ (hg.2.2 s hs)).2.2.2.2
      have h1 := abs_nonneg (partialV (D ε) (r ε) (p.1,s))
      have h2 := abs_nonneg (partialV (D ε) (fun q => Real.log (Ω ε q)) (p.1,s))
      linarith)
  refine ⟨((inv_le_inv₀ hC hM).mpr hMC).trans hf.1,hf.2.1.trans hMC,
    hf.2.2.1,hf.2.2.2.1.trans hMC,?_⟩
  change _+|φ ε (p.1,p.2)| ≤ C
  dsimp [C]
  linarith [hf.2.2.2.2]

end CriticalCollapse.BnChainB
