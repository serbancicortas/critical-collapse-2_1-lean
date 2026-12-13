module

public import CriticalCollapse.Proofs.Gt10Ck.Persistence
public import CriticalCollapse.Proofs.LocexLean.Constraints

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set Goursat GGGou2 DoubleNull

/-- Graph node GT-10: linear projections
of the vector derivative agree with the frozen scalar partial operators. -/
theorem gt10_project_partials {D : Set (ℝ × ℝ)} {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hX : DifferentiableOn ℝ X D)
    (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (fun q => L (X q)) p = L (vectorU D X p) ∧
    partialV D (fun q => L (X q)) p = L (vectorV D X p) := by
  have hd := (L.hasFDerivAt.comp_hasFDerivWithinAt p
    (hX p hp).hasFDerivWithinAt).fderivWithin (hD p hp)
  constructor
  · exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (1,0)) hd
  · exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (0,1)) hd

/-- Graph node GT-10: persistence and the
integral wave equations imply the three wave equations in the frozen carrier. -/
theorem gt10_waveSystem {Λ u₀ u₁ v₀ v₁ : ℝ} {k : ℕ}
    {X : ℝ × ℝ → ℝ × ℝ × ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hk : 2 ≤ k) (hsol : IsIntegralWaveSolution Λ u₀ u₁ v₀ v₁ X)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1)
    (hc : Gt10Ck.HasCkPersistence Λ u₀ u₁ v₀ v₁ k X) :
    GT03.IsDoubleNullWaveSystem Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
      (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) := by
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  let Lr : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Lw : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Lf : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex
    ((convex_uIcc _ _).prod (convex_uIcc _ _)) (rectangle_interior_nonempty hu hv)
  have hw := isC1WaveSolution_of_integral hu hv hsol hr
  have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk
  have hk3 : (3 : WithTop ℕ∞) ≤ ((k+1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (show 3 ≤ k+1 by omega)
  have hX2 : ContDiffOn ℝ 2 X Q := hc.1.of_le hk2
  have hmix : ∀ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, ∀ p ∈ Q,
      partialU Q (partialV Q (fun q => L (X q))) p =
        L (waveF Λ (X p) (vectorU Q X p) (vectorV Q X p)) := by
    intro L p hp
    have hf : ContDiffOn ℝ 2 (fun q => L (X q)) Q := L.contDiff.comp_contDiffOn hX2
    have hvf := contDiffOn_partialV (n := 1) hf hQ
    exact (uniqueDiffOn_uIcc_of_ne hu p.1 hp.1).eq_deriv _
      (Calc.hasDerivWithinAt_slice_partialU hp.2 (hvf.differentiableOn one_ne_zero p hp))
      ((projected_mixed_derivatives hu hv hw hr L).2 p hp)
  refine ⟨hQ,hc.2.1.of_le hk3,hc.2.2.1.of_le hk2,hc.2.2.2.1,
    hX2.snd.snd,?_⟩
  intro p hp
  have hrp := hr p hp
  have er := hmix Lr p hp
  have ew := hmix Lw p hp
  have ef := hmix Lf p hp
  have pr := gt10_project_partials hQ (hX2.differentiableOn (by norm_num)) Lr hp
  have pf := gt10_project_partials hQ (hX2.differentiableOn (by norm_num)) Lf hp
  have hlog : (fun q => Real.log (Real.exp (X q).2.1)) = (fun q => (X q).2.1) := by
    funext q; exact Real.log_exp _
  change partialU Q (partialV Q (fun q => (X q).1)) p = _ at er
  change partialU Q (partialV Q (fun q => (X q).2.1)) p = _ at ew
  change partialU Q (partialV Q (fun q => (X q).2.2)) p = _ at ef
  change partialU Q (fun q => (X q).1) p = (vectorU Q X p).1 ∧
    partialV Q (fun q => (X q).1) p = (vectorV Q X p).1 at pr
  change partialU Q (fun q => (X q).2.2) p = (vectorU Q X p).2.2 ∧
    partialV Q (fun q => (X q).2.2) p = (vectorV Q X p).2.2 at pf
  dsimp [Lr,Lw,Lf,waveF] at er ew ef
  rw [hlog]
  refine ⟨?_,?_,?_⟩
  · rw [pr.1,pr.2,pf.1,pf.2,ef]
    field_simp
    ring
  · linear_combination 2*er
  · rw [pf.1,pf.2]
    linear_combination 2*ew

/-- Graph node GT-10: the two constraints vanish
throughout a rectangle if they vanish on the two characteristic data edges. -/
theorem gt10_constraints {Λ u₀ u₁ v₀ v₁ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (h : GT03.IsDoubleNullWaveSystem Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ)
    (hB : ∀ u ∈ uIcc u₀ u₁, GT03.constraintU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ (u,v₀) = 0)
    (hL : ∀ v ∈ uIcc v₀ v₁, GT03.constraintV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ (u₀,v) = 0) :
    ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      GT03.constraintU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ p = 0 ∧
      GT03.constraintV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ p = 0 := by
  intro p hp
  have hcl : ∀ q ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      q ∈ closure (interior (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)) := by
    intro q hq; rw [closure_interior_rect hu hv]; exact hq
  have hVu : ∀ s ∈ uIcc u₀ u₁,
      HasDerivWithinAt (fun t => GT03.constraintV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ (t,p.2))
        0 (uIcc u₀ u₁) s := by
    intro s hs
    have hd := Calc.hasDerivWithinAt_slice_partialU (p := (s,p.2)) hp.2
      (GT03.differentiableWithinAt_constraintV h ⟨hs,hp.2⟩)
    rwa [(GT03.gt03_constraintPropagation (p := (s,p.2)) h ⟨hs,hp.2⟩ (hcl _ ⟨hs,hp.2⟩)).1] at hd
  have hUv : ∀ t ∈ uIcc v₀ v₁,
      HasDerivWithinAt (fun s => GT03.constraintU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ (p.1,s))
        0 (uIcc v₀ v₁) t := by
    intro t ht
    have hd := Calc.hasDerivWithinAt_slice_partialV (p := (p.1,t)) hp.1
      (GT03.differentiableWithinAt_constraintU h ⟨hp.1,ht⟩)
    rwa [(GT03.gt03_constraintPropagation (p := (p.1,t)) h ⟨hp.1,ht⟩ (hcl _ ⟨hp.1,ht⟩)).2] at hd
  have heV := constant_of_derivWithin_zero
    (fun s hs => (hVu s hs).differentiableWithinAt)
    (fun s hs => (hVu s ⟨hs.1,hs.2.le⟩).derivWithin
      (uniqueDiffOn_uIcc_of_ne hu s ⟨hs.1,hs.2.le⟩))
  have heU := constant_of_derivWithin_zero
    (fun t ht => (hUv t ht).differentiableWithinAt)
    (fun t ht => (hUv t ⟨ht.1,ht.2.le⟩).derivWithin
      (uniqueDiffOn_uIcc_of_ne hv t ⟨ht.1,ht.2.le⟩))
  exact ⟨((heU p.2 hp.2).trans (heU v₀ left_mem_uIcc).symm).trans (hB p.1 hp.1),
    ((heV p.1 hp.1).trans (heV u₀ left_mem_uIcc).symm).trans (hL p.2 hp.2)⟩

end CriticalCollapse.GtCore148
