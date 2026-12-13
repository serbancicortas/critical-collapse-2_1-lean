module

public import CriticalCollapse.Proofs.CtxGs187.Carriers
public import CriticalCollapse.Proofs.CextO2.FarStep

@[expose] public section

/-! Level-one tools for CTX-STRIP: Lipschitz-to-Hölder on edges,
first-order bottom-edge transfer from the `(ρ,t)` partials, and the HOL-to-`top₁` bridge. -/

namespace CriticalCollapse.CtxGs187

open Set CentreExt CextO CextO2 CtxHol ZClass DoubleNull Loc4b
open scoped ENNReal

/-- Graph node CTX-STRIP: a function with derivative bounded by `B` on
`[v₀,v₁]` has `γ`-Hölder seminorm at most `B (v₁-v₀)^{1-γ}` there. -/
theorem holderSemi1_le_of_deriv_bound {v₀ v₁ γ B : ℝ} {g g' : ℝ → ℝ}
    (hγ1 : γ ≤ 1) (hB : 0 ≤ B)
    (hd : ∀ t ∈ Icc v₀ v₁, HasDerivWithinAt g (g' t) (Icc v₀ v₁) t)
    (hb : ∀ t ∈ Icc v₀ v₁, |g' t| ≤ B) :
    holderSemi1 γ (Icc v₀ v₁) g ≤ ENNReal.ofReal (B*(v₁-v₀)^(1-γ)) := by
  apply holderSemi1_le_of_pair_bound
  intro x hx y hy hxy
  have hm := (convex_Icc v₀ v₁).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht) hx hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
  have hpos : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hlen : |x-y| ≤ v₁-v₀ := abs_sub_le_iff.mpr
    ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  have hsplit : |x-y| = |x-y|^(1-γ) * |x-y|^γ := by
    rw [← Real.rpow_add hpos]; simp
  have hm' : |g y - g x| ≤ B*|y-x| := hm
  rw [abs_sub_comm (g y), abs_sub_comm y] at hm'
  calc |g x - g y| ≤ B*|x-y| := hm'
    _ = B*(|x-y|^(1-γ) * |x-y|^γ) := by rw [← hsplit]
    _ ≤ B*((v₁-v₀)^(1-γ) * |x-y|^γ) := by
        gcongr
    _ = B*(v₁-v₀)^(1-γ)*|x-y|^γ := by ring

/-- The first tangential derivative of a horizontal trace is the within-domain `u` partial. -/
theorem firstWithin_horizontalTrace {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {v : ℝ} (hI : UniqueDiffOn ℝ I)
    (hf : DifferentiableOn ℝ f D) (hmap : ∀ x ∈ I, (x,v) ∈ D) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin 1 (fun u => f (u,v)) I x = partialU D f (x,v) := by
  have hline : HasDerivWithinAt (fun u : ℝ => ((u,v) : ℝ × ℝ)) (1,0) I x := by
    simpa using ((hasDerivAt_id x).prodMk (hasDerivAt_const x v)).hasDerivWithinAt
  have hd := (hf _ (hmap x hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x hline hmap
  rw [iteratedDerivWithin_one]
  exact hd.derivWithin (hI x hx)

/-- The null `u` partial in terms of the `(ρ,t)` partials of the pullback:
`∂_u f = (∂_t F - ∂_ρ F)/2` at `rhoTMap p`. -/
theorem partialU_eq_rhoT {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : DifferentiableOn ℝ f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D f p = (partialV (rhoTDomain D) (pullbackRhoT f) (rhoTMap p) -
      partialU (rhoTDomain D) (pullbackRhoT f) (rhoTMap p))/2 := by
  have hq : rhoTMap p ∈ rhoTDomain D := by
    change rhoTInv (rhoTMap p) ∈ D; rw [rhoTInv_rhoTMap]; exact hp
  have hE := uniqueDiffOn_rhoTDomain hD _ hq
  have hdf : DifferentiableWithinAt ℝ f D (rhoTInv (rhoTMap p)) := by
    rw [rhoTInv_rhoTMap]; exact hf p hp
  rw [partialU_pullbackRhoT hE hdf, partialV_pullbackRhoT hE hdf, rhoTInv_rhoTMap]
  ring

/-- Graph node CTX-STRIP, bottom-edge transfer at level one: `γ`-Hölder bounds
of both first `(ρ,t)` partials transfer to the first tangential derivative on a horizontal edge. -/
theorem horizontal_first_holder_of_canonical {D A : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {v γ C : ℝ}
    (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I)
    (hf : DifferentiableOn ℝ f D) (hmap : ∀ x ∈ I, (x,v) ∈ D)
    (hA : ∀ x ∈ I, rhoTMap (x,v) ∈ A) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hρ : holderSemi γ A (partialU (rhoTDomain D) (pullbackRhoT f)) ≤ ENNReal.ofReal C)
    (ht : holderSemi γ A (partialV (rhoTDomain D) (pullbackRhoT f)) ≤ ENNReal.ofReal C) :
    holderSemi1 γ I (iteratedDerivWithin 1 (fun u => f (u,v)) I) ≤ ENNReal.ofReal C := by
  apply holderSemi1_le_of_pair_bound
  intro x hx y hy _
  rw [firstWithin_horizontalTrace hI hf hmap hx, firstWithin_horizontalTrace hI hf hmap hy,
    partialU_eq_rhoT hD hf (hmap x hx), partialU_eq_rhoT hD hf (hmap y hy)]
  have hreal : ∀ {g : ℝ × ℝ → ℝ}, holderSemi γ A g ≤ ENNReal.ofReal C →
      |g (rhoTMap (x,v)) - g (rhoTMap (y,v))| ≤ C*|x-y|^γ := by
    intro g hg
    have hfin := (hg.trans_lt ENNReal.ofReal_lt_top).ne
    have hr : (holderSemi γ A g).toReal ≤ C := by
      simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
    exact (abs_sub_le_holderSemi hfin (hA x hx) (hA y hy)).trans
      (mul_le_mul hr (Real.rpow_le_rpow (zDist_nonneg _ _) (rhoTMap_horizontal_distance x y v) hγ)
        (Real.rpow_nonneg (zDist_nonneg _ _) _) hC)
  have h1 := hreal hρ
  have h2 := hreal ht
  have he : (partialV (rhoTDomain D) (pullbackRhoT f) (rhoTMap (x,v)) -
        partialU (rhoTDomain D) (pullbackRhoT f) (rhoTMap (x,v)))/2 -
      (partialV (rhoTDomain D) (pullbackRhoT f) (rhoTMap (y,v)) -
        partialU (rhoTDomain D) (pullbackRhoT f) (rhoTMap (y,v)))/2 =
      ((partialV (rhoTDomain D) (pullbackRhoT f) (rhoTMap (x,v)) -
        partialV (rhoTDomain D) (pullbackRhoT f) (rhoTMap (y,v))) -
       (partialU (rhoTDomain D) (pullbackRhoT f) (rhoTMap (x,v)) -
        partialU (rhoTDomain D) (pullbackRhoT f) (rhoTMap (y,v))))/2 := by ring
  rw [he, abs_div, abs_two]
  have := abs_sub _ _ |>.trans (add_le_add h2 h1)
  linarith

/-- Graph node CTX-STRIP, HOL-to-`top₁` bridge: HOL's unweighted level-one
Hölder size controls the model `top₁` (the weighted scalar part costs `1+√d+√w`). -/
theorem topOne_le_hol {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {α d w : ℝ}
    (hd : ∀ x ∈ rhoTDomain Q, ∀ y ∈ rhoTDomain Q, zDist x y ≤ d)
    (hw : ∀ x ∈ rhoTDomain Q, x.1 ≤ w) :
    modelTopOne α Q Ω2 r φ ≤
      ENNReal.ofReal (1+Real.sqrt d+Real.sqrt w) * interiorHolder 1 α Q Ω2 r φ := by
  let S := rhoTDomain Q
  let A := ENNReal.ofReal (1+Real.sqrt d+Real.sqrt w)
  let F := pullbackRhoT φ
  let W := pullbackRhoT (fun p => Real.log (Ω2 p))
  let Rr := pullbackRhoT r
  let Hφ := c3xHolderDerivativeSize 1 α S F
  let Hω := c3xHolderDerivativeSize 1 (α-1/2) S W
  let Hr := c3xHolderDerivativeSize 2 (α-1/2) S Rr
  have hA : 1 ≤ A := by
    change (1:ℝ≥0∞) ≤ ENNReal.ofReal _
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.sqrt_nonneg d, Real.sqrt_nonneg w])
  have w1 : ∀ (β : ℝ) (G : ℝ × ℝ → ℝ) (b : Bool),
      holderSemi β S (pd S b G) ≤ c3xHolderDerivativeSize 1 β S G := by
    intro β G b
    unfold c3xHolderDerivativeSize
    refine le_trans (le_of_eq ?_) (le_iSup (fun e : Fin 1 → Bool => holderSemi β S
      ((List.ofFn e).foldr (fun b g => pd S b g) G)) ![b])
    simp [List.ofFn_succ]
  have w2 : ∀ (β : ℝ) (G : ℝ × ℝ → ℝ) (b c : Bool),
      holderSemi β S (pd S b (pd S c G)) ≤ c3xHolderDerivativeSize 2 β S G := by
    intro β G b c
    unfold c3xHolderDerivativeSize
    refine le_trans (le_of_eq ?_) (le_iSup (fun e : Fin 2 → Bool => holderSemi β S
      ((List.ofFn e).foldr (fun b g => pd S b g) G)) ![b, c])
    simp [List.ofFn_succ]
  have hφ : ∀ b : Bool, zSemi α S (pd S b F) ≤ A*Hφ := fun b =>
    (zSemi_le_holderSemi hd hw).trans (by gcongr; exact w1 α F b)
  have hφ' : max (zSemi α S (partialU S F)) (zSemi α S (partialV S F)) ≤ A*Hφ :=
    max_le (hφ true) (hφ false)
  have hω' : max (holderSemi (α-1/2) S (partialU S W)) (holderSemi (α-1/2) S (partialV S W)) ≤
      A*Hω := by
    have h : Hω ≤ A*Hω := by
      calc Hω = 1*Hω := by simp
        _ ≤ A*Hω := by gcongr
    exact max_le ((w1 _ W true).trans h) ((w1 _ W false).trans h)
  have hr' : max (max (holderSemi (α-1/2) S (partialU S (partialU S Rr)))
      (holderSemi (α-1/2) S (partialU S (partialV S Rr))))
      (holderSemi (α-1/2) S (partialV S (partialV S Rr))) ≤ A*Hr := by
    have h : Hr ≤ A*Hr := by
      calc Hr = 1*Hr := by simp
        _ ≤ A*Hr := by gcongr
    exact max_le (max_le ((w2 _ Rr true true).trans h) ((w2 _ Rr true false).trans h))
      ((w2 _ Rr false false).trans h)
  change topOne α S W Rr F ≤ A*(Hφ+Hω+Hr)
  unfold topOne
  calc _ ≤ A*Hφ + A*Hω + A*Hr := add_le_add (add_le_add hφ' hω') hr'
    _ = _ := by simp only [mul_add]

end CriticalCollapse.CtxGs187
