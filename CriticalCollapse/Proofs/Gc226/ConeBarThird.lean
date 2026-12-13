module

public import CriticalCollapse.Proofs.Gc217.GcA
public import CriticalCollapse.Proofs.Loc4D3.WordCalculus
public import CriticalCollapse.Proofs.C3Gauge.Normalized

@[expose] public section

/-!
# CTX-GC(c), bridge: `sup|∂_v̄³ r̄(u₁,·)| ≤ T^cn`

Source: L.691 and L.706 (step 5: `|χ‴| ≤ C(|∂_v³r(u₁,·)| + T^cn)`),
L.71 (`T` is the sum of the exact third-radius and second lapse/scalar sup norms, represented by
`Ctx202.topCn` = `Loc4Tame157.topTripleNorm 2` of `Ctx202.cnTriple` on the barred `(ρ,t)` domain).
The barred vertex cone `ū = u₁` is the edge `t − ρ = u₁` of `Δ_J`, along which
`d/dv̄ = ½(∂_ρ + ∂_t)`; the third derivative is the third Fréchet derivative applied to
`(½,½)` three times, a convex combination of the eight exact-order-3 coordinate partials.
-/

namespace CriticalCollapse.Gc226

open Set ZClass CtxGs187 Ctx202 CentreExt BdBondi Loc4 Loc4b
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- CTX-GC(c), calculus step: along an affine line `γ` with
velocity `v` mapping `[a,b]` into `S`, the within-interval derivatives of `F ∘ γ` are the
within-domain Fréchet derivatives of `F` applied to `v`, up to the classical order of `F`. -/
theorem line_iteratedDerivWithin {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {n : ℕ}
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ n F S) {a b : ℝ} (hab : a < b)
    {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hγ : ∀ s, HasDerivAt γ v s) (hmap : MapsTo γ (Icc a b) S) :
    ∀ k ≤ n, ∀ s ∈ Icc a b,
      iteratedDerivWithin k (F ∘ γ) (Icc a b) s = iteratedFDerivWithin ℝ k F S (γ s) (fun _ => v) := by
  intro k
  induction k with
  | zero =>
    intro _ s _
    simp only [iteratedDerivWithin_zero, Function.comp_apply, iteratedFDerivWithin_zero_apply]
  | succ k ih =>
    intro hk s hs
    have hlt : (k : WithTop ℕ∞) < (n : WithTop ℕ∞) := by exact_mod_cast (Nat.lt_of_succ_le hk)
    have heq : EqOn (iteratedDerivWithin k (F ∘ γ) (Icc a b))
        (fun s => iteratedFDerivWithin ℝ k F S (γ s) (fun _ => v)) (Icc a b) :=
      fun t ht => ih (by omega) t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq hs)]
    have hd := hF.differentiableOn_iteratedFDerivWithin hlt hS
    have h1 := ((hd _ (hmap hs)).hasFDerivWithinAt).comp_hasDerivWithinAt s
      (hγ s).hasDerivWithinAt hmap
    have h2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ
      (fun _ => v)).hasFDerivAt.comp_hasDerivWithinAt s h1
    have h3 : HasDerivWithinAt (fun s => iteratedFDerivWithin ℝ k F S (γ s) (fun _ => v))
        ((fderivWithin ℝ (iteratedFDerivWithin ℝ k F S) S (γ s)) v (fun _ => v)) (Icc a b) s := h2
    rw [h3.derivWithin (uniqueDiffOn_Icc hab s hs), iteratedFDerivWithin_succ_apply_left]
    rfl

/-- CTX-GC(c), multilinear step: an order-3 field derivative
applied three times to the diagonal direction `(½,½)` is bounded by the exact-order-3 norm. -/
theorem diag_third_le_orderNorm {S : Set (ℝ × ℝ)} (hc : IsCompact S) (hS : UniqueDiffOn ℝ S)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 3 F S) {p : ℝ × ℝ} (hp : p ∈ S) :
    |iteratedFDerivWithin ℝ 3 F S p (fun _ => ((1/2 : ℝ), (1/2 : ℝ)))| ≤ fieldOrderNorm 3 S F := by
  have hv : ((1/2 : ℝ), (1/2 : ℝ)) = ∑ j : Fin 2, (1/2 : ℝ) • coordDir j := by
    simp [coordDir, Fin.sum_univ_two]
  rw [hv, ContinuousMultilinearMap.map_sum]
  simp only [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have hb : ∀ r : Fin 3 → Fin 2,
      |(1/2 : ℝ)^3 * iteratedFDerivWithin ℝ 3 F S p (fun i => coordDir (r i))| ≤
        (1/8 : ℝ) * fieldOrderNorm 3 S F := by
    intro r
    have h := Loc4D3.abs_fieldPartial_le_orderNorm hc hS hF hp r
    unfold fieldPartial at h
    rw [abs_mul]
    norm_num
    linarith
  calc _ ≤ ∑ r : Fin 3 → Fin 2,
        |(1/2 : ℝ)^3 * iteratedFDerivWithin ℝ 3 F S p (fun i => coordDir (r i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin 3 → Fin 2, (1/8 : ℝ) * fieldOrderNorm 3 S F := Finset.sum_le_sum fun r _ => hb r
    _ = fieldOrderNorm 3 S F := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        norm_num
        ring

/-- CTX-GC(c), bridge `|∂_v̄³ r̄(u₁,·)| ≤ T^cn`: in the
§2.7 setting (development, `Λ < 0`), for every centre triangle `Δ(u₁,u₁+ℓ)` in the region, the
within-interval third derivative of the barred cone radius `r̄(u₁,·)` on the barred cone
interval `[u₁,Ψ(u₁+ℓ)]` is bounded pointwise by the centre-normalised top norm `T^cn`. -/
theorem coneBar_third_le_topCn {Λ R a u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    ∀ w ∈ Icc u₁ (u₁+cnConeLength r u₁ ℓ),
      |iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
          (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) w| ≤ topCn Ω r φ u₁ ℓ := by
  obtain ⟨hlen, htri, -, hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  set δ := cnConeLength r u₁ ℓ with hδdef
  have hE : rhoTDomain (cnNullDomain r u₁ ℓ) = deltaJ u₁ δ := by
    rw [htri]
    exact C3Gauge.loc4Gauge_deltaJ _ _
  set X := cnTriple Ω r φ u₁ ℓ with hXdef
  have hS := uniqueDiffOn_deltaJ u₁ hlen
  have hc := isCompact_deltaJ u₁ δ
  have hX1 : ContDiffOn ℝ 3 X.1 (deltaJ u₁ δ) := hclass.1
  let γ : ℝ → ℝ × ℝ := fun s => ((s - u₁)/2, (s + u₁)/2)
  have hγ : ∀ s, HasDerivAt γ ((1/2 : ℝ), (1/2 : ℝ)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (s - u₁)/2) (1/2) s := by
      simpa using ((hasDerivAt_id s).sub_const u₁).div_const 2
    have h2 : HasDerivAt (fun s : ℝ => (s + u₁)/2) (1/2) s := by
      simpa using ((hasDerivAt_id s).add_const u₁).div_const 2
    exact h1.prodMk h2
  have hmap : MapsTo γ (Icc u₁ (u₁+δ)) (deltaJ u₁ δ) := by
    intro s hs
    simp only [γ, deltaJ]
    show _ ∧ _
    refine ⟨by linarith [hs.1], by linarith [hs.2], by linarith, by linarith [hs.2]⟩
  have hfun : (fun vb => cnField r u₁ ℓ r (u₁,vb)) = X.1 ∘ γ := by
    funext s
    simp only [hXdef, cnTriple, Function.comp_apply, pullbackRhoT, rhoTInv, γ]
    congr 1
    ext <;> ring
  have hab : u₁ < u₁+δ := by linarith
  intro w hw
  rw [hfun, line_iteratedDerivWithin hS hX1 hab hγ hmap 3 le_rfl w hw]
  have h3 := diag_third_le_orderNorm hc hS hX1 (hmap hw)
  have htop : fieldOrderNorm 3 (deltaJ u₁ δ) X.1 ≤ topCn Ω r φ u₁ ℓ := by
    unfold topCn Loc4Tame157.topTripleNorm
    rw [hE, ← hXdef]
    linarith [fieldOrderNorm_nonneg 2 (deltaJ u₁ δ) X.2.1,
      fieldOrderNorm_nonneg 2 (deltaJ u₁ δ) X.2.2]
  exact h3.trans htop

end CriticalCollapse.Gc226
