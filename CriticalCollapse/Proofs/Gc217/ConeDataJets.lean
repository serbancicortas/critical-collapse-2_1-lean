module

public import CriticalCollapse.Proofs.Gc217.ConeInverseTwo

@[expose] public section

/-!
# Jets of `d` and `d^cn = d∘χ̃` on the vertex cone (CTX-GC(c))

Source: L.690-691, L.705-707 (steps 5-6): `(d∘χ)′ = d′(χ)χ′`,
`(d∘χ)″ = d″(χ)χ′² + d′(χ)χ″`; `d = φ(u₁,·)`, so `d′ = ∂_vφ(u₁,·)` and `|d′| ≤ K` by (K).
-/

namespace CriticalCollapse.Gc217

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull
open scoped ENNReal

/-- CTX-GC(c), model datum: `d = φ(u₁,u₁+·)` is `C²` on `[0,ℓ]`
and `d′ = ∂_vφ(u₁,u₁+·)`, so `|d′| ≤ K` by the scalar bound in (K). -/
theorem coneModel_scalar {Λ R a K u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    ContDiffOn ℝ 2 (modelConeData φ u₁) (Icc 0 ℓ) ∧
    ∀ x ∈ Icc 0 ℓ, |derivWithin (modelConeData φ u₁) (Icc 0 ℓ) x| ≤ K := by
  have hs := hdev.2.2.2.2.2.1
  have hmT : ∀ x ∈ Icc (0:ℝ) ℓ, (u₁, u₁+x) ∈ centreTriangle u₁ (u₁+ℓ) := fun x hx =>
    ⟨le_rfl, by linarith [hx.1], by linarith [hx.2]⟩
  have hmD : MapsTo (fun x : ℝ => (u₁, u₁+x)) (Icc 0 ℓ) D := fun x hx => (hsub (hmT x hx)).2.2.2
  have hdm : ContDiffOn ℝ 2 (modelConeData φ u₁) (Icc 0 ℓ) :=
    hs.2.2.2.2.1.comp (contDiffOn_const.prodMk (contDiffOn_const.add contDiffOn_id)) hmD
  refine ⟨hdm, ?_⟩
  intro x hx
  have hline : HasDerivWithinAt (fun x : ℝ => (u₁, u₁+x)) ((0:ℝ),(1:ℝ)) (Icc 0 ℓ) x :=
    (hasDerivWithinAt_const x _ u₁).prodMk ((hasDerivWithinAt_id x _).const_add u₁)
  have hφd := (hs.2.2.2.2.1.differentiableOn (by norm_num) _ (hmD hx)).hasFDerivWithinAt
  have hh : HasDerivWithinAt (modelConeData φ u₁) (partialV D φ (u₁, u₁+x)) (Icc 0 ℓ) x :=
    hφd.comp_hasDerivWithinAt x hline hmD
  rw [hh.derivWithin (uniqueDiffOn_Icc hℓ x hx)]
  have hsc := hb.scalar _ (hsub (hmT x hx))
  linarith [abs_nonneg (partialU D φ (u₁, u₁+x))]

/-- CTX-GC(c), first and second chain rules for
`d^cn = d ∘ χ̃` on `[0,len]`: `(d^cn)′ = d′(χ̃)q` and `(d^cn)″ = d″(χ̃)q² + d′(χ̃)q₂`, with
`q = Ψ′(χ)⁻¹`, `q₂ = −Ψ″(χ)q³` (within-interval derivatives). -/
theorem coneData_chain {Λ R a K u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    let Ψ := coneGauge r u₁ ℓ
    let I := Icc u₁ (u₁+ℓ)
    let χ := Function.invFunOn Ψ I
    let len := cnConeLength r u₁ ℓ
    let χt := fun x => χ (u₁+x) - u₁
    let q := fun x => (derivWithin Ψ I (χ (u₁+x)))⁻¹
    let q2 := fun x => -(derivWithin (derivWithin Ψ I) I (χ (u₁+x))) * (q x)^3
    let dm := modelConeData φ u₁
    let dc := cnConeData r φ u₁ ℓ
    (∀ x ∈ Icc 0 len, iteratedDerivWithin 1 dc (Icc 0 len) x =
      iteratedDerivWithin 1 dm (Icc 0 ℓ) (χt x) * q x) ∧
    (∀ x ∈ Icc 0 len, iteratedDerivWithin 2 dc (Icc 0 len) x =
      iteratedDerivWithin 2 dm (Icc 0 ℓ) (χt x) * q x ^ 2 +
        iteratedDerivWithin 1 dm (Icc 0 ℓ) (χt x) * q2 x) := by
  intro Ψ I χ len χt q q2 dm dc
  obtain ⟨hlen0, -, -, hmap, hdc, hχd, -, -, -⟩ := coneInverse_facts hdev hb hℓ hsub
  obtain ⟨hqd, -, -⟩ := coneInverse_second hdev hb hℓ hsub
  obtain ⟨hdm, -⟩ := coneModel_scalar hdev hb hℓ hsub
  have hU := uniqueDiffOn_Icc hlen0
  have hUl := uniqueDiffOn_Icc hℓ
  have hd1 : DifferentiableOn ℝ (iteratedDerivWithin 1 dm (Icc 0 ℓ)) (Icc 0 ℓ) :=
    hdm.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hUl
  have hfirst : ∀ x ∈ Icc 0 len, HasDerivWithinAt dc
      (iteratedDerivWithin 1 dm (Icc 0 ℓ) (χt x) * q x) (Icc 0 len) x := by
    intro x hx
    have hdmd := ((hdm.differentiableOn (by norm_num)) _ (hmap hx)).hasDerivWithinAt
    have hcomp := hdmd.comp x (hχd x hx) hmap
    have hcg := hcomp.congr (fun y hy => hdc y hy) (hdc x hx)
    rw [iteratedDerivWithin_one]
    exact hcg
  have hE : EqOn (iteratedDerivWithin 1 dc (Icc 0 len))
      (fun x => iteratedDerivWithin 1 dm (Icc 0 ℓ) (χt x) * q x) (Icc 0 len) := by
    intro x hx
    rw [iteratedDerivWithin_one]
    exact (hfirst x hx).derivWithin (hU x hx)
  refine ⟨fun x hx => hE hx, ?_⟩
  intro x hx
  rw [iteratedDerivWithin_succ, derivWithin_congr hE (hE hx)]
  have h2 : HasDerivWithinAt (iteratedDerivWithin 1 dm (Icc 0 ℓ))
      (iteratedDerivWithin 2 dm (Icc 0 ℓ) (χt x)) (Icc 0 ℓ) (χt x) := by
    have h2 := (hd1 _ (hmap hx)).hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at h2
    exact h2
  have hc := (h2.comp x (hχd x hx) hmap).mul (hqd x hx)
  refine (hc.derivWithin (hU x hx)).trans ?_
  simp only [Function.comp_apply]
  ring

end CriticalCollapse.Gc217
