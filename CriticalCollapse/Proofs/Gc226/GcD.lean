module

public import CriticalCollapse.Proofs.Cext206.Qualitative
public import CriticalCollapse.Proofs.Cext206.TraceHolder
public import CriticalCollapse.Proofs.Loc4D3.WordCalculus
public import CriticalCollapse.Proofs.Znorm186.WordSizes
public import CriticalCollapse.Proofs.C3Gauge.Normalized

@[expose] public section

/-!
# CTX-GC(d), level two, on normalised triangles of width `≤ 1`

Source: L.692-697: if `Ψ‴ ∈ C^β`, finiteness of `top₂` and of
`(T^cn, Z₂^cn, [F″]_β)` are equivalent. The proof uses
`Cext206.ctxGc_actual_qualitative_equivalence` (whose forward direction derives normalised
`Z₂` from the source equations through C3X-DS, which needs normalised width `≤ 1`) and
`Cext206.ctxNear_centreTrace_holder_finite` (`[F″]_β ≤ Z₂`). `T^cn` is `Ctx202.topCn`,
a sum of three real suprema; its finiteness is the boundedness of the three exact-order sets.
-/

namespace CriticalCollapse.Gc226

open Set ZClass CtxGs187 Ctx202 CentreExt BdBondi Loc4 Loc4b ReadyD179 Cext206
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- CTX-GC(d), level two, under the extra width condition
`Ψ(u₁+ℓ) − u₁ ≤ 1`: in the §2.7 setting
(development, `Λ < 0`, `0 ≤ a`, (K) on the region), for a centre triangle `Δ(u₁,u₁+ℓ)`,
`0 < ℓ ≤ 1`, in the region, if `Ψ‴ ∈ C^β` then `top₂ < ∞` iff `T^cn` is finite (its three
exact-order sets are bounded), `Z₂^cn < ∞` and `[F^cn″]_β < ∞`, `F^cn(t̄) = φ̄(t̄,t̄)`. -/
theorem ctxGc_d_levelTwo_smallWidth {Λ R a K u₁ ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 ≤ a) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hδ1 : cnConeLength r u₁ ℓ ≤ 1)
    (hG3 : holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) < ⊤) :
    modelTopTwo α (centreTriangle u₁ (u₁+ℓ)) Ω r φ < ⊤ ↔
      ((BddAbove (fieldOrderSet 3 (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ).1) ∧
        BddAbove (fieldOrderSet 2 (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ).2.1) ∧
        BddAbove (fieldOrderSet 2 (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ).2.2)) ∧
      zTwoCn α Ω r φ u₁ ℓ < ⊤ ∧
      holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
        (iteratedDerivWithin 2 (cnCentreTrace r φ u₁ ℓ) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) < ⊤) := by
  obtain ⟨hlen, htri, -, hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hE : rhoTDomain (cnNullDomain r u₁ ℓ) = deltaJ u₁ (cnConeLength r u₁ ℓ) := by
    rw [htri]
    exact C3Gauge.loc4Gauge_deltaJ _ _
  have hzeq : zTwoCn α Ω r φ u₁ ℓ =
      zTwo α (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ) := by
    unfold zTwoCn CtxSmall.levelTwoSize zTwo
    rw [Znorm186.weightedSize_eq_zTop, Znorm186.weightedSize_eq_zTop,
      Znorm186.weightedSize_eq_zTop]
  have hS := uniqueDiffOn_deltaJ u₁ hlen
  have hc := isCompact_deltaJ u₁ (cnConeLength r u₁ ℓ)
  have hT : BddAbove (fieldOrderSet 3 (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ).1) ∧
      BddAbove (fieldOrderSet 2 (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ).2.1) ∧
      BddAbove (fieldOrderSet 2 (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ).2.2) := by
    rw [hE]
    exact ⟨Loc4D3.bddAbove_fieldOrderSet hc hS hclass.1,
      Loc4D3.bddAbove_fieldOrderSet hc hS hclass.2.1,
      Loc4D3.bddAbove_fieldOrderSet hc hS hclass.2.2.1⟩
  have heqv := ctxGc_actual_qualitative_equivalence hΛ ha hα hdev hb hℓ hℓ1 hsub hδ1
  constructor
  · intro hfin
    have hz := (heqv.mp hfin).1
    refine ⟨hT, hzeq ▸ hz, ?_⟩
    rw [hE] at hz
    exact ctxNear_centreTrace_holder_finite hlen hclass hz.ne
  · rintro ⟨-, hz, -⟩
    exact heqv.mpr ⟨hzeq ▸ hz, hG3⟩

/-- CTX-GC(d), level two, centre-normalised → model
direction, with no width condition: in the §2.7 setting (development, `Λ < 0`), for a centre
triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ`, in the region, if `Ψ‴ ∈ C^β` and `Z₂^cn < ∞` then `top₂ < ∞`. -/
theorem ctxGc_d_levelTwo_reverse {Λ R a u₁ ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hG3 : holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) < ⊤)
    (hz : zTwoCn α Ω r φ u₁ ℓ < ⊤) :
    modelTopTwo α (centreTriangle u₁ (u₁+ℓ)) Ω r φ < ⊤ := by
  have hzeq : zTwoCn α Ω r φ u₁ ℓ =
      zTwo α (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ) := by
    unfold zTwoCn CtxSmall.levelTwoSize zTwo
    rw [Znorm186.weightedSize_eq_zTop, Znorm186.weightedSize_eq_zTop,
      Znorm186.weightedSize_eq_zTop]
  exact ctxGc_modelTopTwo_finite_of_normalized hdev hℓ (fun p hp => (hsub hp).2.2.2) hα hG3
    (hzeq ▸ hz)

end CriticalCollapse.Gc226
