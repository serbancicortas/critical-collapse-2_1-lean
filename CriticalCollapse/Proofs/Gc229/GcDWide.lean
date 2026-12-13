module

public import CriticalCollapse.Proofs.Gc229.ScaleClass
public import CriticalCollapse.Proofs.Gc226.GcD

@[expose] public section

/-!
# CTX-GC(d), level two, for every centre triangle

Source: L.692-697: if `Ψ‴ ∈ C^β`, finiteness of `top₂` and of
`(T^cn, Z₂^cn, [F″]_β)` are equivalent. This removes the extra width premise
`Ψ(u₁+ℓ) − u₁ ≤ 1` of `Gc226.ctxGc_d_levelTwo_smallWidth`: the forward geometry step uses the
dilation-invariant `Gc229.zTwo_finite_of_scalar` in place of the width-`≤ 1` result.
-/

namespace CriticalCollapse.Gc229

open Set ZClass CtxGs187 Ctx202 CentreExt BdBondi Loc4 Loc4b ReadyD179 Cext206
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-GC(d), level two, forward direction, no width condition:
in the §2.7 setting (development, `Λ < 0`), for a centre triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ`, in the
region, finite model `top₂` gives finite `Z₂^cn` and finite `[F^cn″]_β`. -/
theorem ctxGc_d_levelTwo_forward {Λ R a u₁ ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hfin : modelTopTwo α (centreTriangle u₁ (u₁+ℓ)) Ω r φ < ⊤) :
    zTwoCn α Ω r φ u₁ ℓ < ⊤ ∧
      holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
        (iteratedDerivWithin 2 (cnCentreTrace r φ u₁ ℓ)
          (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) < ⊤ := by
  obtain ⟨hlen, htri, -, hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hE : rhoTDomain (cnNullDomain r u₁ ℓ) = deltaJ u₁ (cnConeLength r u₁ ℓ) := by
    rw [htri]
    exact C3Gauge.loc4Gauge_deltaJ _ _
  have hzeq : zTwoCn α Ω r φ u₁ ℓ =
      zTwo α (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ) := by
    unfold zTwoCn CtxSmall.levelTwoSize zTwo
    rw [Znorm186.weightedSize_eq_zTop, Znorm186.weightedSize_eq_zTop,
      Znorm186.weightedSize_eq_zTop]
  have hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := ctxNear_normalizedScalarTwo_finite hdev hℓ hQD ⟨hα.1.le, hα.2.le⟩ hfin
  rw [hE] at hs
  have hz := zTwo_finite_of_scalar hlen hα.1 hα.2 hclass hs
  refine ⟨?_, ctxNear_centreTrace_holder_finite hlen hclass hz.ne⟩
  rw [hzeq, hE]
  exact hz

/-- Graph node CTX-GC(d), level two, with no width condition: in the §2.7
setting (development, `Λ < 0`), for every centre triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ`, in the region,
if `Ψ‴ ∈ C^β` then `top₂ < ∞` iff `T^cn` is finite (its three exact-order sets are bounded),
`Z₂^cn < ∞` and `[F^cn″]_β < ∞`, `F^cn(t̄) = φ̄(t̄,t̄)`. -/
theorem ctxGc_d_levelTwo {Λ R a u₁ ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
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
  have hS := uniqueDiffOn_deltaJ u₁ hlen
  have hc := isCompact_deltaJ u₁ (cnConeLength r u₁ ℓ)
  have hT : BddAbove (fieldOrderSet 3 (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ).1) ∧
      BddAbove (fieldOrderSet 2 (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ).2.1) ∧
      BddAbove (fieldOrderSet 2 (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ).2.2) := by
    rw [hE]
    exact ⟨Loc4D3.bddAbove_fieldOrderSet hc hS hclass.1,
      Loc4D3.bddAbove_fieldOrderSet hc hS hclass.2.1,
      Loc4D3.bddAbove_fieldOrderSet hc hS hclass.2.2.1⟩
  constructor
  · intro hfin
    obtain ⟨hz, hF⟩ := ctxGc_d_levelTwo_forward hΛ hα hdev hℓ hsub hfin
    exact ⟨hT, hz, hF⟩
  · rintro ⟨-, hz, -⟩
    exact Gc226.ctxGc_d_levelTwo_reverse hα hdev hℓ hsub hG3 hz

end CriticalCollapse.Gc229
