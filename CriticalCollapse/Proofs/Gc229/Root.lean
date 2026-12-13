module

public import CriticalCollapse.Proofs.Gc229.TopTwo
public import CriticalCollapse.Proofs.Gc229.GcDWide
public import CriticalCollapse.Proofs.Gc217.GcA
public import CriticalCollapse.Proofs.Gc217.ConeDataOne
public import CriticalCollapse.Proofs.Gc226.ConeDataTwo
public import CriticalCollapse.Proofs.Gc226.TopOne
public import CriticalCollapse.Proofs.Ctx202.GaugeFinite

@[expose] public section

/-!
# CTX-GC: gauge conversion near a vertex cone (root theorem)

Source: L.680-693 (statement), L.694-707 (proof). The four clauses use
`Gc217.ctxGc_a` (a), `Gc226.ctxGc_b_topOne` and `Gc229.ctxGc_b_topTwo` (b),
`Gc217.ctxGc_coneData_levelOne` and `Gc226.ctxGc_coneData_levelTwo` (c),
`Gc229.ctxGc_d_levelTwo` and `Ctx202.ctxGc_levelOne_equivalence` (d), combined under one pair of
constants `c, C` depending only on `(K, a, |Λ|, α)` (where `C(K)` depends on
`(K, K₁, M, a, α, |Λ|)`), chosen before `Λ`, the fields and the triangle. The §2.7 setting
supplies `0 < a ≤ 2R`; only `0 ≤ a` is used.
-/

namespace CriticalCollapse.Gc229

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-GC: gauge conversion near a vertex cone between the
model gauge and the local centre-normalised gauge. There are `c, C > 0` depending only on
`(K, a, |Λ|, α)` such that in the §2.7 setting (development with `Λ < 0`, `|Λ| = L`, `0 ≤ a`,
(K) on the region `Δ(0,a)`), for every centre triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region,
with `Ψ = H_c⁻¹∘H_m` (`coneGauge`), `β = α − 1/2`:
(a) `Ψ` is injective, fixes `u₁`, `H_c∘Ψ = H_m`; `Ψ′ ∈ [c,c⁻¹]`, `|Ψ″| ≤ c⁻¹`;
  `[Ψ″]_β ≤ C(1 + [∂_v²r(u₁,·)]_β + [∂_v̄²r̄(u₁,·)]_β)`;
  `|Ψ‴| + [Ψ‴]_β ≤ C(1 + |∂_v³r(u₁,·)| + [∂_v³r(u₁,·)]_β + |∂_v̄³r̄(u₁,·)| + [∂_v̄³r̄(u₁,·)]_β)`;
(b) `top₁ ≤ C(1 + Z₁^cn + [Ψ″]_β)` and `top₂ ≤ C(1 + T^cn + Z₂^cn + |Ψ‴| + [Ψ‴]_β)`;
(c) `‖d^cn‖_{𝒴¹} ≤ C(1 + ‖d‖_{𝒴¹})` and
  `‖d^cn‖_𝒴 ≤ C(1 + ‖d‖_𝒴 + |∂_v³r(u₁,·)|) + C ℓ^{1−β} T^cn`;
(d) if `Ψ‴ ∈ C^β`, `top₂ < ∞` iff (`T^cn` finite, `Z₂^cn < ∞`, `[F^cn″]_β < ∞`); and at level one,
  if `Ψ″ ∈ C^β`, `top₁ < ∞` iff (`Z₁^cn < ∞`, `[F^cn′]_β < ∞`).
Extended (`ℝ≥0∞`) seminorms, no finiteness premise; all derivatives within their closed
domains. -/
theorem ctxGc_gaugeConversion (K a L α : ℝ) (hK : 0 < K) (ha : 0 ≤ a) (hα : 1/2 < α)
    (hα1 : α < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ),
      Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      0 < ℓ → ℓ ≤ 1 → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      -- (a)
      ((InjOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) ∧ coneGauge r u₁ ℓ u₁ = u₁ ∧
        ∀ v ∈ Icc u₁ (u₁+ℓ),
          cnConeRadius r u₁ ℓ (coneGauge r u₁ ℓ v) = modelConeRadius r u₁ v) ∧
      (∀ v ∈ Icc u₁ (u₁+ℓ),
        c ≤ derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ∧
        derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ≤ c⁻¹ ∧
        |derivWithin (derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) (Icc u₁ (u₁+ℓ)) v| ≤ c⁻¹) ∧
      holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
          (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) ≤
        ENNReal.ofReal C * (1 +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 2 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ))) +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
            (iteratedDerivWithin 2 (fun vb => cnField r u₁ ℓ r (u₁,vb))
              (Icc u₁ (u₁+cnConeLength r u₁ ℓ)))) ∧
      supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) +
        holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
          (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) ≤
        ENNReal.ofReal C * (1 +
          supNorm1 (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ))) +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ))) +
          supNorm1 (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
            (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
              (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
            (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
              (Icc u₁ (u₁+cnConeLength r u₁ ℓ))))) ∧
      -- (b)
      (modelTopOne α (centreTriangle u₁ (u₁+ℓ)) Ω r φ ≤
        ENNReal.ofReal C * (1 + zOneCn α Ω r φ u₁ ℓ +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))) ∧
      modelTopTwo α (centreTriangle u₁ (u₁+ℓ)) Ω r φ ≤
        ENNReal.ofReal C * (1 + ENNReal.ofReal (topCn Ω r φ u₁ ℓ) + zTwoCn α Ω r φ u₁ ℓ +
          supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))))) ∧
      -- (c)
      (coneYOneSize α (cnConeLength r u₁ ℓ) (cnConeData r φ u₁ ℓ) ≤
        ENNReal.ofReal C * (1 + coneYOneSize α ℓ (modelConeData φ u₁)) ∧
      coneYSize α (cnConeLength r u₁ ℓ) (cnConeData r φ u₁ ℓ) ≤
        ENNReal.ofReal C * (1 + coneYSize α ℓ (modelConeData φ u₁) +
          supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ)))) +
        ENNReal.ofReal C * ENNReal.ofReal (ℓ^(1-(α-1/2)) * topCn Ω r φ u₁ ℓ)) ∧
      -- (d)
      ((holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
          (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) < ⊤ →
        (modelTopTwo α (centreTriangle u₁ (u₁+ℓ)) Ω r φ < ⊤ ↔
          ((BddAbove (fieldOrderSet 3 (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ).1) ∧
            BddAbove (fieldOrderSet 2 (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ).2.1) ∧
            BddAbove (fieldOrderSet 2 (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ).2.2)) ∧
          zTwoCn α Ω r φ u₁ ℓ < ⊤ ∧
          holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
            (iteratedDerivWithin 2 (cnCentreTrace r φ u₁ ℓ)
              (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) < ⊤))) ∧
      (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
          (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) < ⊤ →
        (modelTopOne α (centreTriangle u₁ (u₁+ℓ)) Ω r φ < ⊤ ↔
          zOneCn α Ω r φ u₁ ℓ < ⊤ ∧
          holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
            (iteratedDerivWithin 1 (cnCentreTrace r φ u₁ ℓ)
              (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) < ⊤))) := by
  obtain ⟨c, Ca, hc, hCa, hA⟩ := Gc217.ctxGc_a K a L α hK hα hα1
  obtain ⟨Cb1, hCb1, hB1⟩ := Gc226.ctxGc_b_topOne K a L α hK ha hα hα1
  obtain ⟨Cb2, hCb2, hB2⟩ := ctxGc_b_topTwo K a L α hK ha hα hα1
  obtain ⟨Cc1, hCc1, hC1⟩ := Gc217.ctxGc_coneData_levelOne K a L α hK hα hα1
  obtain ⟨Cc2, hCc2, hC2⟩ := Gc226.ctxGc_coneData_levelTwo K a L α hK hα hα1
  refine ⟨c, Ca + Cb1 + Cb2 + Cc1 + Cc2, hc, by positivity, ?_⟩
  intro Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  have up : ∀ (Ci : ℝ) (Y : ℝ≥0∞), Ci ≤ Ca + Cb1 + Cb2 + Cc1 + Cc2 →
      ENNReal.ofReal Ci * Y ≤ ENNReal.ofReal (Ca + Cb1 + Cb2 + Cc1 + Cc2) * Y :=
    fun Ci Y h => mul_le_mul (ENNReal.ofReal_le_ofReal h) le_rfl (by positivity) (by positivity)
  obtain ⟨a1, a2, a3, a4⟩ := hA Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  refine ⟨⟨a1, a2, a3.trans (up _ _ (by linarith)), a4.trans (up _ _ (by linarith))⟩,
    ⟨(hB1 Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub).trans (up _ _ (by linarith)),
      (hB2 Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub).trans (up _ _ (by linarith))⟩,
    ⟨(hC1 Λ R d D Ω r φ u₁ ℓ hL hdev hb hℓ hℓ1 hsub).trans (up _ _ (by linarith)),
      (hC2 Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub).trans
        (add_le_add (up _ _ (by linarith)) (up _ _ (by linarith)))⟩,
    fun hG3 => ctxGc_d_levelTwo hΛ ⟨hα, hα1⟩ hdev hℓ hsub hG3,
    fun _ => ctxGc_levelOne_equivalence hΛ hα1 hdev hℓ hsub⟩

end CriticalCollapse.Gc229
