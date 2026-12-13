module

public import CriticalCollapse.Proofs.Gc226.RadiusCore

@[expose] public section

/-!
# CTX-GC(b), first bullet: `top₁ ≤ C(K)(1 + Z₁^cn + [Ψ″]_β)`

Source: L.687 (statement), L.698-701 (proof). Carriers: the
`CtxGs187.modelTopOne` (`top₁` of the model fields on the closed model triangle, `(ρ,t)`
within-domain derivatives), `Ctx202.zOneCn` (extended `Z₁` of the centre-normalised fields) and
`ZClass.holderSemi1` (`[Ψ″]_β` on `[u₁,u₁+ℓ]`).
-/

namespace CriticalCollapse.Gc226

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull Gc217
open scoped ENNReal

/-- CTX-GC(b), radius part of `top₁`: there is
`C > 0` depending only on `(K,a,|Λ|,α)` such that in the §2.7 setting, for every centre triangle
`Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, every second `(ρ,t)` partial of the model radius
satisfies `[∂²r]_β ≤ C(1 + Z₁^cn + [Ψ″]_β)` (extended norms, no finiteness premise). -/
theorem ctxGc_b_radiusSecond (K a L α : ℝ) (hK : 0 < K) (ha : 0 ≤ a) (hα : 1/2 < α)
    (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ),
      Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      0 < ℓ → ℓ ≤ 1 → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      ∀ a' b' : Bool,
        holderSemi (α-1/2) (rhoTDomain (centreTriangle u₁ (u₁+ℓ)))
            (pd (rhoTDomain (centreTriangle u₁ (u₁+ℓ))) a'
              (pd (rhoTDomain (centreTriangle u₁ (u₁+ℓ))) b' (pullbackRhoT r))) ≤
          ENNReal.ofReal C * (1 + zOneCn α Ω r φ u₁ ℓ +
            holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
              (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))) := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = |geometryBound K a L| := ⟨_, rfl⟩
  have hG : 0 ≤ G := by rw [hGdef]; exact abs_nonneg _
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = kappaWitness K G L := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκdef, kappaWitness]; exact zero_le_one.trans (le_max_left _ _)
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (2*K)^(α-1/2) := ⟨_, rfl⟩
  have hP : 0 ≤ P := by rw [hPdef]; exact Real.rpow_nonneg (by positivity) _
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 16*K^2*P + 4*κ + (128 + 16*Real.sqrt 2)*G*K*κ + 1 := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hCdef]; positivity
  refine ⟨C, hC, ?_⟩
  intro Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub aa bb
  have hCne : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases hZ : zOneCn α Ω r φ u₁ ℓ = ⊤
  · rw [hZ]; simp [ENNReal.mul_top hCne]
  by_cases hH : holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) = ⊤
  · rw [hH]; simp [ENNReal.mul_top hCne]
  have h := radiusSecond_core hK ha hα hα1 hΛ hdev hb hℓ hℓ1 hsub hZ hH aa bb
  rw [hL, ← hGdef, ← hκdef, ← hPdef] at h
  refine h.trans ?_
  have hZr : 0 ≤ (zOneCn α Ω r φ u₁ ℓ).toReal := ENNReal.toReal_nonneg
  have hHr : 0 ≤ (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal := ENNReal.toReal_nonneg
  have hR : ENNReal.ofReal C * (1 + zOneCn α Ω r φ u₁ ℓ + holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
        (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))) =
      ENNReal.ofReal (C * (1 + (zOneCn α Ω r φ u₁ ℓ).toReal + (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
        (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal)) := by
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) hHr,
      ENNReal.ofReal_add zero_le_one hZr, ENNReal.ofReal_one, ENNReal.ofReal_toReal hZ,
      ENNReal.ofReal_toReal hH]
  rw [hR]
  apply ENNReal.ofReal_le_ofReal
  rw [hCdef]
  generalize (zOneCn α Ω r φ u₁ ℓ).toReal = Zr at hZr ⊢
  generalize (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal = Hr at hHr ⊢
  have e : (16*K^2*P + 4*κ + (128 + 16*Real.sqrt 2)*G*K*κ + 1) * (1 + Zr + Hr) -
      (16*K^2*P*Zr + 4*κ*Hr + (128 + 16*Real.sqrt 2)*G*K*κ) =
      16*K^2*P*(1 + Hr) + 4*κ*(1 + Zr) + (128 + 16*Real.sqrt 2)*G*K*κ*(Zr + Hr) + 1 + Zr + Hr := by
    ring
  have h0 : 0 ≤ 16*K^2*P*(1 + Hr) + 4*κ*(1 + Zr) + (128 + 16*Real.sqrt 2)*G*K*κ*(Zr + Hr) + 1 +
      Zr + Hr := by positivity
  linarith

/-- CTX-GC, clause (b), first bullet: there is `C > 0`
depending only on `(K,a,|Λ|,α)` (fixed before `Λ`, the fields and the triangle) such that in the
§2.7 model-gauge setting (development, `Λ < 0`, `0 ≤ a`, (K) on the region `Δ(0,a)`), for every
centre triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region,
`top₁ ≤ C(1 + Z₁^cn + [Ψ″]_β)` (centre-normalised → model). Extended norms, no finiteness
premise; all derivatives within their closed domains. -/
theorem ctxGc_b_topOne (K a L α : ℝ) (hK : 0 < K) (ha : 0 ≤ a) (hα : 1/2 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ),
      Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      0 < ℓ → ℓ ≤ 1 → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      modelTopOne α (centreTriangle u₁ (u₁+ℓ)) Ω r φ ≤
        ENNReal.ofReal C * (1 + zOneCn α Ω r φ u₁ ℓ +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))) := by
  obtain ⟨C1, hC1, h1⟩ := ctxGc_b_scalarFirst K a L α hK ha hα hα1
  obtain ⟨C2, hC2, h2⟩ := ctxGc_b_omegaFirst K a L α hK ha hα hα1
  obtain ⟨C3, hC3, h3⟩ := ctxGc_b_radiusSecond K a L α hK ha hα hα1
  refine ⟨C1 + C2 + C3, by linarith, ?_⟩
  intro Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  set Z := zOneCn α Ω r φ u₁ ℓ
  set H := holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
    (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))
  set S := rhoTDomain (centreTriangle u₁ (u₁+ℓ))
  have k1 := h1 Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  have k2 := h2 Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  have k3 := h3 Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  have hZH : ENNReal.ofReal C1 * (1 + Z) ≤ ENNReal.ofReal C1 * (1 + Z + H) :=
    mul_le_mul (le_refl _) le_self_add (zero_le) (zero_le)
  have T1 : max (zSemi α S (partialU S (pullbackRhoT φ))) (zSemi α S (partialV S (pullbackRhoT φ)))
      ≤ ENNReal.ofReal C1 * (1 + Z + H) :=
    max_le ((k1 true).trans hZH) ((k1 false).trans hZH)
  have T2 : max (holderSemi (α-1/2) S (partialU S (pullbackRhoT (fun p => Real.log (Ω p)))))
      (holderSemi (α-1/2) S (partialV S (pullbackRhoT (fun p => Real.log (Ω p)))))
      ≤ ENNReal.ofReal C2 * (1 + Z + H) :=
    max_le (k2 true) (k2 false)
  have T3 : max (max (holderSemi (α-1/2) S (partialU S (partialU S (pullbackRhoT r))))
      (holderSemi (α-1/2) S (partialU S (partialV S (pullbackRhoT r)))))
      (holderSemi (α-1/2) S (partialV S (partialV S (pullbackRhoT r))))
      ≤ ENNReal.ofReal C3 * (1 + Z + H) :=
    max_le (max_le (k3 true true) (k3 true false)) (k3 false false)
  calc modelTopOne α (centreTriangle u₁ (u₁+ℓ)) Ω r φ
      ≤ ENNReal.ofReal C1 * (1 + Z + H) + ENNReal.ofReal C2 * (1 + Z + H) +
          ENNReal.ofReal C3 * (1 + Z + H) := add_le_add (add_le_add T1 T2) T3
    _ = ENNReal.ofReal (C1 + C2 + C3) * (1 + Z + H) := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hC1.le hC2.le,
          ← ENNReal.ofReal_add (by linarith) hC3.le]

end CriticalCollapse.Gc226
