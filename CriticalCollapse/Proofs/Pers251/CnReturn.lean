module

public import CriticalCollapse.Proofs.Cext206.JOpen
public import CriticalCollapse.Proofs.Gc229.GcDWide

@[expose] public section

/-!
# GT-CT-PERS-L#J-open: model return of the restarted triangle

Source: L.779-792 (step 5 of the J-argument). After CTX-VC has
produced the continued solution on `Δ(u₁, τ+ε)` in the local centre-normalised gauge
(L.787-791), "its finiteness transfers to the global model gauge by CTX-GC(d), using
`H_m‴ = 2∂_v³r(u₁,·) ∈ C^β`" (L.791). This file records that transfer on the actual restart
triangle `Δ(τ-η, τ+ε)` and feeds it into the cover-and-glue step
(`Cext206.gtCtPersL_jOpen_of_restart`, L.792).
-/

namespace CriticalCollapse.Pers251

open Set ZClass CtxGs187 Ctx202 CentreExt CextO CextO2 BdBondi Cext206 Gc226
open scoped ENNReal

/-- GT-CT-PERS-L#J-open: the restart triangle `Δ(τ-η, τ+ε)`,
`η ≤ τ`, `τ + ε < a`, lies in the region `Δ(0,a) ∖ {(a,a)}` of (P-open). -/
theorem gtCtPersL_jOpen_restartTriangle_subset {a τ η ε : ℝ} {D : Set (ℝ × ℝ)}
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hητ : η ≤ τ) (hend : τ + ε < a) :
    centreTriangle (τ-η) (τ-η+(η+ε)) ⊆ lowerRegion a D := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hp
  have h0 : 0 ≤ p.1 := by linarith
  have hpa : p.2 ≤ a := by linarith
  refine ⟨h0, h2, hpa, hfill ⟨⟨h0, h2, hpa⟩, ?_⟩⟩
  intro hpa'
  have : p.2 = a := by rw [hpa']
  linarith

/-- GT-CT-PERS-L#J-open, model return: on a centre triangle
`Δ(u₁,u₁+ℓ)` in the region, if `Ψ‴ ∈ C^β` (`H_m‴ = 2∂_v³r(u₁,·) ∈ C^β`) and the continued
solution has finite `Z₂` in the local centre-normalised gauge, then `top₂(Δ(u₁,u₁+ℓ)) < ∞` in the
global model gauge (CTX-GC(d), the direction centre-normalised → model). -/
theorem gtCtPersL_jOpen_modelTopTwo_of_cnFinite {Λ R a u₁ ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hG3 : holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) < ⊤)
    (hz : zTwoCn α Ω r φ u₁ ℓ < ⊤) :
    topTwo α (rhoTDomain (centreTriangle u₁ (u₁+ℓ)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤ :=
  ctxGc_d_levelTwo_reverse hα hdev hℓ hsub hG3 hz

/-- GT-CT-PERS-L#J-open, conditional on the
centre-normalised restart: if for every `τ ∈ J` (`𝒯₂(τ) < ∞`, `τ < a`) there are `η ∈ (0,τ]`
and `ε > 0` with `τ+ε < a` such that, on the restart triangle `Δ(u₁, τ+ε)`, `u₁ := τ-η`, the
gauge map has `Ψ‴ ∈ C^β` and the solution has finite `Z₂` in the local centre-normalised gauge
(the output of CTX-VC identified with `D` by GT-18′/GT-19, L.787-791), then `J` is open:
there is `s ∈ (τ,a)` with `𝒯₂(s) < ∞` (cover and GLUE, L.792; far rectangle by CTX-HOL, L.785). -/
theorem gtCtPersL_jOpen_of_cn_restart {Λ R a α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) (haR : a ≤ 2*R)
    (hrestart : ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ η ε : ℝ, 0 < η ∧ η ≤ τ ∧ 0 < ε ∧ τ+ε < a ∧
        holderSemi1 (α-1/2) (Icc (τ-η) (τ-η+(η+ε)))
          (iteratedDerivWithin 3 (coneGauge r (τ-η) (η+ε)) (Icc (τ-η) (τ-η+(η+ε)))) < ⊤ ∧
        zTwoCn α Ω r φ (τ-η) (η+ε) < ⊤) :
    ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ s ∈ Ioo τ a, truncatedTopTwo α s Ω r φ < ⊤ := by
  apply gtCtPersL_jOpen_of_restart hdev hfill hb hd hNorm hα hM haR
  intro τ hτ hfin
  obtain ⟨η, ε, hη, hητ, hε, hend, hG3, hz⟩ := hrestart τ hτ hfin
  refine ⟨η, ε, hη, hητ, hε, hend, ?_⟩
  have hsub := gtCtPersL_jOpen_restartTriangle_subset hfill hητ hend
  have hℓ : 0 < η + ε := by linarith
  have hT := gtCtPersL_jOpen_modelTopTwo_of_cnFinite hα hdev hℓ hsub hG3 hz
  have he : centreTriangle (τ-η) (τ+ε) = centreTriangle (τ-η) (τ-η+(η+ε)) := by
    congr 1
    ring
  rw [he]
  exact hT

end CriticalCollapse.Pers251
