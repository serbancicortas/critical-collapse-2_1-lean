module

public import CriticalCollapse.Proofs.Fix158.Step0
public import CriticalCollapse.Proofs.CextO2.FarStep
public import CriticalCollapse.Proofs.CextO2.LevelOne

@[expose] public section

/-!
# Carriers for the §2.7 model-gauge setting

Source: §2.7, L.657-707.

* `modelTopOne`, `modelTopTwo`: the tracked quantities `top₁(Ω)`, `top₂(Ω)` of L.674-676 for a
  closed set `Ω` given in model null coordinates. They are the `(ρ,t)`-chart carriers
  `CentreExt.topOne` / `CextO.topTwo` applied to the model fields pulled back to `(ρ,t)`, with
  `ω = log Ω²` and the model weight `ρ = (v-u)/2` (L.678).
  `𝒯_ℓ(τ) := top_ℓ(Δ(0,τ))` (L.677) is the `CextO2.truncatedTopOne/Two`;
  `truncatedTopOne_eq`, `truncatedTopTwo_eq` record this by `rfl`.
* `B_far := [0,τ-3ε] × [τ-2ε,τ]` (L.710) is the `CextO2.farBand`.
* `coneGauge r u₁ ℓ` is `Ψ`, the diagonal map from model to local centre-normalised coordinates
  with vertex `u₁` on `Δ(u₁,u₁+ℓ)` (L.681): the LOC4-GAUGE map normalised at `u₁` (L.694-695),
  i.e. exactly the gauge `f` of CTX-PERS#step0 item 3 (`Fix158.Step0On`).
* `cnField`, `modelConeRadius` (`H_m`), `cnConeRadius` (`H_c`) (L.686).
-/

namespace CriticalCollapse.CtxGs187

open Set CentreExt CextO CextO2
open scoped ENNReal

/--: `top₁(Ω) := ⟨∂φ⟩_Ω + [∂ω]_{β,Ω} + [∂²r]_{β,Ω}` in the model gauge,
for a closed `Ω` in model null coordinates `(u,v)`. Derivatives `∂ = (∂_ρ,∂_t)`, all distances
Euclidean in `(ρ,t)`, weight the model `ρ = (v-u)/2`; `ω = log Ω²`. -/
noncomputable def modelTopOne (α : ℝ) (S : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  topOne α (rhoTDomain S) (pullbackRhoT (fun p => Real.log (Ω2 p))) (pullbackRhoT r)
    (pullbackRhoT φ)

/--: `top₂(Ω) := sup_Ω(|∂²φ|+|∂²ω|+|∂³r|) + ⟨∂²φ⟩_Ω + [∂²ω]_{β,Ω} +
[∂³r]_{β,Ω}` in the model gauge, for a closed `Ω` in model null coordinates (conventions as
`modelTopOne`). -/
noncomputable def modelTopTwo (α : ℝ) (S : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  topTwo α (rhoTDomain S) (pullbackRhoT (fun p => Real.log (Ω2 p))) (pullbackRhoT r)
    (pullbackRhoT φ)

/-- `𝒯₁(τ) = top₁(Δ(0,τ))` (the `truncatedTopOne`). -/
theorem truncatedTopOne_eq (α τ : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ) :
    truncatedTopOne α τ Ω2 r φ = modelTopOne α (centreTriangle 0 τ) Ω2 r φ := rfl

/-- `𝒯₂(τ) = top₂(Δ(0,τ))` (the `truncatedTopTwo`). -/
theorem truncatedTopTwo_eq (α τ : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ) :
    truncatedTopTwo α τ Ω2 r φ = modelTopTwo α (centreTriangle 0 τ) Ω2 r φ := rfl

/-- `B_far = [0,τ-3ε] × [τ-2ε,τ]` is the `farBand`. -/
theorem farBand_eq (ε τ : ℝ) : farBand ε τ = Icc 0 (τ-3*ε) ×ˢ Icc (τ-2*ε) τ := rfl

/--: `Ψ`, the diagonal map from model to local centre-normalised
coordinates with vertex `u₁` on the centre triangle `Δ(u₁,u₁+ℓ)`: the restriction of
LOC4-GAUGE's map normalised at `u₁` (`f(u₁) = u₁`, `f' = 2∂_v r(t,t)`), the gauge of
CTX-PERS#step0 item 3 (L.667). -/
noncomputable def coneGauge (r : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) : ℝ → ℝ :=
  C3Gauge.loc4GaugeMap (centreTriangle u₁ (u₁+ℓ)) r u₁

/-- (step 0 item 3), L.698: a model field `F` written in the local
centre-normalised coordinates, `F̄(ū,v̄) = F(Ψ⁻¹ū, Ψ⁻¹v̄)` (same convention as the barred fields of
`Fix158.Step0On`, before the `(ρ,t)` pullback). The inverse is `invFunOn Ψ [u₁,u₁+ℓ]`; it is
only evaluated on `Ψ([u₁,u₁+ℓ])`, where `Ψ` is injective (see `cnInv_coneGauge`). -/
noncomputable def cnField (r : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => F (Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) p.1,
    Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) p.2)

/--: `H_m(v) := 2 r(u₁,v)` (model gauge). -/
def modelConeRadius (r : ℝ × ℝ → ℝ) (u₁ : ℝ) : ℝ → ℝ := fun v => 2 * r (u₁, v)

/--: `H_c(v̄) := 2 r̄(u₁,v̄)` (local centre-normalised gauge; the barred vertex is
`Ψ(u₁) = u₁`). -/
noncomputable def cnConeRadius (r : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) : ℝ → ℝ :=
  fun vb => 2 * cnField r u₁ ℓ r (u₁, vb)

/-- Choice independence of `cnField`: on `Ψ([u₁,u₁+ℓ])` the inverse is the unique preimage. -/
theorem cnInv_coneGauge {r : ℝ × ℝ → ℝ} {u₁ ℓ : ℝ}
    (hinj : InjOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) {v : ℝ} (hv : v ∈ Icc u₁ (u₁+ℓ)) :
    Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) (coneGauge r u₁ ℓ v) = v :=
  hinj.leftInvOn_invFunOn hv

end CriticalCollapse.CtxGs187
