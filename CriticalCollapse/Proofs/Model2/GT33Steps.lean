module

public import Mathlib
public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section

/-!
# GT-33, steps: signs on the centre (G33-2) and the outgoing gauge map `u = h(c(ū))`

 GT-33 (rev. 3), L.919-920 (signs on `Γ̄`) and L.926
(`u := h(c(ū))`). Steps of GT-33, not the full node.
-/

namespace CriticalCollapse
namespace Model2

open Set DoubleNull

/-- **GT-33 step G33-2, pointwise** (L.919): at a centre point where `r̄ = 0` and `m = 0`,
`∂_ū r̄ ∂_v̄ r̄ = -Ω̄²/4`. -/
lemma gt33_centre_product {Λ : ℝ} {Db : Set (ℝ × ℝ)} {Ω2b rb : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΩ : 0 < Ω2b p) (hr0 : rb p = 0) (hm : hawkingMass Λ Db Ω2b rb p = 0) :
    partialU Db rb p * partialV Db rb p = -(Ω2b p / 4) := by
  unfold hawkingMass at hm
  rw [hr0] at hm
  have hne : Ω2b p ≠ 0 := hΩ.ne'
  field_simp at hm ⊢
  linarith

/-- **GT-33 step G33-2**: in a general double-null gauge with
`r̄ ∈ C^{k+1}` (`k ≥ 0`) on `D̄` with unique derivatives, let the centre `Γ̄` be the graph of a
continuous `c` over an interval `K`, with `r̄ = 0` and `m = 0` on `Γ̄` and `Ω̄² > 0`. If
`∂_v̄ r̄ > 0` at the vertex `(ū_in, c(ū_in))`, then `∂_v̄ r̄ > 0` and `∂_ū r̄ < 0` on all of `Γ̄`. -/
theorem gt33_centreSigns {k : ℕ} {Λ : ℝ} {Db : Set (ℝ × ℝ)} {Ω2b rb : ℝ × ℝ → ℝ}
    {K : Set ℝ} {c : ℝ → ℝ} {uIn : ℝ} (hU : UniqueDiffOn ℝ Db)
    (hr : ContDiffOn ℝ (k + 1 : ℕ) rb Db) (hK : K.OrdConnected) (hc : ContinuousOn c K)
    (hΓ : ∀ s ∈ K, (s, c s) ∈ Db) (hΩ : ∀ s ∈ K, 0 < Ω2b (s, c s))
    (hr0 : ∀ s ∈ K, rb (s, c s) = 0) (hm : ∀ s ∈ K, hawkingMass Λ Db Ω2b rb (s, c s) = 0)
    (huIn : uIn ∈ K) (hvert : 0 < partialV Db rb (uIn, c uIn)) :
    ∀ s ∈ K, 0 < partialV Db rb (s, c s) ∧ partialU Db rb (s, c s) < 0 := by
  have hprod : ∀ s ∈ K, partialU Db rb (s, c s) * partialV Db rb (s, c s) =
      -(Ω2b (s, c s) / 4) := fun s hs => gt33_centre_product (hΩ s hs) (hr0 s hs) (hm s hs)
  have hne : ∀ s ∈ K, partialV Db rb (s, c s) ≠ 0 := by
    intro s hs h0
    have := hprod s hs
    rw [h0, mul_zero] at this
    have := hΩ s hs
    linarith
  have hrk : ContDiffOn ℝ ((k : ℕ∞) + 1) rb Db := by exact_mod_cast hr
  have hVc : ContinuousOn (partialV Db rb) Db := (contDiffOn_partialV hrk hU).continuousOn
  have hg : ContinuousOn (fun s => partialV Db rb (s, c s)) K :=
    hVc.comp (continuousOn_id.prodMk hc) (fun s hs => hΓ s hs)
  have hposv : ∀ s ∈ K, 0 < partialV Db rb (s, c s) := by
    intro s hs
    by_contra hle
    push Not at hle
    obtain ⟨t, ht, ht0⟩ := hK.isPreconnected.intermediate_value hs huIn hg
      ⟨hle, hvert.le⟩
    exact hne t ht ht0
  intro s hs
  refine ⟨hposv s hs, ?_⟩
  have h1 := hprod s hs
  have h2 := hposv s hs
  have h3 := hΩ s hs
  by_contra hle
  push Not at hle
  have : 0 ≤ partialU Db rb (s, c s) * partialV Db rb (s, c s) := mul_nonneg hle h2.le
  linarith

/-- **GT-33 step** (L.926, L.930): the outgoing gauge map `u = h(c(ū))`. If `c ∈ C^{k+1}(K)` on a
nondegenerate interval `K` with `c' > 0`, `c` maps `K` into the cone interval `J`, and `h` is an
increasing `C^{k+1}` diffeomorphism of `J` (e.g. `gt33_coneGaugeMap`), then `h ∘ c` is an
increasing `C^{k+1}` diffeomorphism of `K` onto `(h ∘ c) '' K`. -/
theorem gt33_centreGaugeMap {k : ℕ} {K J J' : Set ℝ} {c h hi : ℝ → ℝ} (hK : K.OrdConnected)
    (hKn : K.Nontrivial) (hc : ContDiffOn ℝ (k + 1 : ℕ) c K)
    (hcpos : ∀ s ∈ K, 0 < derivWithin c K s) (hcJ : MapsTo c K J)
    (hh : IsIncrDiffeoOn (k + 1) h hi J J') :
    IsIncrDiffeoOn (k + 1) (fun s => h (c s)) (Function.invFunOn (fun s => h (c s)) K) K
      ((fun s => h (c s)) '' K) := by
  have hKU : UniqueDiffOn ℝ K := IsIncrDiffeoOn.uniqueDiffOn_of_nontrivial hK hKn
  have hcomp : ContDiffOn ℝ (k + 1 : ℕ) (fun s => h (c s)) K := hh.contDiffOn.comp hc hcJ
  refine isIncrDiffeoOn_of_contDiffOn_derivWithin_pos hK hKn hcomp (by omega) (fun s hs => ?_)
  have hcd : HasDerivWithinAt c (derivWithin c K s) K s :=
    ((hc.differentiableOn (by exact_mod_cast (by omega : k + 1 ≠ 0))) s hs).hasDerivWithinAt
  have hhd := hh.hasDerivWithinAt (by omega) (hcJ hs)
  have := (hhd.comp s hcd hcJ).derivWithin (hKU s hs)
  simp only [Function.comp_def] at this
  rw [this]
  exact mul_pos (hh.derivWithin_pos (by omega) (hcJ hs)) (hcpos s hs)

end Model2
end CriticalCollapse
