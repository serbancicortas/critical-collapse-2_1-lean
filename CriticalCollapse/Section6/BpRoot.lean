-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Model.HasTrappedCircle
public import CriticalCollapse.Model.FormsSingularity
public import CriticalCollapse.Model.SingularBoundary
import CriticalCollapse.Internal.BpRoot

@[expose] public section

namespace CriticalCollapse

open Filter Topology

/-- **Positive-branch instability root (`BP-ROOT`)** (`work/depgraph/DEPGRAPH.md` `BP-ROOT`;
`work/derivations/BRANCH-POSITIVE.md` §1 L.77–94 and §2.9 L.831–842; `main-2026-12-04.tex`
Theorem 1.1(3) L.329–330, `WCC theorem` L.569–575, and §7 L.2860).

Fix `Λ < 0` and a background `λ = 0` classical `C³` maximal development `(D₀, Ω₀², r₀, φ₀_dev)` of
initial-cone data `φ₀ ∈ C³([0, r_in])` with centre endpoint `b_Γ = (v_*, v_*)`, `0 < v_* < 2 r_in`
(so `0 < ρ_* < r_in` for `ρ_* = v_* / 2`), `D₀ = T ∩ {u < v_*}`, no trapped circles (`∂_v r₀ > 0`
on `D₀`), centre blow-up `φ₀_dev(s, s) → +∞` as `s → v_*⁻`, and Hawking mass `m₀(u, v_*) → 1` as
`u → v_*⁻`. Define the `p = 5` exterior-supported perturbation profile
`χ₅(r) = 𝟙_{r ≥ ρ_*} 2⁵ ∫_{ρ_*}^r (s - ρ_*)⁵ s^{-1/2} ds` and `φ_λ = φ₀ + λ χ₅`.

Then for every `λ > 0` (with no smallness restriction on `λ`):
* `φ_λ` has a unique maximal classical `C³` development (`IsMaximalDevelopment 3`);
* every maximal classical `C³` development `(D, Ω², r, φ)` of `φ_λ` satisfies:
  1. `HasTrappedCircle D r`, and trapped points accumulate at `b_Γ = (v_*, v_*)`;
  2. `FormsSingularity r_in D`, `b_Γ(D) = (v_*, v_*)`, and `(v_*, v_*)` is a first singular
     point of `D`;
  3. `centralSingularBoundary D = ∅` (`𝓑₀(D) = ∅`);
  4. `(singularBoundary r_in D).Nonempty` (`𝓑(D) ≠ ∅`). -/
theorem bpRoot (Λ : ℝ) (hΛ : Λ < 0) (rIn vStar : ℝ) (hvStar : vStar ∈ Set.Ioo 0 (2 * rIn))
    (φ₀ : ℝ → ℝ) (hφ₀ : ContDiffOn ℝ 3 φ₀ (Set.Icc 0 rIn))
    (D₀ : Set (ℝ × ℝ)) (Ω0 r0 φ0Dev : ℝ × ℝ → ℝ)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀Max : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Notrap : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (hD₀Blowup : Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (hD₀Mass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u, vStar)) (𝓝[<] vStar) (𝓝 1)) :
    let T := domainOfDependence rIn
    let ρStar := vStar / 2
    let χ : ℝ → ℝ := fun r =>
      if ρStar ≤ r then
        (2 : ℝ) ^ 5 * ∫ s in ρStar..r, (s - ρStar) ^ 5 / Real.sqrt s
      else 0
    let φLam : ℝ → ℝ → ℝ := fun lam r => φ₀ r + lam * χ r
    let isFirstSingularPoint (D : Set (ℝ × ℝ)) (x : ℝ × ℝ) : Prop :=
      x ∈ T \ D ∧ {y ∈ T | y.1 ≤ x.1 ∧ y.2 ≤ x.2} \ {x} ⊆ D
    ∀ lam : ℝ, 0 < lam →
      (∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (φLam lam) D Ω2 r φ ∧
        ∀ (D' : Set (ℝ × ℝ)) (Ω2' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φLam lam) D' Ω2' r' φ' →
          D' = D ∧ Set.EqOn Ω2' Ω2 D ∧ Set.EqOn r' r D ∧ Set.EqOn φ' φ D) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (φLam lam) D Ω2 r φ →
          HasTrappedCircle D r ∧
          (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0} ∧
          FormsSingularity rIn D ∧
          centerEndpoint D = {(vStar, vStar)} ∧
          isFirstSingularPoint D (vStar, vStar) ∧
          centralSingularBoundary D = ∅ ∧
          (singularBoundary rIn D).Nonempty :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.bpRoot Λ hΛ rIn vStar hvStar φ₀ hφ₀ D₀ Ω0 r0 φ0Dev hD₀Dom hD₀Max hD₀Notrap hD₀Blowup hD₀Mass
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
