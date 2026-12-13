module

public import Mathlib
public import CriticalCollapse.Proofs.Ext.LinearODE

@[expose] public section

/-!
# Graph node `P:data-on-v-0-ext#radius-ode`

Source: `source/amendments/main-2026-12-04.tex` L1958–L1964 (`data r on u=-epsilon ext`).
The outgoing-cone data `φ_aux(-ε, ·)` and `log Ω̄²_aux(-ε, ·)` are the degree-`k` Taylor
polynomials (L1954–L1956) of `φ(-ε, ·)`, `log Ω̄²(-ε, ·)` at `V = 0`, and `r_aux(-ε, ·)` is
the unique solution on `[0, V₀]` of

  `y'' = (log Ω̄²_aux)' y' - ((φ_aux)')² y`, `y(0) = r(-ε, 0)`, `y'(0) = ∂_V r(-ε, 0)`.

We prove existence of a solution that is `C^n` on `[0, V₀]` for every `n` (in particular
`C^{k+1}`, as the source asserts), and uniqueness among all twice (within-)differentiable
functions on `[0, V₀]`. The proof reduces to the first-order linear system for `(y, y')` and
uses the external node `EXT:picard-lindelof` (`Ext.linearODE_exists`, `Ext.linearODE_unique`).
Derivatives on `[0, V₀]` are within-domain derivatives (`derivWithin`).
-/

namespace CriticalCollapse
namespace Ode

open Set Filter Topology
open scoped ContDiff

/-- Degree-`k` Taylor polynomial at `V = 0` with Taylor coefficients `c j` (the `j`-th
derivative at `0`): `∑_{j ≤ k} c j V^j / j!`. This is the form of the outgoing-cone data
`φ_aux(-ε, ·)` (coefficients `∂_V^j φ(-ε, 0)`) and `log Ω̄²_aux(-ε, ·)` (coefficients
`∂_V^j log Ω̄²(-ε, 0)`) in `main-2026-12-04.tex` L1954–L1956. -/
noncomputable def taylorPoly (k : ℕ) (c : ℕ → ℝ) (V : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), c j * V ^ j / (j.factorial : ℝ)

lemma contDiff_taylorPoly (k : ℕ) (c : ℕ → ℝ) : ContDiff ℝ ∞ (taylorPoly k c) := by
  unfold taylorPoly
  apply ContDiff.sum
  intro j _
  fun_prop

lemma contDiff_deriv_taylorPoly (k : ℕ) (c : ℕ → ℝ) : ContDiff ℝ ∞ (deriv (taylorPoly k c)) :=
  (contDiff_infty_iff_deriv.mp (contDiff_taylorPoly k c)).2

/-- The linear operator of the first-order system `(y, p)' = (p, α p - β y)`. -/
noncomputable def radiusSysOp (α β : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (α • ContinuousLinearMap.snd ℝ ℝ ℝ - β • ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] lemma radiusSysOp_apply (α β : ℝ) (x : ℝ × ℝ) :
    radiusSysOp α β x = (x.2, α * x.2 - β * x.1) := by
  simp [radiusSysOp]

lemma continuousOn_radiusSysOp {α β : ℝ → ℝ} {s : Set ℝ} (hα : ContinuousOn α s)
    (hβ : ContinuousOn β s) : ContinuousOn (fun t => radiusSysOp (α t) (β t)) s := by
  have h2 : ContinuousOn (fun t => α t • ContinuousLinearMap.snd ℝ ℝ ℝ -
      β t • ContinuousLinearMap.fst ℝ ℝ ℝ) s :=
    (hα.smul continuousOn_const).sub (hβ.smul continuousOn_const)
  have := (ContinuousLinearMap.prodₗᵢ (E := ℝ × ℝ) (F := ℝ) (G := ℝ) (𝕜 := ℝ) ℝ).continuous.comp_continuousOn
    ((continuousOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)).prodMk h2)
  exact this

/-- General second-order linear equation `y'' = α y' - β y` on `[0, V₀]` with `α, β` smooth on
`ℝ`: existence of a solution that is `C^n` on `[0, V₀]` for all `n`, and uniqueness among
twice within-differentiable functions. -/
theorem secondOrderLinear_existsUnique {α β : ℝ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) {V₀ : ℝ} (hV₀ : 0 < V₀) (r₀ r₁ : ℝ) :
    ∃ y : ℝ → ℝ, (∀ n : ℕ, ContDiffOn ℝ n y (Icc 0 V₀)) ∧ y 0 = r₀ ∧
      derivWithin y (Icc 0 V₀) 0 = r₁ ∧
      (∀ V ∈ Icc 0 V₀, derivWithin (derivWithin y (Icc 0 V₀)) (Icc 0 V₀) V =
        α V * derivWithin y (Icc 0 V₀) V - β V * y V) ∧
      ∀ z : ℝ → ℝ, DifferentiableOn ℝ z (Icc 0 V₀) →
        DifferentiableOn ℝ (derivWithin z (Icc 0 V₀)) (Icc 0 V₀) → z 0 = r₀ →
        derivWithin z (Icc 0 V₀) 0 = r₁ →
        (∀ V ∈ Icc 0 V₀, derivWithin (derivWithin z (Icc 0 V₀)) (Icc 0 V₀) V =
          α V * derivWithin z (Icc 0 V₀) V - β V * z V) →
        EqOn z y (Icc 0 V₀) := by
  set s : Set ℝ := Icc 0 V₀ with hs
  have h0 : (0 : ℝ) ∈ s := ⟨le_rfl, hV₀.le⟩
  have hud : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hV₀
  have hαc : ContinuousOn α s := hα.continuous.continuousOn
  have hβc : ContinuousOn β s := hβ.continuous.continuousOn
  have hA := continuousOn_radiusSysOp hαc hβc
  have hb : ContinuousOn (fun _ : ℝ => (0 : ℝ × ℝ)) s := continuousOn_const
  obtain ⟨Y, hY0, hY⟩ := Ext.linearODE_exists hA hb h0 (r₀, r₁)
  simp only [radiusSysOp_apply, add_zero] at hY
  set y : ℝ → ℝ := fun t => (Y t).1 with hy
  set p : ℝ → ℝ := fun t => (Y t).2 with hp
  have hyd : ∀ t ∈ s, HasDerivWithinAt y (p t) s t := fun t ht =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hY t ht))
  have hpd : ∀ t ∈ s, HasDerivWithinAt p (α t * p t - β t * y t) s t := fun t ht =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hY t ht))
  have hdy : EqOn (derivWithin y s) p s := fun t ht => (hyd t ht).derivWithin (hud t ht)
  have hdp : EqOn (derivWithin p s) (fun t => α t * p t - β t * y t) s := fun t ht =>
    (hpd t ht).derivWithin (hud t ht)
  have hydiff : DifferentiableOn ℝ y s := fun t ht => (hyd t ht).differentiableWithinAt
  have hpdiff : DifferentiableOn ℝ p s := fun t ht => (hpd t ht).differentiableWithinAt
  -- smoothness by bootstrapping
  have hsmooth : ∀ n : ℕ, ContDiffOn ℝ n y s ∧ ContDiffOn ℝ n p s := by
    intro n
    induction n with
    | zero =>
      exact ⟨contDiffOn_zero.mpr hydiff.continuousOn, contDiffOn_zero.mpr hpdiff.continuousOn⟩
    | succ n ih =>
      obtain ⟨ihy, ihp⟩ := ih
      constructor
      · rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
          contDiffOn_succ_iff_derivWithin hud]
        refine ⟨hydiff, fun h => by simp at h, ?_⟩
        exact ihp.congr hdy
      · rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
          contDiffOn_succ_iff_derivWithin hud]
        refine ⟨hpdiff, fun h => by simp at h, ?_⟩
        refine ContDiffOn.congr ?_ hdp
        exact ((hα.of_le (by exact_mod_cast le_top)).contDiffOn.mul ihp).sub
          ((hβ.of_le (by exact_mod_cast le_top)).contDiffOn.mul ihy)
  refine ⟨y, fun n => (hsmooth n).1, ?_, ?_, ?_, ?_⟩
  · simp [hy, hY0]
  · rw [hdy h0]; simp [hp, hY0]
  · intro V hV
    rw [derivWithin_congr hdy (hdy hV), hdp hV]
    simp only
    rw [hdy hV]
  · intro z hz hz' hz0 hz1 hzeq
    set Z : ℝ → ℝ × ℝ := fun t => (z t, derivWithin z s t) with hZ
    have hZd : ∀ t ∈ s, HasDerivWithinAt Z (radiusSysOp (α t) (β t) (Z t) + 0) s t := by
      intro t ht
      rw [radiusSysOp_apply, add_zero]
      have h1 : HasDerivWithinAt z (derivWithin z s t) s t := (hz t ht).hasDerivWithinAt
      have h2 : HasDerivWithinAt (derivWithin z s)
          (α t * derivWithin z s t - β t * z t) s t := by
        rw [← hzeq t ht]; exact (hz' t ht).hasDerivWithinAt
      exact h1.prodMk h2
    have hYd : ∀ t ∈ s, HasDerivWithinAt Y (radiusSysOp (α t) (β t) (Y t) + 0) s t := by
      intro t ht
      rw [radiusSysOp_apply, add_zero]
      exact hY t ht
    have hEq := Ext.linearODE_unique hA h0 hZd hYd (by simp [hZ, hz0, hz1, hY0])
    intro t ht
    have := congrArg Prod.fst (hEq ht)
    simpa [hZ, hy] using this

/-- Graph node P:data-on-v-0-ext#radius-ode (`main-2026-12-04.tex` L1958–L1964): let the
outgoing-cone data be the degree-`k` Taylor polynomials `log Ω̄²_aux(-ε, ·) = taylorPoly k cΩ`
and `φ_aux(-ε, ·) = taylorPoly k cφ` (arbitrary Taylor coefficients `cΩ j = ∂_V^j log Ω̄²(-ε,0)`,
`cφ j = ∂_V^j φ(-ε,0)`), `V₀ > 0`, and initial values `r₀ = r(-ε,0)`, `r₁ = ∂_V r(-ε,0)`. Then
there is a solution `y` on `[0, V₀]` of
`y'' = (log Ω̄²_aux)' y' - ((φ_aux)')² y`, `y(0) = r₀`, `y'(0) = r₁`,
which is `C^n` on `[0, V₀]` for every `n` (in particular `C^{k+1}([0,V₀])`), and every twice
within-differentiable solution on `[0, V₀]` with these initial values coincides with it on
`[0, V₀]`. -/
theorem dataOnV0Ext_radiusOde (k : ℕ) (cΩ cφ : ℕ → ℝ) {V₀ : ℝ} (hV₀ : 0 < V₀) (r₀ r₁ : ℝ) :
    ∃ y : ℝ → ℝ, (∀ n : ℕ, ContDiffOn ℝ n y (Icc 0 V₀)) ∧
      ContDiffOn ℝ (k + 1) y (Icc 0 V₀) ∧ y 0 = r₀ ∧
      derivWithin y (Icc 0 V₀) 0 = r₁ ∧
      (∀ V ∈ Icc 0 V₀, derivWithin (derivWithin y (Icc 0 V₀)) (Icc 0 V₀) V =
        deriv (taylorPoly k cΩ) V * derivWithin y (Icc 0 V₀) V -
          (deriv (taylorPoly k cφ) V) ^ 2 * y V) ∧
      ∀ z : ℝ → ℝ, DifferentiableOn ℝ z (Icc 0 V₀) →
        DifferentiableOn ℝ (derivWithin z (Icc 0 V₀)) (Icc 0 V₀) → z 0 = r₀ →
        derivWithin z (Icc 0 V₀) 0 = r₁ →
        (∀ V ∈ Icc 0 V₀, derivWithin (derivWithin z (Icc 0 V₀)) (Icc 0 V₀) V =
          deriv (taylorPoly k cΩ) V * derivWithin z (Icc 0 V₀) V -
            (deriv (taylorPoly k cφ) V) ^ 2 * z V) →
        EqOn z y (Icc 0 V₀) := by
  have hα := contDiff_deriv_taylorPoly k cΩ
  have hβ : ContDiff ℝ ∞ (fun V => (deriv (taylorPoly k cφ) V) ^ 2) :=
    (contDiff_deriv_taylorPoly k cφ).pow 2
  obtain ⟨y, hyC, hy0, hy1, hyeq, hyu⟩ := secondOrderLinear_existsUnique hα hβ hV₀ r₀ r₁
  refine ⟨y, hyC, by exact_mod_cast hyC (k + 1), hy0, hy1, hyeq, hyu⟩

end Ode
end CriticalCollapse
