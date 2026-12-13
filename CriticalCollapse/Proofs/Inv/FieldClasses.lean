module

public import CriticalCollapse.Proofs.YClass.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Interior-weighted field classes used by the trace restriction lemmas

The classes `MemXAlpha` and `MemX3Alpha` encode the field spaces `𝒳_α` and `𝒳³_α`
from §1.2(c), L.110–111, §1.3(b), L.95–99. Coordinates are `(rho,t)`,
and every field derivative is a within-domain Fréchet derivative on the closed triangle.
-/

@[expose] public section

namespace CriticalCollapse
namespace Inv

open Set

/-- The sideways triangle `Δ(t₀,t₀+δ)` in `(rho,t)` coordinates. -/
def triangle (t₀ δ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ δ / 2 ∧ t₀ + p.1 ≤ p.2 ∧ p.2 ≤ t₀ + δ - p.1}

/-- The point of the outgoing null ray `u = u₁`, expressed in `(rho,t)` coordinates. -/
noncomputable def outgoingTracePoint (u₁ v : ℝ) : ℝ × ℝ :=
  ((v - u₁) / 2, (u₁ + v) / 2)

/-- Restriction of a field to the outgoing ray `u = u₁`. -/
noncomputable def outgoingTrace (f : ℝ × ℝ → ℝ) (u₁ : ℝ) : ℝ → ℝ :=
  fun v => f (outgoingTracePoint u₁ v)

/-- The outgoing trace translated so that its vertex is the origin, the convention of `MemY`. -/
noncomputable def outgoingTraceData (f : ℝ × ℝ → ℝ) (u₁ : ℝ) : ℝ → ℝ :=
  fun x => outgoingTrace f u₁ (u₁ + x)

/-- The two coordinate directions in the Euclidean `(rho,t)` plane. -/
def coordDir (i : Fin 2) : ℝ × ℝ :=
  if i = 0 then (1, 0) else (0, 1)

/-- A coordinate partial of a repeated within-domain Fréchet derivative. -/
noncomputable def fieldPartial (n : ℕ) (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (d : Fin n → Fin 2) : ℝ :=
  iteratedFDerivWithin ℝ n f D p (fun i => coordDir (d i))

/-- The Euclidean distance in the `(rho,t)` plane, the metric of the field Hölder seminorms
(: "with the Euclidean distance in (ρ,t)";: "|x−y| in
𝒳_α is the Euclidean distance in (ρ,t)"). Mathlib's `dist` on `ℝ × ℝ` is the sup metric, so it
is not used here. -/
noncomputable def euclDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Distinct points are at positive Euclidean distance. -/
theorem euclDist_pos {p q : ℝ × ℝ} (hpq : p ≠ q) : 0 < euclDist p q := by
  unfold euclDist
  apply Real.sqrt_pos.mpr
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
    have : 0 < (p.2 - q.2) ^ 2 := by
      have : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr h2
      positivity
    nlinarith [sq_nonneg (p.1 - q.1)]
  · have : 0 < (p.1 - q.1) ^ 2 := by
      have : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr h1
      positivity
    nlinarith [sq_nonneg (p.2 - q.2)]

/-- Values of all coordinate partial derivatives through order `k` on a domain
. -/
noncomputable def fieldCkSet (k : ℕ) (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Set ℝ :=
  {z | ∃ n ≤ k, ∃ d : Fin n → Fin 2, ∃ p ∈ D,
    z = |fieldPartial n D f p d|}

/-- The maximum-style field `C^k` seminorm on a closed triangle
. -/
noncomputable def fieldCkNorm (k : ℕ) (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup (fieldCkSet k D f)

/-- Nonnegativity of the field `C^k` norm. -/
theorem fieldCkNorm_nonneg (k : ℕ) (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    0 ≤ fieldCkNorm k D f := by
  refine Real.sSup_nonneg ?_
  rintro z ⟨n, hn, d, p, hp, rfl⟩
  exact abs_nonneg _

/-- All unweighted Holder quotients of coordinate partials of order `n`
. -/
noncomputable def fieldHolderSet (n : ℕ) (β : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : Set ℝ :=
  {z | ∃ d : Fin n → Fin 2, ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧
    z = |fieldPartial n D f p d - fieldPartial n D f q d| /
      euclDist p q ^ β}

/-- Unweighted Holder quotients for one fixed coordinate partial (the `gamma` term in the
maximum defining `⟨partial f⟩_n`). -/
noncomputable def fieldHolderSetFor (n : ℕ) (β : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (d : Fin n → Fin 2) : Set ℝ :=
  {z | ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧
    z = |fieldPartial n D f p d - fieldPartial n D f q d| / euclDist p q ^ β}

/-- Supremum of unweighted Holder quotients for one coordinate partial. -/
noncomputable def fieldHolderSemiFor (n : ℕ) (β : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (d : Fin n → Fin 2) : ℝ :=
  sSup (fieldHolderSetFor n β D f d)

/-- Nonnegativity of the Holder seminorm for one coordinate partial. -/
theorem fieldHolderSemiFor_nonneg (n : ℕ) (β : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (d : Fin n → Fin 2) : 0 ≤ fieldHolderSemiFor n β D f d := by
  refine Real.sSup_nonneg ?_
  rintro z ⟨p, hp, q, hq, hpq, rfl⟩
  have hdist : 0 < euclDist p q := euclDist_pos hpq
  positivity

/-- The Holder seminorm of the coordinate partial derivatives of order `n`
. -/
noncomputable def fieldHolderSemi (n : ℕ) (β : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup (fieldHolderSet n β D f)

/-- Nonnegativity of the unweighted field Holder seminorm. -/
theorem fieldHolderSemi_nonneg (n : ℕ) (β : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : 0 ≤ fieldHolderSemi n β D f := by
  refine Real.sSup_nonneg ?_
  rintro z ⟨d, p, hp, q, hq, hpq, rfl⟩
  have hdist : 0 < euclDist p q := euclDist_pos hpq
  positivity

/-- The `rho^(1/2)`-weighted Holder quotients of coordinate partial derivatives
. -/
noncomputable def fieldWeightedSet (n : ℕ) (α : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : Set ℝ :=
  {z | ∃ d : Fin n → Fin 2, ∃ p ∈ D, ∃ q ∈ D,
    0 < p.1 ∧ 0 < euclDist p q ∧ euclDist p q ≤ p.1 / 2 ∧
    z = p.1 ^ (1 / 2 : ℝ) *
      |fieldPartial n D f p d - fieldPartial n D f q d| / euclDist p q ^ α}

/-- Weighted Holder quotients for one fixed coordinate partial. -/
noncomputable def fieldWeightedSetFor (n : ℕ) (α : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (d : Fin n → Fin 2) : Set ℝ :=
  {z | ∃ p ∈ D, ∃ q ∈ D, 0 < p.1 ∧ 0 < euclDist p q ∧ euclDist p q ≤ p.1 / 2 ∧
    z = p.1 ^ (1 / 2 : ℝ) *
      |fieldPartial n D f p d - fieldPartial n D f q d| / euclDist p q ^ α}

/-- Supremum of weighted Holder quotients for one coordinate partial. -/
noncomputable def fieldWeightedSemiFor (n : ℕ) (α : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (d : Fin n → Fin 2) : ℝ :=
  sSup (fieldWeightedSetFor n α D f d)

/-- Nonnegativity of the weighted seminorm for one coordinate partial. -/
theorem fieldWeightedSemiFor_nonneg (n : ℕ) (α : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (d : Fin n → Fin 2) : 0 ≤ fieldWeightedSemiFor n α D f d := by
  refine Real.sSup_nonneg ?_
  rintro z ⟨p, hp, q, hq, hp0, hpq, hdist, rfl⟩
  have hden : 0 < euclDist p q ^ α := Real.rpow_pos_of_pos hpq α
  positivity

/-- The weighted Holder seminorm of the coordinate partial derivatives of order `n`
. -/
noncomputable def fieldWeightedSemi (n : ℕ) (α : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup (fieldWeightedSet n α D f)

/-- The combined seminorm `max_gamma ([partial f]_beta + [partial f]_w)` used by the source
norms `𝒳_α` and `𝒳³_α`. -/
noncomputable def fieldCombinedSet (n : ℕ) (β α : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : Set ℝ :=
  {z | ∃ d : Fin n → Fin 2,
    z = fieldHolderSemiFor n β D f d + fieldWeightedSemiFor n α D f d}

/-- Supremum of the combined unweighted and weighted seminorms over coordinate partials. -/
noncomputable def fieldCombinedSemi (n : ℕ) (β α : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup (fieldCombinedSet n β α D f)

/-- Nonnegativity of the combined field seminorm. -/
theorem fieldCombinedSemi_nonneg (n : ℕ) (β α : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : 0 ≤ fieldCombinedSemi n β α D f := by
  refine Real.sSup_nonneg ?_
  rintro z ⟨d, rfl⟩
  exact add_nonneg (fieldHolderSemiFor_nonneg n β D f d)
    (fieldWeightedSemiFor_nonneg n α D f d)

/-- Separate boundedness of the source Holder terms gives boundedness of the combined seminorm
set used in the field norm. -/
theorem fieldCombinedSet_bddAbove {n : ℕ} {β α : ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hH : BddAbove (fieldHolderSet n β D f))
    (hW : BddAbove (fieldWeightedSet n α D f)) :
    BddAbove (fieldCombinedSet n β α D f) := by
  have hHBdd := hH
  have hWBdd := hW
  obtain ⟨AH, hAH⟩ := hH
  obtain ⟨AW, hAW⟩ := hW
  have hHsup : fieldHolderSemi n β D f ≤ max 0 AH :=
    Real.sSup_le (fun z hz => le_trans (hAH hz) (le_max_right 0 AH)) (le_max_left 0 AH)
  have hWsup : fieldWeightedSemi n α D f ≤ max 0 AW :=
    Real.sSup_le (fun z hz => le_trans (hAW hz) (le_max_right 0 AW)) (le_max_left 0 AW)
  have hForH (d : Fin n → Fin 2) :
      fieldHolderSemiFor n β D f d ≤ fieldHolderSemi n β D f := by
    apply Real.sSup_le
    · intro z hz
      have hz' : z ∈ fieldHolderSet n β D f := by
        rcases hz with ⟨p, hp, q, hq, hpq, hval⟩
        exact ⟨d, p, hp, q, hq, hpq, hval⟩
      exact le_csSup hHBdd hz'
    · exact fieldHolderSemi_nonneg n β D f
  have hForW (d : Fin n → Fin 2) :
      fieldWeightedSemiFor n α D f d ≤ fieldWeightedSemi n α D f := by
    apply Real.sSup_le
    · intro z hz
      have hz' : z ∈ fieldWeightedSet n α D f := by
        rcases hz with ⟨p, hp, q, hq, hp0, hpq, hdist, hval⟩
        exact ⟨d, p, hp, q, hq, hp0, hpq, hdist, hval⟩
      exact le_csSup hWBdd hz'
    · refine Real.sSup_nonneg ?_
      rintro z ⟨d, p, hp, q, hq, hp0, hpq, hdist, rfl⟩
      have hden : 0 < euclDist p q ^ α := Real.rpow_pos_of_pos hpq α
      positivity
  refine ⟨max 0 AH + max 0 AW, ?_⟩
  intro z hz
  rcases hz with ⟨d, rfl⟩
  have h1 := hForH d
  have h2 := hForW d
  linarith [h1.trans hHsup, h2.trans hWsup]

/-- Nonnegativity of the weighted field Holder seminorm. -/
theorem fieldWeightedSemi_nonneg (n : ℕ) (α : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : 0 ≤ fieldWeightedSemi n α D f := by
  refine Real.sSup_nonneg ?_
  rintro z ⟨d, p, hp, q, hq, hp0, hpq, hdist, rfl⟩
  have hpR : 0 ≤ p.1 := hp0.le
  have hpw := Real.rpow_nonneg hpR (1 / 2 : ℝ)
  have hden : 0 < euclDist p q ^ α := Real.rpow_pos_of_pos hpq α
  positivity

/-- The field class `𝒳_α` on `Delta(0,delta)`, with `beta = alpha - 1/2`
. -/
def MemXAlpha (α δ : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  let D := triangle 0 δ
  1 / 2 < α ∧ α < 1 ∧ 0 < δ ∧ ContDiffOn ℝ 2 f D ∧ BddAbove (fieldCkSet 2 D f) ∧
    BddAbove (fieldHolderSet 2 (α - 1 / 2) D f) ∧
    BddAbove (fieldWeightedSet 2 α D f)

/-- The norm of `𝒳_α`, as the `C²`, unweighted `beta`-Holder, and weighted Holder terms
. -/
noncomputable def xAlphaNorm (α δ : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  fieldCkNorm 2 (triangle 0 δ) f +
    fieldCombinedSemi 2 (α - 1 / 2) α (triangle 0 δ) f

/-- The field class `𝒳³_α` on `Delta(t₀,t₀+delta)`, with `beta = alpha - 1/2`
. -/
def MemX3Alpha (α t₀ δ : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  let D := triangle t₀ δ
  1 / 2 < α ∧ α < 1 ∧ 0 < δ ∧ ContDiffOn ℝ 3 f D ∧ BddAbove (fieldCkSet 3 D f) ∧
    BddAbove (fieldHolderSet 3 (α - 1 / 2) D f) ∧
    BddAbove (fieldWeightedSet 3 α D f)

/-- The norm of `𝒳³_α`, as the `C³`, unweighted `beta`-Holder, and weighted Holder terms
. -/
noncomputable def x3AlphaNorm (α t₀ δ : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  fieldCkNorm 3 (triangle t₀ δ) f +
    fieldCombinedSemi 3 (α - 1 / 2) α (triangle t₀ δ) f

/-- A later outgoing ray of `Delta(0,delta)` is contained in the field triangle. -/
theorem outgoingTracePoint_mem_triangle {t₀ δ u₁ v : ℝ}
    (ht₀u₁ : t₀ ≤ u₁) (_huδ : u₁ < t₀ + δ) (hvu : u₁ ≤ v) (hvδ : v ≤ t₀ + δ) :
    outgoingTracePoint u₁ v ∈ triangle t₀ δ := by
  simp only [outgoingTracePoint, triangle, Set.mem_ofPred_eq]
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · linarith

/-- The trace of a field smooth on the triangle is smooth on every later outgoing segment. -/
theorem outgoingTrace_contDiffOn {k : ℕ} {δ u₁ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (triangle 0 δ)) (hu₁ : 0 ≤ u₁) (huδ : u₁ < δ) :
    ContDiffOn ℝ k (outgoingTrace f u₁) (Icc u₁ δ) := by
  have hg : ContDiffOn ℝ k (fun v => outgoingTracePoint u₁ v) (Icc u₁ δ) := by
    fun_prop [outgoingTracePoint]
  apply hf.comp hg
  intro v hv
  exact outgoingTracePoint_mem_triangle hu₁ (by simpa using huδ) hv.1 (by simpa using hv.2)

/-- Smoothness of a trace on a general later outgoing segment. -/
theorem outgoingTrace_contDiffOn_general {k : ℕ} {t₀ δ u₁ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (triangle t₀ δ)) (ht₀u₁ : t₀ ≤ u₁)
    (huδ : u₁ < t₀ + δ) :
    ContDiffOn ℝ k (outgoingTrace f u₁) (Icc u₁ (t₀ + δ)) := by
  have hg : ContDiffOn ℝ k (fun v => outgoingTracePoint u₁ v) (Icc u₁ (t₀ + δ)) := by
    fun_prop [outgoingTracePoint]
  apply hf.comp hg
  intro v hv
  exact outgoingTracePoint_mem_triangle ht₀u₁ huδ hv.1 hv.2

/-- The vertex-translated outgoing trace preserves the field's differentiability order. -/
theorem outgoingTraceData_contDiffOn {k : ℕ} {t₀ δ u₁ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (triangle t₀ δ)) (ht₀u₁ : t₀ ≤ u₁)
    (huδ : u₁ < t₀ + δ) :
    ContDiffOn ℝ k (outgoingTraceData f u₁) (Icc 0 (t₀ + δ - u₁)) := by
  have htrace := outgoingTrace_contDiffOn_general hf ht₀u₁ huδ
  apply htrace.comp (by fun_prop)
  intro x hx
  change u₁ ≤ u₁ + x ∧ u₁ + x ≤ t₀ + δ
  constructor
  · linarith [hx.1]
  · linarith [hx.2]

/-- GT-CT-INVp's norm assembly once the `C²` and weighted trace estimates are established
. -/
theorem gtCtInvp_norm_assembly {C W S : ℝ} (hC : 0 ≤ C)
    (hS : S ≤ 4 * W) : C + S ≤ 4 * (C + W) := by
  linarith

/-- C3-INVp's final norm comparison once the midpoint trace estimate is established
. -/
theorem c3Invp_norm_assembly {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) :
    C + (181 / 100 : ℝ) * M ≤ 2 * (C + M) := by
  linarith

end Inv
end CriticalCollapse
