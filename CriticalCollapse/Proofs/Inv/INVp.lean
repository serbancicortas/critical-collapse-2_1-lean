module

public import CriticalCollapse.Proofs.Inv.TraceBounds
public import CriticalCollapse.Proofs.YRestrict.GeneralC

/-!
# GT-CT-INVp and C3-INVp: later outgoing traces lie uniformly in the vertex-weighted classes

Sources: L.487–493 (GT-CT-INV′, k = 2) L.400–410 (C3-INV′, k = 3). The trace `f(v) = φ(u₁,v)` on
`[u₁, t₀+δ]` with vertex `u₁` is represented, in the convention of `MemY`/`MemY3` (vertex `0`),
by `outgoingTraceData φ u₁` on `[0, t₀+δ-u₁]`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Inv

open Set YClass

/-- Trace estimate of order `n` (common core of GT-CT-INVp and C3-INVp): if `φ ∈ Cⁿ(Δ)` with
bounded `Cⁿ` set and bounded order-`n` Hölder and weighted quotient sets, then for every
`u₁ ∈ [t₀,t₀+δ)` the trace satisfies `‖f‖_{Cⁿ} ≤ ‖φ‖_{Cⁿ}` and `[f]_{w,n} ≤ 1.81⟨φ⟩_n`. -/
theorem trace_bounds {n : ℕ} {α t₀ δ u₁ : ℝ} {φ : ℝ × ℝ → ℝ} (hα : 1 / 2 < α) (hδ : 0 < δ)
    (hφ : ContDiffOn ℝ n φ (triangle t₀ δ))
    (hCk : BddAbove (fieldCkSet n (triangle t₀ δ) φ))
    (hHb : BddAbove (fieldHolderSet n (α - 1 / 2) (triangle t₀ δ) φ))
    (hWb : BddAbove (fieldWeightedSet n α (triangle t₀ δ) φ))
    (ht : t₀ ≤ u₁) (hu : u₁ < t₀ + δ) :
    ckNorm n (t₀ + δ - u₁) (outgoingTraceData φ u₁) ≤ fieldCkNorm n (triangle t₀ δ) φ ∧
      BddAbove (wSet n α (t₀ + δ - u₁) (outgoingTraceData φ u₁)) ∧
      wSemi n α (t₀ + δ - u₁) (outgoingTraceData φ u₁) ≤
        (181 / 100) * fieldCombinedSemi n (α - 1 / 2) α (triangle t₀ δ) φ := by
  set D := triangle t₀ δ
  set ℓ := t₀ + δ - u₁ with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef]; linarith
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_triangle hδ
  rw [outgoingTraceData_eq]
  have hchain := iteratedDerivWithin_comp_affine hD hφ (hasDerivAt_traceLine u₁) hℓ
    (mapsTo_traceLine (δ := δ) ht)
  -- the `j`-th derivative of the trace in coordinate partials
  have hexp : ∀ j ≤ n, ∀ x ∈ Icc (0 : ℝ) ℓ,
      iteratedDerivWithin j (φ ∘ traceLine u₁) (Icc 0 ℓ) x =
        (1 / 2 : ℝ) ^ j * ∑ r : Fin j → Fin 2, fieldPartial j D φ (traceLine u₁ x) r := by
    intro j hj x hx
    rw [hchain j hj x hx, multilinear_halfDiag]
    rfl
  refine ⟨?_, ?_⟩
  · refine ckNorm_le (fieldCkNorm_nonneg n D φ) (fun j hj x hx => ?_)
    rw [hexp j hj x hx]
    refine abs_half_pow_sum_le (fun r => ?_)
    exact le_csSup hCk ⟨j, hj, r, traceLine u₁ x, mapsTo_traceLine ht hx, rfl⟩
  · set C := fieldCombinedSemi n (α - 1 / 2) α D φ
    have hC0 : 0 ≤ C := fieldCombinedSemi_nonneg n _ α D φ
    have hHr : ∀ r : Fin n → Fin 2, BddAbove (fieldHolderSetFor n (α - 1 / 2) D φ r) := by
      intro r
      refine hHb.mono ?_
      rintro z ⟨p, hp, q, hq, hpq, rfl⟩
      exact ⟨r, p, hp, q, hq, hpq, rfl⟩
    have hWr : ∀ r : Fin n → Fin 2, BddAbove (fieldWeightedSetFor n α D φ r) := by
      intro r
      refine hWb.mono ?_
      rintro z ⟨p, hp, q, hq, hp0, hpq, hd, rfl⟩
      exact ⟨r, p, hp, q, hq, hp0, hpq, hd, rfl⟩
    have hcomb : ∀ r : Fin n → Fin 2,
        fieldHolderSemiFor n (α - 1 / 2) D φ r + fieldWeightedSemiFor n α D φ r ≤ C :=
      fun r => le_csSup (fieldCombinedSet_bddAbove hHb hWb) ⟨r, rfl⟩
    have hkey : ∀ x y : ℝ, 0 < x → x ≤ ℓ → 0 ≤ y → y ≤ ℓ → 0 < |x - y| → |x - y| ≤ x / 2 →
        x ^ (1 / 2 : ℝ) *
            |iteratedDerivWithin n (φ ∘ traceLine u₁) (Icc 0 ℓ) x -
              iteratedDerivWithin n (φ ∘ traceLine u₁) (Icc 0 ℓ) y|
          ≤ ((181 / 100) * C) * |x - y| ^ α := by
      intro x y hx0 hxl hy0 hyl hxy hxy2
      rw [hexp n le_rfl x ⟨hx0.le, hxl⟩, hexp n le_rfl y ⟨hy0, hyl⟩, ← mul_sub,
        ← Finset.sum_sub_distrib]
      have hxr : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
      rw [← le_div_iff₀' hxr]
      refine abs_half_pow_sum_le (fun r => ?_)
      rw [le_div_iff₀' hxr]
      have hHol : ∀ p ∈ D, ∀ q ∈ D, p ≠ q →
          |fieldPartial n D φ p r - fieldPartial n D φ q r| ≤
            fieldHolderSemiFor n (α - 1 / 2) D φ r * euclDist p q ^ (α - 1 / 2) := by
        intro p hp q hq hpq
        rw [← div_le_iff₀ (Real.rpow_pos_of_pos (euclDist_pos hpq) _)]
        exact le_csSup (hHr r) ⟨p, hp, q, hq, hpq, rfl⟩
      have hWt : ∀ p ∈ D, ∀ q ∈ D, 0 < p.1 → 0 < euclDist p q → euclDist p q ≤ p.1 / 2 →
          p.1 ^ (1 / 2 : ℝ) * |fieldPartial n D φ p r - fieldPartial n D φ q r| ≤
            fieldWeightedSemiFor n α D φ r * euclDist p q ^ α := by
        intro p hp q hq hp0 hpq hd
        rw [← div_le_iff₀ (Real.rpow_pos_of_pos hpq _)]
        exact le_csSup (hWr r) ⟨p, hp, q, hq, hp0, hpq, hd, rfl⟩
      have hstep := ray_step_bound hα (fieldHolderSemiFor_nonneg n _ D φ r)
        (fieldWeightedSemiFor_nonneg n α D φ r) hHol hWt ht hx0 hxl hy0 hyl hxy hxy2
      have hsα : 0 ≤ |x - y| ^ α := Real.rpow_nonneg hxy.le _
      calc x ^ (1 / 2 : ℝ) *
            |fieldPartial n D φ (traceLine u₁ x) r - fieldPartial n D φ (traceLine u₁ y) r|
          ≤ (181 / 100) * (fieldHolderSemiFor n (α - 1 / 2) D φ r +
              fieldWeightedSemiFor n α D φ r) * |x - y| ^ α := hstep
        _ ≤ (181 / 100) * C * |x - y| ^ α := by gcongr; exact hcomb r
    exact wSemi_le (by positivity) hkey

/-- Graph node GT-CT-INVp: for `φ ∈ 𝒳_α(Δ(0,δ))` and every
`u₁ ∈ [0,δ)`, the outgoing trace `f_{u₁}(v) = φ(u₁,v)`, `v ∈ [u₁,δ]` (vertex `u₁`, represented
on `[0,δ-u₁]`), lies in `𝒴_α` with `‖f_{u₁}‖_𝒴 ≤ 2²‖φ‖_{𝒳_α}`, uniformly in `u₁`. -/
theorem gtCtInvp_trace {α δ : ℝ} {φ : ℝ × ℝ → ℝ} (hφ : MemXAlpha α δ φ) :
    ∀ u₁ ∈ Ico (0 : ℝ) δ,
      MemY α (δ - u₁) (outgoingTraceData φ u₁) ∧
        yNorm α (δ - u₁) (outgoingTraceData φ u₁) ≤ 2 ^ 2 * xAlphaNorm α δ φ := by
  intro u₁ hu
  obtain ⟨hα1, _hα2, hδ, hC2, hCk, hHb, hWb⟩ := hφ
  have hC2' : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) φ (triangle 0 δ) := by exact_mod_cast hC2
  obtain ⟨hck, hbdd, hw⟩ := trace_bounds (n := 2) hα1 hδ hC2' hCk hHb hWb hu.1
    (by linarith [hu.2])
  simp only [zero_add] at hck hbdd hw
  have hcd : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) (outgoingTraceData φ u₁) (Icc 0 (δ - u₁)) := by
    have := outgoingTraceData_contDiffOn (t₀ := 0) hC2' hu.1 (by linarith [hu.2])
    simpa using this
  refine ⟨⟨by exact_mod_cast hcd, hbdd⟩, ?_⟩
  have hN := fieldCkNorm_nonneg 2 (triangle 0 δ) φ
  have hS := fieldCombinedSemi_nonneg 2 (α - 1 / 2) α (triangle 0 δ) φ
  unfold yNorm ySemi xAlphaNorm
  nlinarith

/-- Graph node C3-INVp: for `φ ∈ 𝒳³_α(Δ)` and every `u₁ ∈ [t₀,t₀+δ)`, the
outgoing trace `f(v) = φ(u₁,v)`, `v ∈ [u₁,t₀+δ]` (vertex `u₁`, represented on
`[0,t₀+δ-u₁]`), lies in `𝒴³_α` and `‖f‖_{𝒴³} ≤ ‖φ‖_{C³} + 1.81⟨φ⟩₃ ≤ 2‖φ‖_{𝒳³}`,
uniformly in `u₁`. -/
theorem c3Invp_trace {α t₀ δ : ℝ} {φ : ℝ × ℝ → ℝ} (hφ : MemX3Alpha α t₀ δ φ) :
    ∀ u₁ ∈ Ico t₀ (t₀ + δ),
      MemY3 α (t₀ + δ - u₁) (outgoingTraceData φ u₁) ∧
        y3Norm α (t₀ + δ - u₁) (outgoingTraceData φ u₁) ≤
          fieldCkNorm 3 (triangle t₀ δ) φ +
            (181 / 100) * fieldCombinedSemi 3 (α - 1 / 2) α (triangle t₀ δ) φ ∧
        fieldCkNorm 3 (triangle t₀ δ) φ +
            (181 / 100) * fieldCombinedSemi 3 (α - 1 / 2) α (triangle t₀ δ) φ ≤
          2 * x3AlphaNorm α t₀ δ φ := by
  intro u₁ hu
  obtain ⟨hα1, _hα2, hδ, hC3, hCk, hHb, hWb⟩ := hφ
  have hC3' : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) φ (triangle t₀ δ) := by exact_mod_cast hC3
  obtain ⟨hck, hbdd, hw⟩ := trace_bounds (n := 3) hα1 hδ hC3' hCk hHb hWb hu.1 hu.2
  have hcd := outgoingTraceData_contDiffOn hC3' hu.1 hu.2
  refine ⟨⟨by exact_mod_cast hcd, hbdd⟩, ?_, ?_⟩
  · unfold y3Norm y3Semi
    linarith
  · have hN := fieldCkNorm_nonneg 3 (triangle t₀ δ) φ
    have hS := fieldCombinedSemi_nonneg 3 (α - 1 / 2) α (triangle t₀ δ) φ
    unfold x3AlphaNorm
    linarith

/-- Graph node GT-CT-INVp, r-parametrisation clause (via
GT-CT-Y2#general-c): the trace as a function of a new parameter. Here `h` is the change of
parameter from the new variable (vertex `0`, range `[0,R]`) to `v - u₁`, so the trace as a
function of the new variable is `outgoingTraceData φ u₁ ∘ h`. With `h ∈ C³`, `h 0 = 0`,
`h R = δ - u₁`, `a ≤ h' ≤ b`, `‖h‖_{C³} ≤ H`, the trace lies in `𝒴_α([0,R])` and the constant
`2²` is multiplied by the GT-CT-Y2#general-c factor. The bounds are stated on `h`, which is the
inverse of `r(u₁,·)`; translating bounds on `r(u₁,·)` in `C³` and on `1/∂_v r` into bounds on
`h` is not done here. -/
theorem gtCtInvp_trace_reparam {α δ : ℝ} {φ : ℝ × ℝ → ℝ} (hφ : MemXAlpha α δ φ)
    {u₁ : ℝ} (hu : u₁ ∈ Ico (0 : ℝ) δ) {a b H R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 3 h (Icc 0 R)) (h0 : h 0 = 0) (hRδ : h R = δ - u₁)
    (hh' : ∀ x ∈ Icc (0 : ℝ) R,
      a ≤ derivWithin h (Icc 0 R) x ∧ derivWithin h (Icc 0 R) x ≤ b)
    (hbound : ckNorm 3 R h ≤ H) :
    MemY α R (outgoingTraceData φ u₁ ∘ h) ∧
      yNorm α R (outgoingTraceData φ u₁ ∘ h) ≤
        max 1 (R ^ (1 - (α - 1 / 2))) * (Centre.y2sCY a b H α + H) *
          (2 ^ 2 * xAlphaNorm α δ φ) := by
  have hα := hφ.1
  have hα2 := hφ.2.1
  obtain ⟨hmem, hnorm⟩ := gtCtInvp_trace hφ u₁ hu
  rw [← hRδ] at hmem hnorm
  obtain ⟨hmem', hnorm'⟩ := Centre.gtCtY2_generalC ⟨hα, hα2⟩ ha hab hR hh h0 hh' hbound hmem
  refine ⟨hmem', hnorm'.trans ?_⟩
  have hH : 0 ≤ H := ckNorm_nonneg.trans hbound
  have hE : 0 ≤ max 1 (R ^ (1 - (α - 1 / 2))) := le_trans zero_le_one (le_max_left _ _)
  have hC : 0 ≤ Centre.y2sCY a b H α := by
    have hb : 0 < b := ha.trans_le hab
    unfold Centre.y2sCY
    exact le_trans (by positivity) (le_max_left _ _)
  gcongr

end Inv
end CriticalCollapse
