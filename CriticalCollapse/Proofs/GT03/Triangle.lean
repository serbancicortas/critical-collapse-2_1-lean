module

public import Mathlib

@[expose] public section

/-!
# Closure-interior helpers for closed characteristic triangles

Discharge of the typing clause `p ∈ closure (interior D)` of GT-03 (graph amendment,
; review) on closed triangles
`u ≤ v` cut out of a box, such as the centre triangle `Δ(t₀, t₀ + δ) = (t₀ ≤ u ≤ v ≤ t₀ + δ)`
of GT-14p#constraints-and-rc ( L.509-514), and on relatively
open pieces of them. Closed rectangles are covered by `closure_interior_rect`
(`Proofs/Goursat/GT17.lean`).
-/

namespace CriticalCollapse
namespace GT03

open Set

/-- Every point of a relatively open piece `U ∩ S` of a convex set `S ⊆ ℝ²` with nonempty
interior is accumulated by interior points of `U ∩ S`. -/
lemma mem_closure_interior_of_convex_inter_open {S U : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    (hint : (interior S).Nonempty) (hU : IsOpen U) {p : ℝ × ℝ} (hp : p ∈ U ∩ S) :
    p ∈ closure (interior (U ∩ S)) := by
  have hcl : closure (interior S) = closure S :=
    hS.closure_interior_eq_closure_of_nonempty_interior hint
  have h1 : p ∈ U ∩ closure (interior S) := by
    rw [hcl]; exact ⟨hp.1, subset_closure hp.2⟩
  refine closure_mono ?_ (hU.inter_closure h1)
  rw [interior_inter, hU.interior_eq]

/-- Every point of a convex set `S ⊆ ℝ²` with nonempty interior is accumulated by interior
points of `S`. -/
lemma mem_closure_interior_of_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    (hint : (interior S).Nonempty) {p : ℝ × ℝ} (hp : p ∈ S) : p ∈ closure (interior S) := by
  simpa using mem_closure_interior_of_convex_inter_open hS hint isOpen_univ ⟨mem_univ p, hp⟩

/-- The closed triangle `u ≤ v` cut out of the box `[u₀, u₁] × [v₀, v₁]` is convex. -/
lemma convex_triangleBox (u₀ u₁ v₀ v₁ : ℝ) :
    Convex ℝ {q : ℝ × ℝ | u₀ ≤ q.1 ∧ q.1 ≤ u₁ ∧ v₀ ≤ q.2 ∧ q.2 ≤ v₁ ∧ q.1 ≤ q.2} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := hy
  obtain rfl : b = 1 - a := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb,
      mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb,
      mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb,
      mul_le_mul_of_nonneg_left hx4 ha, mul_le_mul_of_nonneg_left hy4 hb,
      mul_le_mul_of_nonneg_left hx5 ha, mul_le_mul_of_nonneg_left hy5 hb]

/-- The closed triangle `(u ≤ v) ∩ [u₀, u₁] × [v₀, v₁]` has nonempty interior when
`u₀ < u₁`, `v₀ < v₁` and `u₀ < v₁`. -/
lemma interior_triangleBox_nonempty {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (huv : u₀ < v₁) :
    (interior {q : ℝ × ℝ | u₀ ≤ q.1 ∧ q.1 ≤ u₁ ∧ v₀ ≤ q.2 ∧ q.2 ≤ v₁ ∧ q.1 ≤ q.2}).Nonempty := by
  set ε := min (min (u₁ - u₀) (v₁ - v₀)) (v₁ - u₀) / 3 with hε
  have hε0 : 0 < ε := by
    rw [hε]; apply div_pos _ (by norm_num)
    exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have h1 : ε < u₁ - u₀ := by
    have : min (min (u₁ - u₀) (v₁ - v₀)) (v₁ - u₀) ≤ u₁ - u₀ :=
      (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have h2 : ε < v₁ - v₀ := by
    have : min (min (u₁ - u₀) (v₁ - v₀)) (v₁ - u₀) ≤ v₁ - v₀ :=
      (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h3 : 2 * ε < v₁ - u₀ := by
    have : min (min (u₁ - u₀) (v₁ - v₀)) (v₁ - u₀) ≤ v₁ - u₀ := min_le_right _ _
    linarith
  set O : Set (ℝ × ℝ) := {q | u₀ < q.1 ∧ q.1 < u₁ ∧ v₀ < q.2 ∧ q.2 < v₁ ∧ q.1 < q.2}
  have hsub : O ⊆ {q : ℝ × ℝ | u₀ ≤ q.1 ∧ q.1 ≤ u₁ ∧ v₀ ≤ q.2 ∧ q.2 ≤ v₁ ∧ q.1 ≤ q.2} :=
    fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.1.le, hq.2.2.2.2.le⟩
  have hO : IsOpen O := by
    refine (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_fst continuous_snd))))
  exact ⟨(u₀ + ε, v₁ - ε), interior_maximal hsub hO
    ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith,
      by simp only; linarith, by simp only; linarith⟩⟩

/-- Every point of a relatively open piece `U ∩ T` of the closed triangle
`T = (u ≤ v) ∩ [u₀, u₁] × [v₀, v₁]` (`u₀ < u₁`, `v₀ < v₁`, `u₀ < v₁`) is accumulated by interior
points of `U ∩ T`. This discharges the closure-interior clause of GT-03 there. -/
lemma mem_closure_interior_triangleBox {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (huv : u₀ < v₁) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {p : ℝ × ℝ}
    (hp : p ∈ U ∩ {q : ℝ × ℝ | u₀ ≤ q.1 ∧ q.1 ≤ u₁ ∧ v₀ ≤ q.2 ∧ q.2 ≤ v₁ ∧ q.1 ≤ q.2}) :
    p ∈ closure (interior
      (U ∩ {q : ℝ × ℝ | u₀ ≤ q.1 ∧ q.1 ≤ u₁ ∧ v₀ ≤ q.2 ∧ q.2 ≤ v₁ ∧ q.1 ≤ q.2})) :=
  mem_closure_interior_of_convex_inter_open (convex_triangleBox u₀ u₁ v₀ v₁)
    (interior_triangleBox_nonempty hu hv huv) hU hp

/-- The closed centre triangle `Δ(a, b) = (a ≤ u ≤ v ≤ b)` is convex. -/
lemma convex_centreTriangle (a b : ℝ) :
    Convex ℝ {q : ℝ × ℝ | a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b} := by
  intro x hx y hy s t hs ht hst
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain rfl : t = 1 - s := by linarith
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [mul_le_mul_of_nonneg_left hx1 hs, mul_le_mul_of_nonneg_left hy1 ht,
      mul_le_mul_of_nonneg_left hx2 hs, mul_le_mul_of_nonneg_left hy2 ht,
      mul_le_mul_of_nonneg_left hx3 hs, mul_le_mul_of_nonneg_left hy3 ht]

/-- The closed centre triangle `Δ(a, b) = (a ≤ u ≤ v ≤ b)` has nonempty interior when `a < b`. -/
lemma interior_centreTriangle_nonempty {a b : ℝ} (hab : a < b) :
    (interior {q : ℝ × ℝ | a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b}).Nonempty := by
  set O : Set (ℝ × ℝ) := {q | a < q.1 ∧ q.1 < q.2 ∧ q.2 < b}
  have hsub : O ⊆ {q : ℝ × ℝ | a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b} :=
    fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  refine ⟨(a + (b - a) / 3, a + 2 * (b - a) / 3), interior_maximal hsub hO ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp only <;> linarith

/-- Every point of a relatively open piece `U ∩ Δ(a, b)` of the closed centre triangle
`Δ(a, b) = (a ≤ u ≤ v ≤ b)`, `a < b` (e.g. `Δ(t₀, t₀ + δ)` of GT-14p#constraints-and-rc), is
accumulated by interior points of `U ∩ Δ(a, b)`. This discharges the closure-interior clause of
GT-03 there; take `U = univ` for the whole triangle. -/
lemma mem_closure_interior_centreTriangle {a b : ℝ} (hab : a < b) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {p : ℝ × ℝ}
    (hp : p ∈ U ∩ {q : ℝ × ℝ | a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b}) :
    p ∈ closure (interior (U ∩ {q : ℝ × ℝ | a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b})) :=
  mem_closure_interior_of_convex_inter_open (convex_centreTriangle a b)
    (interior_centreTriangle_nonempty hab) hU hp

end GT03
end CriticalCollapse
