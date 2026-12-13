module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace CriticalCollapse
namespace Geom

open Metric

/--: the triangle `Δ_J = {t₀ ≤ u ≤ v ≤ t₀ + δ}` in null coordinates `(u, v)`. -/
def loc4DeltaJ (t₀ δ : ℝ) : Set (ℝ × ℝ) :=
  {q | t₀ ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ t₀ + δ}

/--: `u₁ := max(t₀, u_p - a/4)`. -/
noncomputable def loc4U1 (t₀ a : ℝ) (p : ℝ × ℝ) : ℝ := max t₀ (p.1 - a / 4)

/--: `v₂ := min(t₀ + δ, v_p + a/4)`. -/
noncomputable def loc4V2 (t₀ δ a : ℝ) (p : ℝ × ℝ) : ℝ := min (t₀ + δ) (p.2 + a / 4)

/--: `Q_p := [u₁, u₁ + a] × [v₂ - b, v₂]`. -/
noncomputable def loc4Rect (t₀ δ a b : ℝ) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (loc4U1 t₀ a p) (loc4U1 t₀ a p + a) ×ˢ Set.Icc (loc4V2 t₀ δ a p - b) (loc4V2 t₀ δ a p)

/--: the corner `c := (u₁ + a, v₂ - b)` of `Q_p`. -/
noncomputable def loc4Corner (t₀ δ a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (loc4U1 t₀ a p + a, loc4V2 t₀ δ a p - b)

/--: the two edges of `Q_p` through the corner `c`,
`{u₁+a} × [v₂-b, v₂]` and `[u₁, u₁+a] × {v₂-b}`. -/
noncomputable def loc4CornerEdges (t₀ δ a b : ℝ) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  ({loc4U1 t₀ a p + a} ×ˢ Set.Icc (loc4V2 t₀ δ a p - b) (loc4V2 t₀ δ a p)) ∪
    (Set.Icc (loc4U1 t₀ a p) (loc4U1 t₀ a p + a) ×ˢ {loc4V2 t₀ δ a p - b})

/-- Graph node LOC4-RECT: for `0 < s_* ≤ δ`, `0 < a ≤ b := s_*/4` and
`p ∈ Δ_J` with `v_p - u_p ≥ 7s_*/8`, the rectangle `Q_p` satisfies
(i) `Q_p ⊆ Δ_J ∩ {v - u ≥ v_p - u_p - a - b}` and `Q_p ⊆ {v - u ≥ 3s_*/8}`;
(ii) its two edges through the corner lie in `{v - u ≤ v_p - u_p - a/2}`;
(iii) `Q_p ⊇ {q ∈ Δ_J : |u_q - u_p| < a/4, |v_q - v_p| < a/4}`, so `Q_p` is a relative
neighbourhood of `p` in `Δ_J`;
(iv) `Q_p = [u_c - a, u_c] × [v_c, v_c + b]`, a characteristic rectangle in the quadrant
`{u ≤ u_c, v ≥ v_c}` at its corner `c`;
(v) (use, geometric content) for every `s ≥ 7s_*/8`, every `p ∈ Δ_J` with
`7s_*/8 ≤ v_p - u_p ≤ s + a/2` has both corner edges of `Q_p` inside
`S(s) := Δ_J ∩ {v - u ≤ s}`, and `S(s + a/2) ⊆ S(s) ∪ {p ∈ Δ_J : v_p - u_p ≥ 7s_*/8}`. -/
theorem loc4Rect_geometry {t₀ δ sStar a : ℝ} (_hs : 0 < sStar) (_hsδ : sStar ≤ δ)
    (ha : 0 < a) (hab : a ≤ sStar / 4) {p : ℝ × ℝ} (hp : p ∈ loc4DeltaJ t₀ δ)
    (hpgap : 7 * sStar / 8 ≤ p.2 - p.1) :
    (loc4Rect t₀ δ a (sStar / 4) p ⊆
        loc4DeltaJ t₀ δ ∩ {q | p.2 - p.1 - a - sStar / 4 ≤ q.2 - q.1} ∧
      loc4Rect t₀ δ a (sStar / 4) p ⊆ loc4DeltaJ t₀ δ ∩ {q | 3 * sStar / 8 ≤ q.2 - q.1}) ∧
    loc4CornerEdges t₀ δ a (sStar / 4) p ⊆ {q | q.2 - q.1 ≤ p.2 - p.1 - a / 2} ∧
    ({q | q ∈ loc4DeltaJ t₀ δ ∧ |q.1 - p.1| < a / 4 ∧ |q.2 - p.2| < a / 4} ⊆
        loc4Rect t₀ δ a (sStar / 4) p ∧
      loc4Rect t₀ δ a (sStar / 4) p ∈ nhdsWithin p (loc4DeltaJ t₀ δ)) ∧
    (loc4Rect t₀ δ a (sStar / 4) p =
        Set.Icc ((loc4Corner t₀ δ a (sStar / 4) p).1 - a) (loc4Corner t₀ δ a (sStar / 4) p).1 ×ˢ
          Set.Icc (loc4Corner t₀ δ a (sStar / 4) p).2
            ((loc4Corner t₀ δ a (sStar / 4) p).2 + sStar / 4) ∧
      loc4Rect t₀ δ a (sStar / 4) p ⊆
        {q | q.1 ≤ (loc4Corner t₀ δ a (sStar / 4) p).1 ∧
          (loc4Corner t₀ δ a (sStar / 4) p).2 ≤ q.2}) ∧
    (∀ s : ℝ, 7 * sStar / 8 ≤ s →
      (∀ p' ∈ loc4DeltaJ t₀ δ, 7 * sStar / 8 ≤ p'.2 - p'.1 → p'.2 - p'.1 ≤ s + a / 2 →
        loc4CornerEdges t₀ δ a (sStar / 4) p' ⊆ loc4DeltaJ t₀ δ ∩ {q | q.2 - q.1 ≤ s}) ∧
      loc4DeltaJ t₀ δ ∩ {q | q.2 - q.1 ≤ s + a / 2} ⊆
        (loc4DeltaJ t₀ δ ∩ {q | q.2 - q.1 ≤ s}) ∪
          {q | q ∈ loc4DeltaJ t₀ δ ∧ 7 * sStar / 8 ≤ q.2 - q.1}) := by
  -- general facts for any admissible point
  have hQ : ∀ p' ∈ loc4DeltaJ t₀ δ, 7 * sStar / 8 ≤ p'.2 - p'.1 →
      ∀ q ∈ loc4Rect t₀ δ a (sStar / 4) p',
        q ∈ loc4DeltaJ t₀ δ ∧ p'.2 - p'.1 - a - sStar / 4 ≤ q.2 - q.1 := by
    intro p' hp' hgap q hq
    obtain ⟨h1, h2, h3⟩ := hp'
    obtain ⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩⟩ := hq
    have hu1 : t₀ ≤ loc4U1 t₀ a p' := le_max_left _ _
    have hu1p : loc4U1 t₀ a p' ≤ p'.1 := max_le h1 (by linarith)
    have hv2 : loc4V2 t₀ δ a p' ≤ t₀ + δ := min_le_left _ _
    have hv2p : p'.2 ≤ loc4V2 t₀ δ a p' := le_min h3 (by linarith)
    refine ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  have hE : ∀ p' : ℝ × ℝ, ∀ q ∈ loc4CornerEdges t₀ δ a (sStar / 4) p',
      q.2 - q.1 ≤ p'.2 - p'.1 - a / 2 := by
    intro p' q hq
    have hu1p : p'.1 - a / 4 ≤ loc4U1 t₀ a p' := le_max_right _ _
    have hv2p : loc4V2 t₀ δ a p' ≤ p'.2 + a / 4 := min_le_right _ _
    rcases hq with ⟨hq1, hq2, hq3⟩ | ⟨⟨hq1, hq2⟩, hq3⟩
    · simp only [Set.mem_singleton_iff] at hq1
      linarith
    · simp only [Set.mem_singleton_iff] at hq3
      linarith
  have hEsub : ∀ p' : ℝ × ℝ, loc4CornerEdges t₀ δ a (sStar / 4) p' ⊆
      loc4Rect t₀ δ a (sStar / 4) p' := by
    intro p' q hq
    have hb : 0 < sStar / 4 := by linarith
    rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq3⟩
    · simp only [Set.mem_singleton_iff] at hq1
      exact ⟨⟨by linarith, by linarith⟩, hq2⟩
    · simp only [Set.mem_singleton_iff] at hq3
      exact ⟨hq1, ⟨by linarith, by linarith⟩⟩
  have hball : {q | q ∈ loc4DeltaJ t₀ δ ∧ |q.1 - p.1| < a / 4 ∧ |q.2 - p.2| < a / 4} ⊆
      loc4Rect t₀ δ a (sStar / 4) p := by
    rintro q ⟨⟨hq1, hq2, hq3⟩, hu, hv⟩
    rw [abs_lt] at hu hv
    have hu1 : loc4U1 t₀ a p ≤ q.1 := max_le hq1 (by linarith)
    have hu1' : p.1 - a / 4 ≤ loc4U1 t₀ a p := le_max_right _ _
    have hv2 : q.2 ≤ loc4V2 t₀ δ a p := le_min hq3 (by linarith)
    have hv2' : loc4V2 t₀ δ a p ≤ p.2 + a / 4 := min_le_right _ _
    exact ⟨⟨hu1, by linarith⟩, ⟨by linarith, hv2⟩⟩
  refine ⟨⟨fun q hq => hQ p hp hpgap q hq, fun q hq => ?_⟩, fun q hq => hE p q hq,
    ⟨hball, ?_⟩, ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hQ p hp hpgap q hq
    exact ⟨h1, show 3 * sStar / 8 ≤ q.2 - q.1 by linarith⟩
  · rw [Metric.mem_nhdsWithin_iff]
    refine ⟨a / 4, by linarith, fun q ⟨hq, hqD⟩ => hball ⟨hqD, ?_, ?_⟩⟩
    · have := (Metric.mem_ball.mp hq)
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at this
      exact this.1
    · have := (Metric.mem_ball.mp hq)
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at this
      exact this.2
  · simp only [loc4Rect, loc4Corner, add_sub_cancel_right, sub_add_cancel]
  · rintro q ⟨⟨-, hq2⟩, ⟨hq3, -⟩⟩
    exact ⟨hq2, hq3⟩
  · intro p' hp' hgap hle q hq
    refine ⟨(hQ p' hp' hgap q (hEsub p' hq)).1, ?_⟩
    have := hE p' q hq
    show q.2 - q.1 ≤ s
    linarith
  · rintro q ⟨hqD, hq⟩
    by_cases h : q.2 - q.1 ≤ s
    · exact Or.inl ⟨hqD, h⟩
    · exact Or.inr ⟨hqD, by linarith⟩

end Geom
end CriticalCollapse
