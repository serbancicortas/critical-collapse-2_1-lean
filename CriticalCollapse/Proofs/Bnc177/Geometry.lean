module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Bnc177

open Set

/-- Graph node BNC09-Rp-LOC#uniqueness: every point of the
source square belongs either to the small corner square or to one of the two
overlapping rectangles, when the corner cutoff lies below the outer cutoff. -/
theorem bnc09Rp_cover_point {η η' x y : ℝ} (hη' : 0 < η')
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    (x ∈ Icc 0 η' ∧ y ∈ Icc 0 η') ∨
      (x ∈ Icc 0 η' ∧ y ∈ Icc (η' / 2) η) ∨
      (x ∈ Icc (η' / 2) η ∧ y ∈ Icc 0 η) := by
  by_cases hx' : x ≤ η'
  · by_cases hy' : y ≤ η'
    · exact Or.inl ⟨⟨hx.1, hx'⟩, ⟨hy.1, hy'⟩⟩
    · have hyhalf : η' / 2 ≤ y := by
        by_contra hn
        have : y ≤ η' := by linarith
        exact hy' this
      exact Or.inr (Or.inl ⟨⟨hx.1, hx'⟩, ⟨hyhalf, hy.2⟩⟩)
  · have hxhalf : η' / 2 ≤ x := by
      by_contra hn
      have : x ≤ η' := by linarith
      exact hx' this
    exact Or.inr (Or.inr ⟨⟨hxhalf, hx.2⟩, hy⟩)

/-- Graph node BNC09-Rp-LOC#uniqueness: equality on the
three source regions assembles to equality on the full quadrant square. -/
theorem bnc09Rp_eqOn_of_cover {η η' : ℝ} (hη' : 0 < η')
    {f g : ℝ × ℝ → ℝ}
    (hQ : EqOn f g (Icc 0 η' ×ˢ Icc 0 η'))
    (hA : EqOn f g (Icc 0 η' ×ˢ Icc (η' / 2) η))
    (hB : EqOn f g (Icc (η' / 2) η ×ˢ Icc 0 η)) :
    EqOn f g (Icc 0 η ×ˢ Icc 0 η) := by
  intro p hp
  rcases p with ⟨x, y⟩
  change x ∈ Icc 0 η ∧ y ∈ Icc 0 η at hp
  rcases bnc09Rp_cover_point hη' hp.1 hp.2 with hq | ha | hb
  · exact hQ ⟨hq.1, hq.2⟩
  · exact hA ⟨ha.1, ha.2⟩
  · exact hB ⟨hb.1, hb.2⟩

/-- A continuous strictly positive function on a nonempty compact set has a
uniform positive lower bound. This is the compactness step used to obtain the
GT-17 rectangle radius hypotheses in BNC-04 and BNC09-Rp-LOC#uniqueness. -/
theorem positive_lower_bound_of_compact {K : Set ℝ} {f : ℝ → ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hcont : ContinuousOn f K)
    (hpos : ∀ x ∈ K, 0 < f x) : ∃ c > 0, ∀ x ∈ K, c ≤ f x := by
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hcont
  refine ⟨f x₀, hpos x₀ hx₀, ?_⟩
  intro x hx
  exact hmin hx

/-- Graph nodes BNC-04p and BNC09-Rp-LOC#uniqueness: positive radius on a compact spacetime rectangle has
a positive uniform lower bound, as required to invoke GT-17. -/
theorem bnc_positiveRadius_rectangleLowerBound {K : Set (ℝ × ℝ)}
    {r : ℝ × ℝ → ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (hcont : ContinuousOn r K) (hpos : ∀ p ∈ K, 0 < r p) :
    ∃ r₀ > 0, ∀ p ∈ K, r₀ ≤ r p := by
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hcont
  exact ⟨r p₀, hpos p₀ hp₀, fun p hp => hmin hp⟩

end CriticalCollapse.Bnc177
