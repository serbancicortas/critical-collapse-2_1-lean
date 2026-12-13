module

public import CriticalCollapse.Proofs.Reg41.Assembly
public import CriticalCollapse.Proofs.Reg41.Integrate
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

namespace CriticalCollapse.B0

open Set Filter Topology Elem

/-- Graph node B0-REG41, R0.4/S1: the chart image
of Region II is the closed lower epigraph of the continuous curve, with the upper edge removed. -/
theorem reg41_region_iff {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {p : ℝ × ℝ} : p ∈ toUV n '' regionII n Λ uIn ↔
      uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VC n Λ p.1 ≤ p.2 ∧ p.2 < 0 := by
  constructor
  · rintro ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩
    exact ⟨h1, h2, (b0Vchart_le_iff hn (b0vC_neg n hΛ h2) h4).2 h3,
      b0Vchart_neg h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(p.1, b0vOfV n p.2), ⟨h1, h2, ?_, b0vOfV_neg h4⟩, ?_⟩
    · apply (b0Vchart_le_iff hn (b0vC_neg n hΛ h2) (b0vOfV_neg h4)).1
      rw [b0Vchart_b0vOfV hn h4]
      exact h3
    · simp [toUV, b0Vchart_b0vOfV hn h4]

/-- Graph node B0-REG41, R0.4/S1: every point of
Region II, including its initial edge and curve edge, is a limit of interior points.
This discharges the domain premise of within-set mixed-partial commutation. -/
theorem reg41_subset_closure_interior {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0) :
    toUV n '' regionII n Λ uIn ⊆ closure (interior (toUV n '' regionII n Λ uIn)) := by
  let S : Set (ℝ × ℝ) := {p | uIn < p.1 ∧ p.1 < 0 ∧ b0VC n Λ p.1 < p.2 ∧ p.2 < 0}
  have hSo : IsOpen S :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt ((b0VC_continuous n Λ).comp continuous_fst) continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))
  have hSR : S ⊆ toUV n '' regionII n Λ uIn := fun p hp =>
    (reg41_region_iff hn hΛ).2 ⟨hp.1.le, hp.2.1, hp.2.2.1.le, hp.2.2.2⟩
  intro p hp
  apply closure_mono (hSo.subset_interior_iff.2 hSR)
  obtain ⟨hu, hu0, hVC, hV0⟩ := (reg41_region_iff hn hΛ).1 hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min (ε / 2) (-p.2 / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have hte : t ≤ ε / 2 := min_le_left _ _
  have htV : t ≤ -p.2 / 2 := min_le_right _ _
  have hV' : b0VC n Λ p.1 < p.2 + t := by linarith
  have hV'0 : p.2 + t < 0 := by linarith
  have h1 : ∀ᶠ u in 𝓝[>] p.1, b0VC n Λ u < p.2 + t :=
    ((b0VC_continuous n Λ).continuousAt.eventually_lt continuousAt_const hV').filter_mono
      nhdsWithin_le_nhds
  have h2 : ∀ᶠ u in 𝓝[>] p.1, p.1 < u := self_mem_nhdsWithin
  have h3 : ∀ᶠ u in 𝓝[>] p.1, u < 0 :=
    (eventually_lt_nhds hu0).filter_mono nhdsWithin_le_nhds
  have h4 : ∀ᶠ u in 𝓝[>] p.1, dist u p.1 < ε :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds p.1 hε)
  obtain ⟨u, huVC, huu, hu0', hue⟩ := (h1.and (h2.and (h3.and h4))).exists
  refine ⟨(u, p.2 + t), ⟨lt_of_le_of_lt hu huu, hu0', huVC, hV'0⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨by simpa only [dist_comm] using hue, ?_⟩
  rw [Real.dist_eq]
  rw [show p.2 - (p.2 + t) = -t by ring, abs_neg, abs_of_pos ht]
  linarith

end CriticalCollapse.B0
