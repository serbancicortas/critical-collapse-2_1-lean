module

public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapFunctionals
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapTruncation

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory

/-- Graph node RII-BC (RII-MAIN-GAPS §6.2–6.3): exact conversion
between a normalized source functional and its unnormalized bound. -/
theorem normalized_source_bound_iff {x T δ e K : ℝ} (hx : 0 < x) (hT : 0 < T) :
    x ^ (-δ) * T⁻¹ * e ≤ K ↔ e ≤ K * x ^ δ * T := by
  rw [Real.rpow_neg hx.le]
  have H := (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hx δ) hT) :
    e / (x ^ δ * T) ≤ K ↔ e ≤ K * (x ^ δ * T))
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using H

/-- Graph node RII-BC (RII-MAIN-GAPS §6.3 BS3): the actual geometric
functional sublevels give precisely A3 and A4 and discharge the 1/8 truncation
with one source-parameter cutoff. No positivity premise for the outgoing
derivative is added to the bootstrap hypotheses. -/
theorem bootstrapQII_geometric_sublevels (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D Q : Set (ℝ × ℝ),
      ∀ Ω2 r φ φa : ℝ × ℝ → ℝ, ∀ p ∈ regionII c Λ uIn,
      bootstrapQII n c Λ D Q Ω2 r φ φa 2 p ≤ 1 →
      bootstrapQII n c Λ D Q Ω2 r φ φa 3 p ≤ 1 →
      1 / 4 ≤ partialV D r p ∧ max (partialV D r p) (1 / 8) = partialV D r p ∧
      |Ω2 p / partialV D r p - gammaA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) *
          (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ))⁻¹ ∧
      |partialV D r p - dvRA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) *
          (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
  obtain ⟨U, hU, HT⟩ := riiBc_truncation_inactive n hn Λ hΛ
  refine ⟨U, hU, ?_⟩
  intro c hc uIn huIn D Q Ω2 r φ φa p hp hq3 hq4
  have hx : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  let T := 1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)
  have hT : 0 < T := by dsimp [T]; positivity
  have H4 : |p.1| ^ (-((2 - alphaC c) / 2)) * T⁻¹ *
      |partialV D r p - dvRA c Λ p| ≤ 1 := by
    change |p.1| ^ (-(2 - alphaC c) / 2) * T⁻¹ *
      |partialV D r p - dvRA c Λ p| ≤ 1 at hq4
    simpa only [neg_div] using hq4
  have hA4 : |partialV D r p - dvRA c Λ p| ≤ |p.1| ^ ((2 - alphaC c) / 2) * T := by
    simpa only [one_mul] using (normalized_source_bound_iff hx hT).1 H4
  obtain ⟨hlo, hmax⟩ := HT c hc uIn huIn p hp (partialV D r p) hA4
  let G := |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ)
  have hG : 0 < G := by dsimp [G]; positivity
  have H3 : |p.1| ^ (-((2 - alphaC c) / 2)) * (G⁻¹)⁻¹ *
      |Ω2 p / partialV D r p - gammaA c Λ p| ≤ 1 := by
    change |p.1| ^ (-(2 - alphaC c) / 2) * G *
      |Ω2 p / max (partialV D r p) (1 / 8) - gammaA c Λ p| ≤ 1 at hq3
    simpa only [neg_div, inv_inv, hmax] using hq3
  have hA3 := (normalized_source_bound_iff hx (inv_pos.mpr hG)).1 H3
  exact ⟨hlo, hmax, by simpa only [one_mul] using hA3, hA4⟩

end CriticalCollapse.RiiOwnerA
