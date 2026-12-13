module

public import CriticalCollapse.Proofs.Core239.Constants

@[expose] public section
namespace CriticalCollapse.Core239
open Set Filter Topology

/-- Graph node CTX-VC: after the old interval
and its lower-order bounds are fixed, a positive extension length makes
both datum-dependent power terms small and remains inside the cone-data
radius. The extra lower-order motion cap is the bound used at L.639. -/
theorem ctxVc_chooseEpsilon {β η K R C ρs ρ₁ : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hρ : ρs < ρ₁) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ R * ε ^ β ≤ 1 / 2 ∧ C * ε ^ β ≤ 1 / 4 ∧
      ρs + ε < ρ₁ ∧ ε * (K + 1) ≤ 1 / 8 := by
  have hp : Continuous (fun x : ℝ => x ^ β) := Real.continuous_rpow_const hβ.le
  have hz : (0 : ℝ) ^ β = 0 := Real.zero_rpow hβ.ne'
  have hR : ∀ᶠ x in 𝓝 (0 : ℝ), R * x ^ β < 1 / 2 :=
    (continuous_const.mul hp).continuousAt.eventually
      (gt_mem_nhds (by change R * (0 : ℝ) ^ β < 1 / 2; rw [hz, mul_zero]; norm_num))
  have hC : ∀ᶠ x in 𝓝 (0 : ℝ), C * x ^ β < 1 / 4 :=
    (continuous_const.mul hp).continuousAt.eventually
      (gt_mem_nhds (by change C * (0 : ℝ) ^ β < 1 / 4; rw [hz, mul_zero]; norm_num))
  have hrad : ∀ᶠ x in 𝓝 (0 : ℝ), ρs + x < ρ₁ :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using hρ))
  have hmove : ∀ᶠ x in 𝓝 (0 : ℝ), x * (K + 1) < 1 / 8 :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff.mp (((hR.and hC).and hrad).and hmove)
  let ε := min η (d / 2)
  have he : 0 < ε := lt_min hη (by positivity)
  have heD : dist ε 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_of_pos he]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hh := hb heD
  exact ⟨ε, he, min_le_left _ _, hh.1.1.1.le, hh.1.1.2.le, hh.1.2, hh.2.le⟩

/-- Graph node CTX-VC, top-order invariance arithmetic
: the source R absorbs the trace term linear in
the top Holder bound using smallness from the whole triangle length. -/
theorem ctxVc_absorbTop {A Y M c₀ c₁ H d R Q : ℝ}
    (hA : 0 ≤ A) (hY : 0 ≤ Y) (hM : 0 ≤ M) (hc₀ : 0 ≤ c₀)
    (_hc₁ : 0 ≤ c₁) (hH : 0 ≤ H) (_hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hR : R = 2 * A * (Y * M + 4 * c₀) + H)
    (hsmall : 8 * A * c₁ * d ≤ 1 / 2)
    (hQ : Q ≤ A * (Y * M + 4 * d * (c₀ + c₁ * R))) : Q ≤ R := by
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hdC : d * c₀ ≤ c₀ := by nlinarith
  have hcoeff : 4 * A * c₁ * d ≤ 1 / 2 := by nlinarith
  have hterm : 4 * A * c₁ * d * R ≤ R / 2 := by nlinarith
  have hconst : A * (Y * M + 4 * d * c₀) ≤ R / 2 := by nlinarith
  nlinarith

end CriticalCollapse.Core239
