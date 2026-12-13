module

public import CriticalCollapse.Proofs.BpChainB.Region

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set

/-- BP-PERT-a#absorption,: the full source
region cutoff epsilon'<=epsilon5 proves the graph's stated 0.0246 contraction
bound. The isolated S9 rounding computation is unnecessary for this bound. -/
theorem bpPertA_absorption_contraction_region {p : ℕ} (hp : 2 ≤ p)
    {L A u0 lam epsPrime v0Prime : ℝ} (hL : 0 < L) (hA : 0 < A)
    (b gamma s : ℝ → ℝ) (heps : epsPrime ≤ backgroundEps5 L A)
    {q : ℝ × ℝ} (hq : q ∈ perturbationRegion p u0 lam epsPrime v0Prime b gamma s)
    (hv1 : q.2 ≤ 1) (hs : 0 ≤ s q.1) :
    (L / 4) * (8 + 2560000) * A * (q.2 * s q.1) ≤ (246 / 10000 : ℝ) := by
  rcases hq with ⟨_, hv, _, _, hP3⟩
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : (0 : ℝ) < 10 * p := by positivity
  have ha : (1 / (10 * p) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have hvpow : q.2 ≤ q.2 ^ (1 / (10 * p) : ℝ) := by
    calc
      _ = q.2 ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' hv hv1 (by positivity) ha
  have hvs : q.2 * s q.1 ≤ epsPrime :=
    (mul_le_mul_of_nonneg_right hvpow hs).trans hP3
  have heps' : epsPrime ≤ Real.log 2 / (32000000 * L * A) :=
    heps.trans (min_le_right _ _)
  have hthreshold := (le_div_iff₀ (show 0 < 32000000 * L * A by positivity)).mp heps'
  have hlog : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hmul := mul_le_mul_of_nonneg_left hvs (show 0 ≤ 32000000 * L * A by positivity)
  have hh : 32000000 * L * A * (q.2 * s q.1) ≤ 1 := by
    nlinarith only [hmul,hthreshold,hlog]
  nlinarith only [hh]

end CriticalCollapse.BpChainB
