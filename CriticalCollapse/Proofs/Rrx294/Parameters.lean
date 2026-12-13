module

public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.NCData.DifferenceOperators

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set Filter NCData Elem
open scoped Topology

/-- Graph node RR-P, item P2:
exact parameter shifts and their uniform bounds on the source parameter interval. -/
theorem rrP_parameterShifts {c eps : ℝ} (hc0 : (7 / 8 : ℝ) ≤ c ^ 2)
    (hc1 : c ^ 2 < 1) (he0 : 0 ≤ eps) (he1 : eps ≤ 1 / 16) :
    c ^ 2 - (cEps c eps) ^ 2 = eps * (2 - eps) * c ^ 2 ∧
    eps * c ^ 2 ≤ c ^ 2 - (cEps c eps) ^ 2 ∧
    c ^ 2 - (cEps c eps) ^ 2 ≤ 2 * eps ∧
    (3 / 4 : ℝ) < (cEps c eps) ^ 2 ∧
    (cEps c eps) ^ 2 ≤ c ^ 2 ∧
    0 ≤ c ^ 2 * (c ^ 2 + 1) - alphaEps c eps ∧
    c ^ 2 * (c ^ 2 + 1) - alphaEps c eps ≤ 6 * eps ∧
    0 ≤ (-2 - 1 / (2 * c ^ 2)) - zEps c eps ∧
    (-2 - 1 / (2 * c ^ 2)) - zEps c eps ≤ 2 * eps := by
  have hshift : c ^ 2 - (cEps c eps) ^ 2 = eps * (2 - eps) * c ^ 2 := by
    unfold cEps
    ring
  have hs : (cEps c eps) ^ 2 = (1 - eps) ^ 2 * c ^ 2 := by
    simp only [cEps, mul_pow]
  have ht0 : (15 / 16 : ℝ) ≤ 1 - eps := by linarith
  have ht1 : 1 - eps ≤ 1 := by linarith
  have ht2 : (225 / 256 : ℝ) ≤ (1 - eps) ^ 2 := by nlinarith only [ht0]
  have ht3 : (1 - eps) ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
  have hcl : (3 / 4 : ℝ) < (cEps c eps) ^ 2 := by
    rw [hs]
    nlinarith only [hc0, ht2]
  have hcu : (cEps c eps) ^ 2 ≤ c ^ 2 := by
    rw [hs]
    nlinarith only [hc0, ht3]
  have hd0 : eps * c ^ 2 ≤ c ^ 2 - (cEps c eps) ^ 2 := by
    rw [hshift]
    nlinarith [mul_nonneg he0 (sq_nonneg c)]
  have hd1 : c ^ 2 - (cEps c eps) ^ 2 ≤ 2 * eps := by
    rw [hshift]
    have he2 : 0 ≤ eps * (2 - eps) := mul_nonneg he0 (by linarith)
    have := mul_le_mul_of_nonneg_left hc1.le he2
    nlinarith [sq_nonneg eps]
  have hfactor : c ^ 2 * (c ^ 2 + 1) - alphaEps c eps =
      (c ^ 2 - (cEps c eps) ^ 2) * (c ^ 2 + (cEps c eps) ^ 2 + 1) := by
    unfold alphaEps
    ring
  have ha0 : 0 ≤ c ^ 2 * (c ^ 2 + 1) - alphaEps c eps := by
    rw [hfactor]
    exact mul_nonneg (sub_nonneg.mpr hcu) (by positivity)
  have ha1 : c ^ 2 * (c ^ 2 + 1) - alphaEps c eps ≤ 6 * eps := by
    rw [hfactor]
    have hfac : c ^ 2 + (cEps c eps) ^ 2 + 1 ≤ 3 := by linarith
    calc
      _ ≤ (2 * eps) * 3 := mul_le_mul hd1 hfac (by positivity) (by positivity)
      _ = _ := by ring
  have hcpos : 0 < c ^ 2 := by linarith
  have hcepos : 0 < (cEps c eps) ^ 2 := by linarith
  have hz : (-2 - 1 / (2 * c ^ 2)) - zEps c eps =
      eps * (2 - eps) / (2 * (cEps c eps) ^ 2) := by
    unfold zEps
    field_simp [show c ≠ 0 from fun h => by simp [h] at hcpos,
      show cEps c eps ≠ 0 from fun h => by simp [h] at hcepos]
    nlinarith [hshift]
  have hz0 : 0 ≤ (-2 - 1 / (2 * c ^ 2)) - zEps c eps := by
    rw [hz]
    exact div_nonneg (mul_nonneg he0 (by linarith)) (by positivity)
  have hz1 : (-2 - 1 / (2 * c ^ 2)) - zEps c eps ≤ 2 * eps := by
    rw [hz, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg he0 (show 0 ≤ (cEps c eps) ^ 2 - 3 / 4 by linarith)]
  exact ⟨hshift, hd0, hd1, hcl, hcu, ha0, ha1, hz0, hz1⟩

/-- Graph node RR-P, item P1(i):
the strip has an epsilon-uniform logarithmic width. -/
theorem rrP_logWidth {eps U : ℝ} (heps : 0 < eps)
    (hU : |uEps eps| ≤ U) (hU1 : U ≤ 1) :
    eps * |Real.log U| ≤ Real.log 2 := by
  have hT : 0 < |uEps eps| := abs_pos.mpr (uEps_neg heps).ne
  have hUp : 0 < U := lt_of_lt_of_le hT hU
  have hlog := Real.log_le_log hT hU
  have htlog : Real.log |uEps eps| = -(1 / eps) * Real.log 2 := by
    rw [abs_uEps, Real.log_rpow (by norm_num)]
  rw [htlog] at hlog
  rw [abs_of_nonpos (Real.log_nonpos hUp.le hU1)]
  have := mul_le_mul_of_nonneg_left hlog heps.le
  have he : eps * (1 / eps) = 1 := by field_simp
  have hn : eps * (-(1 / eps) * Real.log 2) = -Real.log 2 := by
    calc
      _ = -(eps * (1 / eps)) * Real.log 2 := by ring
      _ = _ := by rw [he]; ring
  rw [hn] at this
  linarith

/-- Graph node RR-P, item P1(ii):
all O(epsilon) exponent changes are uniformly bounded on the strip. -/
theorem rrP_powerWidth {eps U : ℝ} (heps : 0 < eps)
    (hU : |uEps eps| ≤ U) (hU1 : U ≤ 1) (a : ℝ) :
    (2 : ℝ) ^ (-|a|) ≤ U ^ (a * eps) ∧
    U ^ (a * eps) ≤ (2 : ℝ) ^ |a| := by
  have hUp : 0 < U := lt_of_lt_of_le (abs_pos.mpr (uEps_neg heps).ne) hU
  have hw := rrP_logWidth heps hU hU1
  have hab : |Real.log U * (a * eps)| ≤ Real.log 2 * |a| := by
    rw [abs_mul, abs_mul, abs_of_pos heps]
    nlinarith [abs_nonneg a]
  rw [abs_le] at hab
  constructor
  · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos hUp, Real.exp_le_exp]
    nlinarith [hab.1]
  · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos hUp, Real.exp_le_exp]
    exact hab.2

/-- Graph node RR-P, item P1(iii):
every fixed positive power of the epsilon cutoff is eventually at most epsilon squared. -/
theorem rrP_cutoffPower_sq {b : ℝ} (hb : 0 < b) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, |uEps eps| ^ b ≤ eps ^ 2 := by
  filter_upwards [bn01_rpow_le_eps (show 0 < b / 2 by positivity),
    self_mem_nhdsWithin] with eps he heps
  have h0 : 0 ≤ |uEps eps| ^ (b / 2) := Real.rpow_nonneg (abs_nonneg _) _
  have hh := sq_le_sq₀ h0 (show 0 ≤ eps from le_of_lt heps)
  have hpow : (|uEps eps| ^ (b / 2)) ^ 2 = |uEps eps| ^ b := by
    rw [← Real.rpow_mul_natCast (abs_nonneg _)]
    congr 1
    ring
  rw [hpow] at hh
  exact hh.mpr he

end CriticalCollapse.Rrx294
