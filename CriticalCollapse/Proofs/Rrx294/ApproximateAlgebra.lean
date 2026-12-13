module

public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.NCData.Regions

@[expose] public section
namespace CriticalCollapse.Rrx294
open Elem NCData

/-- Graph node RR-65-1:
exact scaled-gamma identity, with the source `G=2 T^(c^2)/gamma`. -/
theorem rr651_gammaIdentity {eps T g c : ℝ} (hT : 0 < T) (hg : 0 < g) :
    T ^ ((cEps c eps) ^ 2) /
        ((2 : ℝ) ^ (eps * (2 - eps)) * g ^ ((1 - eps) ^ 2)) =
      (2 * T ^ (c ^ 2) / g) ^ ((1 - eps) ^ 2) / 2 := by
  have hs : (cEps c eps) ^ 2 = c ^ 2 * (1 - eps) ^ 2 := by
    unfold cEps
    ring
  have htwo : (2 : ℝ) ^ ((1 - eps) ^ 2) * 2 ^ (eps * (2 - eps)) = 2 := by
    rw [← Real.rpow_add (by norm_num), show (1 - eps) ^ 2 + eps * (2 - eps) = 1 by ring]
    norm_num
  rw [hs, Real.rpow_mul hT.le, Real.div_rpow (by positivity) hg.le,
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg hT.le _)]
  have hgq : g ^ ((1 - eps) ^ 2) ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
  have h2q : (2 : ℝ) ^ (eps * (2 - eps)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp
  nlinarith [htwo]

/-- Graph node RR-65-1:
the cutoff normalization gives the exact power factor between four and sixteen. -/
theorem rr651_cutoffFactor {eps c : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1) :
    (|uEps eps| ^ (c ^ 2 + 2)) ^ ((1 - eps) ^ 2) =
      |uEps eps| ^ ((cEps c eps) ^ 2 + 2) * (2 : ℝ) ^ (2 * (2 - eps)) ∧
    4 * |uEps eps| ^ ((cEps c eps) ^ 2 + 2) ≤
      (|uEps eps| ^ (c ^ 2 + 2)) ^ ((1 - eps) ^ 2) ∧
    (|uEps eps| ^ (c ^ 2 + 2)) ^ ((1 - eps) ^ 2) ≤
      16 * |uEps eps| ^ ((cEps c eps) ^ 2 + 2) := by
  have hT : 0 < |uEps eps| := abs_pos.mpr (uEps_neg heps).ne
  have hfactor : |uEps eps| ^ (-2 * eps * (2 - eps)) =
      (2 : ℝ) ^ (2 * (2 - eps)) := by
    rw [bn01_abs_rpow]
    congr 1
    field_simp
  have heq : (|uEps eps| ^ (c ^ 2 + 2)) ^ ((1 - eps) ^ 2) =
      |uEps eps| ^ ((cEps c eps) ^ 2 + 2) * (2 : ℝ) ^ (2 * (2 - eps)) := by
    rw [← Real.rpow_mul hT.le, ← hfactor, ← Real.rpow_add hT]
    congr 1
    unfold cEps
    ring
  have hlo : (4 : ℝ) ≤ 2 ^ (2 * (2 - eps)) := by
    calc
      (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hhi : (2 : ℝ) ^ (2 * (2 - eps)) ≤ 16 := by
    calc
      _ ≤ 2 ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 16 := by norm_num
  have hnonneg := Real.rpow_nonneg hT.le ((cEps c eps) ^ 2 + 2)
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hlo hnonneg]
  · rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hhi hnonneg]

/-- Graph node RR-65-1:
the two direct algebraic conclusions in its graph contract. -/
theorem rr651 {eps c g : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1 / 16) (hg : 0 < g) :
    |uEps eps| ^ ((cEps c eps) ^ 2) /
        ((2 : ℝ) ^ (eps * (2 - eps)) * g ^ ((1 - eps) ^ 2)) =
      (2 * |uEps eps| ^ (c ^ 2) / g) ^ ((1 - eps) ^ 2) / 2 ∧
    4 * |uEps eps| ^ ((cEps c eps) ^ 2 + 2) ≤
      (|uEps eps| ^ (c ^ 2 + 2)) ^ ((1 - eps) ^ 2) ∧
    (|uEps eps| ^ (c ^ 2 + 2)) ^ ((1 - eps) ^ 2) ≤
      16 * |uEps eps| ^ ((cEps c eps) ^ 2 + 2) := by
  exact ⟨rr651_gammaIdentity (abs_pos.mpr (uEps_neg heps).ne) hg,
    (rr651_cutoffFactor (c := c) heps (by linarith)).2⟩

end CriticalCollapse.Rrx294
