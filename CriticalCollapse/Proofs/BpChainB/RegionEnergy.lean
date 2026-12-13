module

public import CriticalCollapse.Proofs.BpChainB.Region

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set

/-- BP-PERT-a#absorption and BP-PERT-b#terms,:
P1 in the actual source region implies |u|>=v^p. -/
theorem perturbationRegion_P1 {p : ℕ} (hp : 2 ≤ p)
    {u0 lam epsPrime v0Prime : ℝ} {b gamma s : ℝ → ℝ} {q : ℝ × ℝ}
    (hq : q ∈ perturbationRegion p u0 lam epsPrime v0Prime b gamma s) :
    q.2 ^ p ≤ |q.1| := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hv := hq.2.1
  have hvpow : q.2 ≤ |q.1| ^ (1 / p : ℝ) :=
    (hq.2.2.1.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hh := pow_le_pow_left₀ hv hvpow p
  have hid : (|q.1| ^ (1 / p : ℝ)) ^ p = |q.1| := by
    calc
      _ = (|q.1| ^ (1 / p : ℝ)) ^ (p : ℝ) := by rw [Real.rpow_natCast]
      _ = |q.1| ^ ((1 / p : ℝ) * p) := (Real.rpow_mul (abs_nonneg _) _ _).symm
      _ = _ := by rw [div_mul_cancel₀ _ hpR.ne', Real.rpow_one]
  rwa [hid] at hh

/-- BP-PERT-a#absorption and BP-PERT-b#terms,:
squaring the exact P_lambda weight yields the source P2 energy inequality. -/
theorem perturbationRegion_P2 {p : ℕ} (hp : 2 ≤ p)
    {u0 lam epsPrime v0Prime : ℝ} {b gamma s : ℝ → ℝ} {q : ℝ × ℝ}
    (hq : q ∈ perturbationRegion p u0 lam epsPrime v0Prime b gamma s)
    (hg : 0 ≤ gamma q.1) :
    lam ^ 2 * q.2 ^ (2 * p + 1 / 2 : ℝ) ≤
      Real.exp (-2 * b q.1) * |q.1| ^ (1 + 1 / (5 * p) : ℝ) * gamma q.1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hv := hq.2.1
  have hh := pow_le_pow_left₀ (show 0 ≤ |lam| * q.2 ^ (p + 1 / 4 : ℝ) by positivity) hq.2.2.2.1 2
  have hV : (q.2 ^ (p + 1 / 4 : ℝ)) ^ 2 = q.2 ^ (2 * p + 1 / 2 : ℝ) := by
    calc
      _ = (q.2 ^ (p + 1 / 4 : ℝ)) ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = q.2 ^ ((p + 1 / 4 : ℝ) * 2) := (Real.rpow_mul hv _ _).symm
      _ = _ := by congr 1; ring
  have hU : (|q.1| ^ (1 / 2 + 1 / (10 * p) : ℝ)) ^ 2 =
      |q.1| ^ (1 + 1 / (5 * p) : ℝ) := by
    calc
      _ = (|q.1| ^ (1 / 2 + 1 / (10 * p) : ℝ)) ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = |q.1| ^ ((1 / 2 + 1 / (10 * p) : ℝ) * 2) := (Real.rpow_mul (abs_nonneg _) _ _).symm
      _ = _ := by congr 1; field_simp; ring
  have he : Real.exp (-b q.1) ^ 2 = Real.exp (-2 * b q.1) := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  simpa only [mul_pow, sq_abs, hV, hU, he, Real.sq_sqrt hg] using hh

/-- BP-PERT#initial-data,:
P2 multiplied by sqrt(v) bounds the exact polynomial cone energy. -/
theorem perturbationRegion_P2_energy {p : ℕ} (hp : 2 ≤ p)
    {u0 lam epsPrime v0Prime : ℝ} {b gamma s : ℝ → ℝ} {q : ℝ × ℝ}
    (hq : q ∈ perturbationRegion p u0 lam epsPrime v0Prime b gamma s)
    (hg : 0 ≤ gamma q.1) :
    lam ^ 2 * q.2 ^ (2 * p + 1) ≤
      Real.exp (-2 * b q.1) * |q.1| ^ (1 + 1 / (5 * p) : ℝ) * gamma q.1 * q.2 ^ (1 / 2 : ℝ) := by
  have hh := mul_le_mul_of_nonneg_right (perturbationRegion_P2 hp hq hg)
    (Real.rpow_nonneg hq.2.1 (1 / 2))
  have hv : q.2 ^ (2 * p + 1 / 2 : ℝ) * q.2 ^ (1 / 2 : ℝ) = q.2 ^ (2 * p + 1) := by
    rw [← Real.rpow_add' hq.2.1 (by positivity : (2 * p + 1 / 2 : ℝ) + 1 / 2 ≠ 0)]
    rw [show (2 * p + 1 / 2 : ℝ) + 1 / 2 = (2 * p + 1 : ℕ) by push_cast; ring, Real.rpow_natCast]
  simpa only [mul_assoc, hv] using hh

/-- BP-PERT-a#absorption and BP-PERT-b#terms,:
the actual P3 constraint gives v*s<=epsilon' v^(19/20). -/
theorem perturbationRegion_P3 {p : ℕ} (hp : 2 ≤ p)
    {u0 lam epsPrime v0Prime : ℝ} {b gamma s : ℝ → ℝ} {q : ℝ × ℝ}
    (hq : q ∈ perturbationRegion p u0 lam epsPrime v0Prime b gamma s)
    (hv1 : q.2 ≤ 1) (heps : 0 ≤ epsPrime) :
    q.2 * s q.1 ≤ epsPrime * q.2 ^ (19 / 20 : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : (0 : ℝ) < 10 * p := by positivity
  have ha : (1 / (10 * p) : ℝ) ≤ 1 / 20 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have hpow : q.2 ^ (1 - 1 / (10 * p) : ℝ) ≤ q.2 ^ (19 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' hq.2.1 hv1 (by norm_num) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hq.2.2.2.2
    (Real.rpow_nonneg hq.2.1 (1 - 1 / (10 * p)))
  have hid : q.2 ^ (1 - 1 / (10 * p) : ℝ) * q.2 ^ (1 / (10 * p) : ℝ) = q.2 := by
    rw [← Real.rpow_add' hq.2.1 (by norm_num : (1 - 1 / (10 * p) : ℝ) + 1 / (10 * p) ≠ 0)]
    simp only [sub_add_cancel,Real.rpow_one]
  calc
    _ = q.2 ^ (1 - 1 / (10 * p) : ℝ) * (q.2 ^ (1 / (10 * p) : ℝ) * s q.1) := by rw [← mul_assoc,hid]
    _ ≤ _ := hmul
    _ ≤ _ := by simpa only [mul_comm epsPrime] using mul_le_mul_of_nonneg_right hpow heps

end CriticalCollapse.BpChainB
