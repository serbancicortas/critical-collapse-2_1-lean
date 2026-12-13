module

public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.Rrx294
open Elem NCData

/-- Graph node RR-P, item P5(iii):
the concave power of the smaller or larger summand is controlled by the cutoff factor. -/
theorem rrP_concaveSummand {a b s K : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hs : 0 < s) (hs1 : s ≤ 1) (hK : 1 ≤ K)
    (hfactor : a ^ (s - 1) ≤ K) :
    b ^ s ≤ K * (a + b) := by
  rcases le_total b a with hba | hab
  · calc
      b ^ s ≤ a ^ s := Real.rpow_le_rpow hb hba hs.le
      _ = a * a ^ (s - 1) := by
        calc
          _ = a ^ (1 + (s - 1)) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add ha, Real.rpow_one]
      _ ≤ a * K := mul_le_mul_of_nonneg_left hfactor ha.le
      _ ≤ K * (a + b) := by nlinarith
  · have hbp : 0 < b := lt_of_lt_of_le ha hab
    have hpow : b ^ (s - 1) ≤ a ^ (s - 1) :=
      Real.rpow_le_rpow_of_nonpos ha hab (by linarith)
    calc
      b ^ s = b * b ^ (s - 1) := by
        calc
          _ = b ^ (1 + (s - 1)) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hbp, Real.rpow_one]
      _ ≤ b * K := mul_le_mul_of_nonneg_left (hpow.trans hfactor) hb
      _ ≤ K * (a + b) := by nlinarith

/-- Graph nodes RR-P / P:region-ii-epsilon-part-2-proposition#parameter-comparabilities
(arXiv v1 L.2708-2710): the two literal source
weight sums are uniformly comparable, including the zero outgoing edge. -/
theorem rrP_weightSums {c eps U W : ℝ} (_hc0 : 0 ≤ c ^ 2) (hc1 : c ^ 2 ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ 1 / 16)
    (hU : |uEps eps| ≤ U) (hU1 : U ≤ 1)
    (hW : 0 ≤ W) (hW1 : W ≤ 1) {m : ℝ} (hm : 0 < m) :
    U ^ (c ^ 2 + 2) + W ^ m ≤
      U ^ ((cEps c eps) ^ 2 + 2) + W ^ (m * (1 - eps) ^ 2) ∧
    U ^ ((cEps c eps) ^ 2 + 2) + W ^ (m * (1 - eps) ^ 2) ≤
      68 * (U ^ (c ^ 2 + 2) + W ^ m) := by
  have hUp : 0 < U := lt_of_lt_of_le (abs_pos.mpr (uEps_neg heps).ne) hU
  have hs0 : 0 < (1 - eps) ^ 2 := sq_pos_of_pos (by linarith)
  have hs1 : (1 - eps) ^ 2 ≤ 1 := by nlinarith
  have hcesq : (cEps c eps) ^ 2 ≤ c ^ 2 := by
    unfold cEps
    rw [mul_pow]
    nlinarith
  have hlow : U ^ (c ^ 2 + 2) ≤ U ^ ((cEps c eps) ^ 2 + 2) :=
    Real.rpow_le_rpow_of_exponent_ge hUp hU1 (by linarith)
  have hcoeff : |-(c ^ 2 * (2 - eps))| ≤ 2 := by
    rw [abs_of_nonpos (by nlinarith : -(c ^ 2 * (2 - eps)) ≤ 0)]
    nlinarith
  have hh := (rrP_powerWidth heps hU hU1 (-(c ^ 2 * (2 - eps)))).2
  have hfour : U ^ (-(c ^ 2 * (2 - eps)) * eps) ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ |-(c ^ 2 * (2 - eps))| := hh
      _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hcoeff
      _ = 4 := by norm_num
  have heq : U ^ ((cEps c eps) ^ 2 + 2) =
      U ^ (c ^ 2 + 2) * U ^ (-(c ^ 2 * (2 - eps)) * eps) := by
    rw [← Real.rpow_add hUp]
    congr 1
    unfold cEps
    ring
  have hupper : U ^ ((cEps c eps) ^ 2 + 2) ≤ 4 * U ^ (c ^ 2 + 2) := by
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hfour (Real.rpow_nonneg hUp.le (c ^ 2 + 2))]
  have hcoeff6 : |-(c ^ 2 + 2) * (2 - eps)| ≤ 6 := by
    rw [abs_of_nonpos (by nlinarith : -(c ^ 2 + 2) * (2 - eps) ≤ 0)]
    nlinarith
  have h64 : (U ^ (c ^ 2 + 2)) ^ ((1 - eps) ^ 2 - 1) ≤ 64 := by
    rw [← Real.rpow_mul hUp.le]
    have hex : (c ^ 2 + 2) * ((1 - eps) ^ 2 - 1) =
        (-(c ^ 2 + 2) * (2 - eps)) * eps := by ring
    rw [hex]
    calc
      _ ≤ (2 : ℝ) ^ |-(c ^ 2 + 2) * (2 - eps)| :=
        (rrP_powerWidth heps hU hU1 _).2
      _ ≤ 2 ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hcoeff6
      _ = 64 := by norm_num
  have hb0 : 0 ≤ W ^ m := Real.rpow_nonneg hW _
  have hb1 : W ^ m ≤ 1 := Real.rpow_le_one hW hW1 hm.le
  have hblow : W ^ m ≤ (W ^ m) ^ ((1 - eps) ^ 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hb0 hb1 hs0.le hs1
  have hbup := rrP_concaveSummand (Real.rpow_pos_of_pos hUp (c ^ 2 + 2)) hb0
    hs0 hs1 (by norm_num : (1 : ℝ) ≤ 64) h64
  rw [← Real.rpow_mul hW] at hblow hbup
  constructor
  · linarith
  · have ha0 : 0 ≤ U ^ (c ^ 2 + 2) := Real.rpow_nonneg hUp.le _
    nlinarith

end CriticalCollapse.Rrx294
