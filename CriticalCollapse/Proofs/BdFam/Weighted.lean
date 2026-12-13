module

public import CriticalCollapse.Proofs.BdFam.Powers
public import Mathlib.Tactic

@[expose] public section

namespace CriticalCollapse.BdFam

open Real

/-- Graph node BD-NPHI, BD-MON application (P65-BONDI-DIFFS L.188–195):
transfer a positive cutoff power from T to U before multiplying a U weight. -/
theorem transfer_power {T U p q r : ℝ} (hT : 0 < T) (hTU : T ≤ U)
    (hU1 : U ≤ 1) (hp : 0 ≤ p) (hpq : p ≤ q) :
    T ^ q * U ^ r ≤ T ^ p * U ^ (q - p + r) := by
  have h := Abel2.bdMon_powerMonotone T U p q (by simpa [abs_of_pos hT])
    (by simpa [abs_of_pos hT, abs_of_pos (hT.trans_le hTU)])
    (by simpa [abs_of_pos (hT.trans_le hTU)]) hp hpq
  simp only [abs_of_pos hT, abs_of_pos (hT.trans_le hTU)] at h
  calc
    _ ≤ (T ^ p * U ^ (q - p)) * U ^ r :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (hT.trans_le hTU).le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add (hT.trans_le hTU)]

/-- Graph node BD-GBAR (P65-BONDI-DIFFS L.162–168): the slope variation
is absorbed by the source BD-SMALL threshold, for every positive eta. -/
theorem gbar_variation_absorb {n : ℝ} (hn : 0 < n)
    {U W KV C eps eta : ℝ} (hU : 0 < U) (hU1 : U ≤ 1)
    (hTU : |Elem.uEps eps| ≤ U) (hKV : 1 ≤ KV) (hC : 1 ≤ C)
    (heps : 0 < eps) (heta : 0 ≤ eta)
    (hBDV : W ≤ KV * |Elem.uEps eps| ^ (1 / n))
    (hcut : eps ≤ BdSmall2.epsBarSup (1 / (2 * n)) (C * KV)) :
    C * W * U ^ ((1 - 1 / (2 * n)) + 1) ≤ eps * U ^ (2 - eta) := by
  have hT := (cutoff_bounds heps).1
  have hC0 : 0 ≤ C := by linarith
  have hKV0 : 0 ≤ KV := by linarith
  have hx : 0 < 1 / (2 * n) := by positivity
  have hs := (BdSmall2.bdSmall_supremum hx
    (one_le_mul_of_one_le_of_one_le hC hKV)).2.2 eps heps hcut
  have ht := transfer_power hT hTU hU1 hx.le
    (by have : 0 < 1 / n := by positivity
        have he : 1 / (2 * n) = (1 / n) / 2 := by ring
        rw [he]
        linarith : 1 / (2 * n) ≤ 1 / n)
    (r := (1 - 1 / (2 * n)) + 1)
  have he : 1 / n - 1 / (2 * n) + ((1 - 1 / (2 * n)) + 1) = 2 := by ring
  rw [he] at ht
  calc
    _ ≤ C * (KV * |Elem.uEps eps| ^ (1 / n)) * U ^ ((1 - 1 / (2 * n)) + 1) := by
      gcongr
    _ = (C * KV) * (|Elem.uEps eps| ^ (1 / n) * U ^ ((1 - 1 / (2 * n)) + 1)) := by ring
    _ ≤ (C * KV) * (|Elem.uEps eps| ^ (1 / (2 * n)) * U ^ (2 : ℝ)) := by gcongr
    _ = (C * KV * |Elem.uEps eps| ^ (1 / (2 * n))) * U ^ (2 : ℝ) := by ring
    _ ≤ eps * U ^ (2 : ℝ) := by gcongr
    _ ≤ eps * U ^ (2 - eta) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) heps.le

/-- Graph node BD-NPHI (P65-BONDI-DIFFS L.186–197): exact exponent
arithmetic for n>=4. In particular p_*=1/n is positive and is no larger
than either of the two transferred powers. -/
theorem nphi_exponents {n : ℝ} (hn : 4 ≤ n) :
    let x := 1 / (2 * n)
    let a := 1 - x
    let alpha := a * (a + 1)
    0 < 1 / n ∧ a ≥ 1 - alpha ∧
      1 / n ≤ (a + 2) / 2 ∧ 1 / n ≤ a + 2 ∧
      1 - alpha ≤ (a + 2) / 2 - 1 / n - 3 / 2 ∧
      1 - alpha ≤ a + 2 - 1 / n - 2 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hx : 0 < 1 / (2 * n) := by positivity
  have hx1 : 1 / (2 * n) ≤ (1 / 8 : ℝ) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * n) (by norm_num : (0 : ℝ) < 8)).2
    linarith
  have he : 1 / n = 2 * (1 / (2 * n)) := by ring
  rw [he]
  constructor
  · positivity
  constructor
  · nlinarith [sq_nonneg (1 / (2 * n))]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith [sq_nonneg (1 / (2 * n))]

/-- Graph node BD-NPHI, weighted variation (P65-BONDI-DIFFS L.184–197):
the V1–V3 bounds retain the n-th and 2n-th powers of the strip width.
No unweighted U^(-3/2) remainder is substituted. -/
theorem nphi_variation_absorb {n : ℕ} (hn : 4 ≤ n)
    {U W KV C eps eta : ℝ} (hU : 0 < U) (hU1 : U ≤ 1)
    (hTU : |Elem.uEps eps| ≤ U) (hKV : 1 ≤ KV) (hC : 1 ≤ C)
    (heps : 0 < eps) (heta : 0 ≤ eta)
    (hBDV1 : W ≤ KV * |Elem.uEps eps| ^ (1 / (n : ℝ)))
    (hBDV2 : W ^ n ≤ 2 * KV ^ n * |Elem.uEps eps| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2))
    (hBDV3 : W ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |Elem.uEps eps| ^ ((1 - 1 / (2 * (n : ℝ))) + 2))
    (hcut : eps ≤ BdSmall2.epsBarSup (1 / (n : ℝ))
      (C * (KV + 2 * KV ^ n + 4 * KV ^ (2 * n)))) :
    let a := 1 - 1 / (2 * (n : ℝ))
    let alpha := a * (a + 1)
    C * (W * U ^ a + W ^ n * U ^ (-3 / 2 : ℝ) + W ^ (2 * n) * U ^ (-2 : ℝ)) ≤
      eps * U ^ (1 - alpha - eta) := by
  dsimp
  let a : ℝ := 1 - 1 / (2 * (n : ℝ))
  let alpha : ℝ := a * (a + 1)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hp, ha, hpb, hpc, hb, hc⟩ := nphi_exponents hnR
  change a ≥ 1 - alpha at ha
  change 1 / (n : ℝ) ≤ (a + 2) / 2 at hpb
  change 1 / (n : ℝ) ≤ a + 2 at hpc
  change 1 - alpha ≤ (a + 2) / 2 - 1 / (n : ℝ) - 3 / 2 at hb
  change 1 - alpha ≤ a + 2 - 1 / (n : ℝ) - 2 at hc
  have hT := (cutoff_bounds heps).1
  have hKV0 : 0 ≤ KV := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hsum : 1 ≤ KV + 2 * KV ^ n + 4 * KV ^ (2 * n) := by
    nlinarith [pow_nonneg hKV0 n, pow_nonneg hKV0 (2 * n)]
  have hs := (BdSmall2.bdSmall_supremum hp
    (one_le_mul_of_one_le_of_one_le hC hsum)).2.2 eps heps hcut
  have hA : W * U ^ a ≤ KV * |Elem.uEps eps| ^ (1 / (n : ℝ)) * U ^ (1 - alpha - eta) := by
    calc
      _ ≤ (KV * |Elem.uEps eps| ^ (1 / (n : ℝ))) * U ^ a := by gcongr
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) (by positivity)
  have hB : W ^ n * U ^ (-3 / 2 : ℝ) ≤
      2 * KV ^ n * |Elem.uEps eps| ^ (1 / (n : ℝ)) * U ^ (1 - alpha - eta) := by
    have ht := transfer_power hT hTU hU1 hp.le hpb (r := (-3 / 2 : ℝ))
    calc
      _ ≤ (2 * KV ^ n * |Elem.uEps eps| ^ ((a + 2) / 2)) * U ^ (-3 / 2 : ℝ) := by gcongr
      _ = (2 * KV ^ n) * (|Elem.uEps eps| ^ ((a + 2) / 2) * U ^ (-3 / 2 : ℝ)) := by ring
      _ ≤ (2 * KV ^ n) * (|Elem.uEps eps| ^ (1 / (n : ℝ)) *
          U ^ ((a + 2) / 2 - 1 / (n : ℝ) + (-3 / 2))) := by gcongr
      _ = (2 * KV ^ n * |Elem.uEps eps| ^ (1 / (n : ℝ))) *
          U ^ ((a + 2) / 2 - 1 / (n : ℝ) + (-3 / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) (by positivity)
  have hCc : W ^ (2 * n) * U ^ (-2 : ℝ) ≤
      4 * KV ^ (2 * n) * |Elem.uEps eps| ^ (1 / (n : ℝ)) * U ^ (1 - alpha - eta) := by
    have ht := transfer_power hT hTU hU1 hp.le hpc (r := (-2 : ℝ))
    calc
      _ ≤ (4 * KV ^ (2 * n) * |Elem.uEps eps| ^ (a + 2)) * U ^ (-2 : ℝ) := by gcongr
      _ = (4 * KV ^ (2 * n)) * (|Elem.uEps eps| ^ (a + 2) * U ^ (-2 : ℝ)) := by ring
      _ ≤ (4 * KV ^ (2 * n)) * (|Elem.uEps eps| ^ (1 / (n : ℝ)) *
          U ^ (a + 2 - 1 / (n : ℝ) + (-2))) := by gcongr
      _ = (4 * KV ^ (2 * n) * |Elem.uEps eps| ^ (1 / (n : ℝ))) *
          U ^ (a + 2 - 1 / (n : ℝ) + (-2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) (by positivity)
  change C * (W * U ^ a + W ^ n * U ^ (-3 / 2 : ℝ) + W ^ (2 * n) * U ^ (-2 : ℝ)) ≤
    eps * U ^ (1 - alpha - eta)
  calc
    _ ≤ C * ((KV * |Elem.uEps eps| ^ (1 / (n : ℝ)) * U ^ (1 - alpha - eta)) +
      (2 * KV ^ n * |Elem.uEps eps| ^ (1 / (n : ℝ)) * U ^ (1 - alpha - eta)) +
      (4 * KV ^ (2 * n) * |Elem.uEps eps| ^ (1 / (n : ℝ)) * U ^ (1 - alpha - eta))) := by gcongr
    _ = (C * (KV + 2 * KV ^ n + 4 * KV ^ (2 * n)) *
      |Elem.uEps eps| ^ (1 / (n : ℝ))) * U ^ (1 - alpha - eta) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hU.le _)

end CriticalCollapse.BdFam
