module

public import CriticalCollapse.Proofs.BdFam.Powers
public import Mathlib.Tactic

@[expose] public section

namespace CriticalCollapse.BdFam

open Real

/-- Graph node BD-B, triangle step (P65-BONDI-DIFFS L.148–154): the
source multipliers have modulus at most one. -/
theorem difference_le_sizes {fe f lambda : ℝ} (hl : |lambda| ≤ 1) :
    |fe - lambda * f| ≤ |fe| + |f| := by
  calc
    _ ≤ |fe| + |lambda * f| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul]; gcongr; exact mul_le_of_le_one_left (abs_nonneg f) hl

/-- Graph node BD-B (P65-BONDI-DIFFS L.154): the endpoint size bound
alone proves the difference bound in the small-U range. No difference
data occur among the hypotheses. -/
theorem bdB_scalar {U C8 eps eta k fe f lambda : ℝ}
    (hU : 0 < U) (hC8 : 0 < C8) (hl : |lambda| ≤ 1)
    (hBDAt0 : |fe| + |f| ≤ C8 * U ^ (-k))
    (hsmall : U ^ eta ≤ eps / C8) :
    |fe - lambda * f| ≤ eps * U ^ (-k - eta) := by
  have hm : C8 * U ^ eta ≤ eps := by
    simpa only [mul_comm] using (le_div_iff₀ hC8).mp hsmall
  calc
    _ ≤ C8 * U ^ (-k) := (difference_le_sizes hl).trans hBDAt0
    _ = (C8 * U ^ eta) * U ^ (-k - eta) := by
      rw [mul_assoc, ← Real.rpow_add hU]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hU.le _)

/-- Graph node BD-K, Case B exponent calculation (P65-BONDI-DIFFS
L.146–150). The weaker inequality U^100 < W^(1/2) suffices, avoiding
division by the family-dependent exponent 100-k-eta. -/
theorem caseB_power {U W T KV eta n : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hT : 0 < T)
    (hKV : 1 ≤ KV) (hn : 0 < n) (heta : 0 < eta) (heta1 : eta ≤ 1)
    (hwidth : W ≤ KV * T ^ (1 / n))
    (hcase : U ^ (100 : ℝ) ≤ W ^ (1 / 2 : ℝ)) :
    U ^ eta ≤ KV * T ^ (eta / (200 * n)) := by
  have hp : 0 ≤ eta / 100 := by positivity
  have hKV0 : 0 ≤ KV := by linarith
  calc
    _ = (U ^ (100 : ℝ)) ^ (eta / 100) := by
      rw [← Real.rpow_mul hU.le]
      congr 1
      ring
    _ ≤ (W ^ (1 / 2 : ℝ)) ^ (eta / 100) := Real.rpow_le_rpow
      (Real.rpow_nonneg hU.le _) hcase hp
    _ = W ^ (eta / 200) := by rw [← Real.rpow_mul hW]; congr 1; ring
    _ ≤ (KV * T ^ (1 / n)) ^ (eta / 200) :=
      Real.rpow_le_rpow hW hwidth (by positivity)
    _ = KV ^ (eta / 200) * T ^ (eta / (200 * n)) := by
      rw [Real.mul_rpow hKV0 (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le]
      congr 2
      ring
    _ ≤ KV * T ^ (eta / (200 * n)) := by
      gcongr
      calc
        KV ^ (eta / 200) ≤ KV ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hKV (by linarith)
        _ = KV := Real.rpow_one _

/-- Graph node BD-K, width smallness (P65-BONDI-DIFFS L.141–142):
the exact landed BD-SMALL supremum cutoff gives the RR-F3 square-root
remainder, uniformly in the initial cone. -/
theorem width_sqrt_small {n : ℝ} (hn : 0 < n) {KV eps W : ℝ}
    (hKV : 1 ≤ KV) (heps : 0 < eps) (hW : 0 ≤ W)
    (hwidth : W ≤ KV * |Elem.uEps eps| ^ (1 / n))
    (hcut : eps ≤ BdSmall2.epsBarSup (1 / (2 * n)) (KV ^ (1 / 2 : ℝ))) :
    W ^ (1 / 2 : ℝ) ≤ eps ∧ W ≤ eps * W ^ (1 / 2 : ℝ) := by
  have hKV0 : 0 ≤ KV := by linarith
  have hM : 1 ≤ KV ^ (1 / 2 : ℝ) := Real.one_le_rpow hKV (by norm_num)
  have hs := (BdSmall2.bdSmall_supremum (by positivity : 0 < 1 / (2 * n)) hM).2.2
    eps heps hcut
  have hT := (cutoff_bounds heps).1
  have hw : W ^ (1 / 2 : ℝ) ≤ eps := by
    calc
      _ ≤ (KV * |Elem.uEps eps| ^ (1 / n)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hW hwidth (by norm_num)
      _ = KV ^ (1 / 2 : ℝ) * |Elem.uEps eps| ^ (1 / (2 * n)) := by
        rw [Real.mul_rpow hKV0 (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le]
        congr 2
        ring
      _ ≤ eps := hs
  refine ⟨hw, ?_⟩
  calc
    W = W ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add' hW (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0)]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg hW _)

/-- Graph node BD-K (P65-BONDI-DIFFS section 2.4), numerical comparison
from its decomposition/slope, size, and width inputs. This is the complete
Case A/Case B argument, with the source K=100 threshold retained. -/
theorem bdK_scalar {n : ℝ} (hn : 0 < n)
    {U W KV C4 C7 C8 eps eta k fe f lambda : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hKV : 1 ≤ KV)
    (hC4 : 0 ≤ C4) (hC7 : 0 ≤ C7) (hC8 : 1 ≤ C8)
    (heps : 0 < eps) (heta : 0 < eta) (heta1 : eta ≤ 1)
    (hk : 1 ≤ k) (hk4 : k ≤ 4) (hl : |lambda| ≤ 1)
    (hBDV : W ≤ KV * |Elem.uEps eps| ^ (1 / n))
    (hRough : |fe - lambda * f| ≤ C4 * eps * U ^ (-k - eta) + C7 * W * U ^ (-100 : ℝ))
    (hBDAt0 : |fe| + |f| ≤ C8 * U ^ (-k))
    (hcut1 : eps ≤ BdSmall2.epsBarSup (1 / (2 * n)) (KV ^ (1 / 2 : ℝ)))
    (hcut2 : eps ≤ BdSmall2.epsBarSup (eta / (200 * n)) (C8 * KV)) :
    |fe - lambda * f| ≤ (C4 + C7 + 1) * eps * U ^ (-k - eta) := by
  obtain ⟨hw, hww⟩ := width_sqrt_small hn hKV heps hW hBDV hcut1
  have hT := (cutoff_bounds heps).1
  have hC80 : 0 < C8 := by linarith
  have hM : 1 ≤ C8 * KV := one_le_mul_of_one_le_of_one_le hC8 hKV
  have hs := (BdSmall2.bdSmall_supremum (by positivity : 0 < eta / (200 * n)) hM).2.2
    eps heps hcut2
  by_cases hcase : W ^ (1 / 2 : ℝ) ≤ U ^ (100 - k - eta)
  · have hr : C7 * W * U ^ (-100 : ℝ) ≤ C7 * eps * U ^ (-k - eta) := by
      calc
        _ ≤ C7 * (eps * W ^ (1 / 2 : ℝ)) * U ^ (-100 : ℝ) := by gcongr
        _ ≤ C7 * (eps * U ^ (100 - k - eta)) * U ^ (-100 : ℝ) := by gcongr
        _ = C7 * eps * (U ^ (100 - k - eta) * U ^ (-100 : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hU]
          congr 2
          ring
    have hp : 0 ≤ eps * U ^ (-k - eta) := by positivity
    calc
      _ ≤ C4 * eps * U ^ (-k - eta) + C7 * eps * U ^ (-k - eta) :=
        hRough.trans (add_le_add le_rfl hr)
      _ ≤ _ := by nlinarith
  · have h100 : U ^ (100 : ℝ) ≤ W ^ (1 / 2 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith : 100 - k - eta ≤ 100)).trans
        (le_of_lt (lt_of_not_ge hcase))
    have hpow := caseB_power hU hU1 hW hT hKV hn heta heta1 hBDV h100
    have hsmall : U ^ eta ≤ eps / C8 := by
      apply (le_div_iff₀ hC80).2
      calc
        _ = C8 * U ^ eta := by ring
        _ ≤ C8 * (KV * |Elem.uEps eps| ^ (eta / (200 * n))) := by gcongr
        _ ≤ eps := by simpa only [mul_assoc] using hs
    have hb := bdB_scalar hU hC80 hl hBDAt0 hsmall
    apply hb.trans
    have hp : 0 ≤ eps * U ^ (-k - eta) := by positivity
    nlinarith

end CriticalCollapse.BdFam
