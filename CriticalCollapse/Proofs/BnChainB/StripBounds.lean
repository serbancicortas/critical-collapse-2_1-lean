module

public import CriticalCollapse.Proofs.BnChainB.Weights

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph node BNCD-H5, last paper weight (LAST6-CLOSE §3.2 step 5).
The exponent on w is positive, including at n=4, so w=0 causes no
negative-power singularity. -/
theorem bncdH5_weight_exponent {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : 0 < a) :
    1 < (n : ℝ)-1-(n : ℝ)/(a+2) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiv : (n : ℝ)/(a+2) < (n : ℝ)/2 :=
    div_lt_div_of_pos_left (by linarith) (by norm_num) (by linarith)
  linarith

/-- Graph node BNCD-H5, weighted derivative rows (LAST6-CLOSE §3.2
steps 3-5). The displayed sufficient D is obtained before the pointwise
variables, and contains the compact-parameter inverse square-root factor. -/
theorem bncdH5_weighted_derivatives {n : ℕ} (hn : 4 ≤ n)
    {a A B t₀ U w R P L : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hB : 1 ≤ B) (ht₀ : 0 < t₀)
    (hU : U ∈ Icc t₀ 1) (hw : |w| ≤ B)
    (hR : |R| ≤ A*(U^(a+2)+|w|^((2*n : ℕ)-1)))
    (hP : |P| ≤ A*(U^(a+1)+|w|^((n : ℕ)-1)*U^(-(1/2 : ℝ))))
    (hL : |L| ≤ A*(U^(a+1)+|w|^((n : ℝ)-1-(n : ℝ)/(a+2)))) :
    |R|+|P|+|L| ≤ A*((1+B^((2*n : ℕ)-1))+
      (1+B^((n : ℕ)-1)*t₀^(-(1/2 : ℝ)))+
      (1+B^((n : ℝ)-1-(n : ℝ)/(a+2)))) := by
  have hU0 : 0 < U := ht₀.trans_le hU.1
  have hUa1 : U^(a+1) ≤ 1 := by
    simpa using Real.rpow_le_rpow hU0.le hU.2 (by linarith : 0 ≤ a+1)
  have hUa2 : U^(a+2) ≤ 1 := by
    simpa using Real.rpow_le_rpow hU0.le hU.2 (by linarith : 0 ≤ a+2)
  have hUn : U^(-(1/2 : ℝ)) ≤ t₀^(-(1/2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ht₀ hU.1 (by norm_num)
  have hwR : |w|^((2*n : ℕ)-1) ≤ B^((2*n : ℕ)-1) := by
    gcongr
  have hwP : |w|^((n : ℕ)-1) ≤ B^((n : ℕ)-1) := by gcongr
  have hwL : |w|^((n : ℝ)-1-(n : ℝ)/(a+2)) ≤ B^((n : ℝ)-1-(n : ℝ)/(a+2)) :=
    Real.rpow_le_rpow (abs_nonneg _) hw (by linarith [bncdH5_weight_exponent hn ha])
  have hR' : |R| ≤ A*(1+B^((2*n : ℕ)-1)) := hR.trans
    (mul_le_mul_of_nonneg_left (add_le_add hUa2 hwR) hA)
  have hP' : |P| ≤ A*(1+B^((n : ℕ)-1)*t₀^(-(1/2 : ℝ))) := hP.trans
    (mul_le_mul_of_nonneg_left (add_le_add hUa1
      (mul_le_mul hwP hUn (Real.rpow_nonneg hU0.le _) (by positivity))) hA)
  have hL' : |L| ≤ A*(1+B^((n : ℝ)-1-(n : ℝ)/(a+2))) := hL.trans
    (mul_le_mul_of_nonneg_left (add_le_add hUa1 hwL) hA)
  linarith

end CriticalCollapse.BnChainB
