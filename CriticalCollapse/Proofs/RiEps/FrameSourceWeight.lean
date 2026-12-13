module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RiEps

/-- Graph node RIE-BCU ( §4): every normalized
source weight of total order at most three fits the common frame
majorant. The relation X=U/V is retained explicitly. -/
theorem bondiFrame_normalized_source_weight
    {U V X s : ℝ} (hU : 0 < U) (hU1 : U ≤ 1) (hV : 0 < V)
    (hX : 1 ≤ X) (hXV : X = U/V) (a j : ℕ) (haj : a+j ≤ 3) :
    U^(-(j:ℝ))*X^(s+(j:ℝ))/V^a ≤ U^(-3:ℝ)*X^(s+3) := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hVX : V = U/X := by rw [hXV]; field_simp
  have hVp : V^(-(a:ℝ)) = U^(-(a:ℝ))*X^(a:ℝ) := by
    rw [hVX,Real.div_rpow hU.le hX0.le,Real.rpow_neg hX0.le,div_inv_eq_mul]
  have heq : U^(-(j:ℝ))*X^(s+(j:ℝ))/V^a =
      U^(-((a+j:ℕ):ℝ))*X^(s+((a+j:ℕ):ℝ)) := by
    rw [div_eq_mul_inv,← Real.rpow_natCast V a,← Real.rpow_neg hV.le,hVp]
    calc
      _ = (U^(-(j:ℝ))*U^(-(a:ℝ)))*(X^(s+(j:ℝ))*X^(a:ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hU,← Real.rpow_add hX0]
        congr 2 <;> push_cast <;> ring
  have hkr : ((a+j:ℕ):ℝ) ≤ 3 := by exact_mod_cast haj
  rw [heq]
  apply mul_le_mul
  · exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [hkr])
  · exact Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hkr])
  · positivity
  · positivity

end CriticalCollapse.RiEps
