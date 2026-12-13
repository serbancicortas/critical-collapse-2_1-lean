module

public import CriticalCollapse.Proofs.Ria279.C2CrudeScalar

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node C2PHI-MAIN, E5 background conversions
(C2PHI-I L316–331): the exact mixed background weight G and its
first outgoing/incoming derivatives, with uniform comparisons. -/
theorem c2phiMain_backgroundWeights {U V d : ℝ}
    (hV : 0 < V) (hVU : V ≤ U) (hd : 1/2 ≤ d) :
    let G := (U*V)^(-(1:ℝ)/2)
    G ≤ 1/V ∧ U*G ≤ (U/V)^d ∧
      U^(-(3:ℝ)/2)*V^(-(1:ℝ)/2) = G/U ∧
      U^(-(1:ℝ)/2)*V^(-(3:ℝ)/2) = G/V := by
  intro G
  have hU : 0 < U := hV.trans_le hVU
  have hG : G = U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2) := Real.mul_rpow hU.le hV.le
  have h1 : G ≤ 1/V := by
    have hbase : V^2 ≤ U*V := by nlinarith only [mul_le_mul_of_nonneg_right hVU hV.le]
    have hm := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hV) hbase (by norm_num : -(1:ℝ)/2 ≤ 0)
    have he : (V^2)^(-(1:ℝ)/2) = 1/V := by
      rw [← Real.rpow_two,← Real.rpow_mul hV.le]
      norm_num [Real.rpow_neg_one]
    exact hm.trans_eq he
  have h2 : U*G ≤ (U/V)^d := by
    have he : U*G = (U/V)^((1:ℝ)/2) := by
      rw [hG,← mul_assoc]
      have hu : U*U^(-(1:ℝ)/2) = U^((1:ℝ)/2) := by
        calc
          _ = U^(1:ℝ)*U^(-(1:ℝ)/2) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hU]; norm_num
      rw [hu,Real.div_rpow hU.le hV.le,div_eq_mul_inv (U^((1:ℝ)/2)) (V^((1:ℝ)/2)),← Real.rpow_neg hV.le]
      norm_num
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hV).2 hVU) hd
  refine ⟨h1,h2,?_,?_⟩
  · rw [hG,div_eq_mul_inv (U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) U,← Real.rpow_neg_one U]
    calc
      _ = (U^(-(1:ℝ)/2)*U^(-1:ℝ))*V^(-(1:ℝ)/2) := by
        rw [← Real.rpow_add hU]
        norm_num
      _ = _ := by ring
  · rw [hG,div_eq_mul_inv (U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) V,← Real.rpow_neg_one V,mul_assoc,← Real.rpow_add hV]
    norm_num

end CriticalCollapse.Ria279
