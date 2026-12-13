module

public import CriticalCollapse.Proofs.RrChainB.CurveData

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- RR-64-A (L), first derivative. At the matching curve the signed
crude lapse bound also implies the radius-weighted and monomial rows.
This comparison uses the actual positive curve coefficient and radius. -/
theorem rr64A_curveFirstLapseWeight {U Y K x r B A E : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hK : 0 < K) (hx : 0 ≤ x)
    (hB : 0 < B) (hA : 0 ≤ A) (hr : U/B ≤ r)
    (hY : Y = K*U^(x+2))
    (hE : |E| ≤ A*U^((1-x)*(3+2*x)/2)*Real.sqrt (U/Y)) :
    let α := x*(x+1)
    let μ := 5/2-x/2-x^2
    let C := A*(1+B*K^x)
    |E| ≤ C*min (r*U^(x+1/2)*Y^(-x-1/2)) (U^(3/2+(x+1)/2-α)*Y^(-1/2:ℝ)) ∧
    |E| ≤ (C*K^(1/2:ℝ))*Y^(-1:ℝ)*U^μ := by
  intro α μ C
  have hYp : 0 < Y := by rw [hY]; positivity
  have hr0 : 0 < r := (div_pos hU hB).trans_le hr
  have hM : 0 ≤ B*K^x := by positivity
  have hAC : A ≤ C := by
    dsimp only [C]
    exact le_mul_of_one_le_right hA (by linarith only [hM])
  have hC : 0 ≤ C := hA.trans hAC
  have hExp : (1-x)*(3+2*x)/2+1/2 = 3/2+(x+1)/2-α := by dsimp only [α]; ring
  have hCrude : |E| ≤ A*(U^(3/2+(x+1)/2-α)*Y^(-1/2:ℝ)) := by
    refine hE.trans_eq ?_
    rw [Real.sqrt_eq_rpow,Real.div_rpow hU.le hYp.le,
      div_eq_mul_inv (U^(1/2:ℝ)) (Y^(1/2:ℝ)), ← Real.rpow_neg hYp.le,
      mul_assoc A,← mul_assoc (U^((1-x)*(3+2*x)/2)),← Real.rpow_add hU,hExp,neg_div]
  have hFactor : U^(3/2+(x+1)/2-α)*Y^(-1/2:ℝ) =
      K^x*U^((x+1)/2)*(U*U^(x+1/2)*Y^(-x-1/2)) := by
    have HY : Y^x = K^x*U^((x+2)*x) := by
      rw [hY,Real.mul_rpow hK.le (by positivity : 0 ≤ U^(x+2)),← Real.rpow_mul hU.le]
    calc
      _ = (U^(3/2+(x+1)/2-α)*Y^x)*Y^(-x-1/2) := by
        rw [mul_assoc,← Real.rpow_add hYp,show x+(-x-1/2) = (-1/2:ℝ) by ring]
      _ = _ := by
        rw [HY]
        have hPow : U*U^(x+1/2) = U^(3/2+x) := by
          nth_rw 1 [← Real.rpow_one U]
          rw [← Real.rpow_add hU,show (1:ℝ)+(x+1/2) = 3/2+x by ring]
        rw [hPow]
        calc
          _ = K^x*(U^(3/2+(x+1)/2-α)*U^((x+2)*x))*Y^(-x-1/2) := by ring
          _ = _ := by
            rw [← Real.rpow_add hU]
            rw [show 3/2+(x+1)/2-α+(x+2)*x = (x+1)/2+(3/2+x) by dsimp only [α]; ring,
              Real.rpow_add hU]
            ring
  have hSmall : U^((x+1)/2) ≤ 1 := Real.rpow_le_one hU.le hU1 (by positivity)
  have hUr : U ≤ B*r := by rw [mul_comm]; exact (div_le_iff₀ hB).1 hr
  have hSharp : |E| ≤ C*(r*U^(x+1/2)*Y^(-x-1/2)) := by
    rw [hFactor] at hCrude
    refine hCrude.trans ?_
    calc
      _ ≤ A*(K^x*1*((B*r)*U^(x+1/2)*Y^(-x-1/2))) := by gcongr
      _ = (A*(B*K^x))*(r*U^(x+1/2)*Y^(-x-1/2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        dsimp only [C]
        rw [mul_add,mul_one]
        linarith only [hA]) (by positivity)
  have hSimple : |E| ≤ (C*K^(1/2:ℝ))*Y^(-1:ℝ)*U^μ := by
    have hYpow : Y^(1/2:ℝ) = K^(1/2:ℝ)*U^((x+2)/2) := by
      rw [hY,Real.mul_rpow hK.le (by positivity : 0 ≤ U^(x+2)),← Real.rpow_mul hU.le]
      congr 2
      ring
    have hWeight : U^(3/2+(x+1)/2-α)*Y^(-1/2:ℝ) =
        K^(1/2:ℝ)*Y^(-1:ℝ)*(U^μ*U^((x+1)/2)) := by
      calc
        _ = U^(3/2+(x+1)/2-α)*(Y^(-1:ℝ)*Y^(1/2:ℝ)) := by
          rw [← Real.rpow_add hYp]
          norm_num
        _ = _ := by
          rw [hYpow]
          calc
            _ = K^(1/2:ℝ)*Y^(-1:ℝ)*(U^(3/2+(x+1)/2-α)*U^((x+2)/2)) := by ring
            _ = _ := by
              rw [← Real.rpow_add hU,← Real.rpow_add hU]
              congr 2
              dsimp only [α,μ]
              ring
    rw [hWeight] at hCrude
    refine hCrude.trans ?_
    calc
      _ = (A*U^((x+1)/2))*(K^(1/2:ℝ)*Y^(-1:ℝ)*U^μ) := by ring
      _ ≤ _ := by
        rw [show C*K^(1/2:ℝ)*Y^(-1:ℝ)*U^μ = C*(K^(1/2:ℝ)*Y^(-1:ℝ)*U^μ) by ring]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right hA hSmall).trans hAC) (by positivity)
  refine ⟨?_,hSimple⟩
  rw [mul_min_of_nonneg _ _ hC]
  exact le_min hSharp (hCrude.trans (mul_le_mul_of_nonneg_right hAC (by positivity)))

end CriticalCollapse.RrChainB
