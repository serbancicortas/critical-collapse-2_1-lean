module

public import CriticalCollapse.Proofs.RrChainB.CurveData

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- Graph node RR-64-A (C4), RR-64A-CLOSE §2.3. The transformed scalar
remainder at each curve jet has the exact alternative weight and fits
the source's error at order three, with its extra half-power gain. -/
theorem rr64A_curveRemainderWeight {x m U V K A E : ℝ} {j : ℕ}
    (hx0 : 3/4 ≤ x) (hx1 : x ≤ 1) (hU : 0 < U) (hU1 : U ≤ 1)
    (hV : 0 < V) (hK : 0 < K) (hA : 0 ≤ A)
    (hcurve : V^(2*m) = K*U^(x+2))
    (hE : |E| ≤ A*V^(m-j)*U^(5/2-x/2-x^2)) :
    |E| ≤ (A*K^(-(1/2:ℝ)))*V^(2*m-j)*U^(-1:ℝ)*U^(5/2-x-x^2) ∧
    |E| ≤ (A*K^(-(1/2:ℝ)))*V^(2*m-j)*U^(-1:ℝ)*U^(1/2:ℝ) := by
  have hinv : V^(-m) = K^(-(1/2:ℝ))*U^(-1-x/2) := by
    calc
      _ = (V^(2*m))^(-(1/2:ℝ)) := by
        rw [← Real.rpow_mul hV.le]; congr 1; ring
      _ = _ := by
        rw [hcurve,Real.mul_rpow hK.le (Real.rpow_nonneg hU.le _),← Real.rpow_mul hU.le]
        congr 2
        ring
  have hsplit : V^(m-j) = V^(2*m-j)*V^(-m) := by
    rw [← Real.rpow_add hV]; congr 1; ring
  have hUeq : U^(-1-x/2)*U^(5/2-x/2-x^2) = U^(-1:ℝ)*U^(5/2-x-x^2) := by
    rw [← Real.rpow_add hU,← Real.rpow_add hU]
    congr 1
    ring
  have hExact : A*V^(m-j)*U^(5/2-x/2-x^2) =
      (A*K^(-(1/2:ℝ)))*V^(2*m-j)*U^(-1:ℝ)*U^(5/2-x-x^2) := by
    rw [hsplit,hinv]
    calc
      _ = (A*K^(-(1/2:ℝ)))*V^(2*m-j)*(U^(-1-x/2)*U^(5/2-x/2-x^2)) := by ring
      _ = _ := by rw [hUeq]; ring
  refine ⟨hE.trans_eq hExact,(hE.trans_eq hExact).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hU hU1 (rr64A_curveMargins hx0 hx1).2.2.2) (by positivity)

end CriticalCollapse.RrChainB
