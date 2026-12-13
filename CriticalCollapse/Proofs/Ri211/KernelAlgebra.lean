module

public import CriticalCollapse.Proofs.Ri211.TriangleTools

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory CentreExt LocRi191

/-- Graph node RIA-ES: the three source Schwarz
kernels in separated power form, with no loss in their numerical constants. -/
theorem riaEs_kernel_algebra {U V d : ℝ} (hU : 0 < U) (hV : 0 < V) :
    (U/V)^d*(U*V)^(-(1:ℝ)/2) = U^(d-1/2)*V^(-d-1/2) ∧
    (U/V)^d/U = U^(d-1)*V^(-d) ∧
    U*(U*V)^(-(1:ℝ)/2) = Real.sqrt (U/V) := by
  have hdiv : (U/V)^d = U^d*V^(-d) := by
    rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv (U^d) (V^d),Real.rpow_neg hV.le]
  have hprod : (U*V)^(-(1:ℝ)/2) = U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2) :=
    Real.mul_rpow hU.le hV.le
  refine ⟨?_,?_,?_⟩
  · calc
      _ = (U^d*U^(-(1:ℝ)/2))*(V^(-d)*V^(-(1:ℝ)/2)) := by rw [hdiv,hprod]; ring
      _ = _ := by rw [← Real.rpow_add hU,← Real.rpow_add hV]; congr 1 <;> ring
  · calc
      _ = (U^d*U^(-1:ℝ))*V^(-d) := by rw [hdiv,Real.rpow_neg_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]; congr 1
  · rw [hprod,Real.sqrt_eq_rpow,Real.div_rpow hU.le hV.le,
      div_eq_mul_inv (U^((1:ℝ)/2)) (V^((1:ℝ)/2)),← Real.rpow_neg hV.le]
    have he : U*U^(-(1:ℝ)/2) = U^((1:ℝ)/2) := by
      calc
        _ = U^(1:ℝ)*U^(-(1:ℝ)/2) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hU]; norm_num
    calc
      U*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) = (U*U^(-(1:ℝ)/2))*V^(-(1:ℝ)/2) := by ring
      _ = U^((1:ℝ)/2)*V^(-(1:ℝ)/2) := by rw [he]
      _ = U^((1:ℝ)/2)*V^(-((1:ℝ)/2)) := by ring

/-- Graph node RIA-ES: additivity for the continuous
closed-triangle source integrands. -/
theorem riaEs_triangle_add {u v : ℝ} (huv : u ≤ v) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (centreTriangle u v)) (hg : ContinuousOn g (centreTriangle u v)) :
    (∫ s in u..v, ∫ t in s..v, (f (s,t)+g (s,t))) =
      (∫ s in u..v, ∫ t in s..v, f (s,t))+(∫ s in u..v, ∫ t in s..v, g (s,t)) := by
  simpa only [Pi.neg_apply,sub_neg_eq_add,intervalIntegral.integral_neg] using
    (riaIe_triangle_integral_sub huv hf hg.neg)

end CriticalCollapse.Ri211
