module

public import CriticalCollapse.Proofs.Bnc04d.Radius
public import CriticalCollapse.Proofs.Bnc04b.KernelComparison

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Bnc04b

/-- The exact geometric scale c_theta of. -/
noncomputable def cornerScale (theta : ℝ) : ℝ := ((1+theta)/(1-theta))^2

/-- Graph node BNC09-04, : the common
slope ratio is at most c_theta throughout the permitted theta interval. -/
theorem bnc0904_source_scale {theta theta0 : ℝ}
    (h0 : 0 ≤ theta) (hθ : theta ≤ theta0) (hθ0 : theta0 < 1/2) :
    0 < (1-theta)/2 ∧
    1 ≤ (1+theta)/(1-theta) ∧
    ((1+theta)/2)/((1-theta)/2) ≤ cornerScale theta := by
  have hd : 0 < 1-theta := by linarith
  have hr : 1 ≤ (1+theta)/(1-theta) := by
    rw [le_div_iff₀ hd]
    linarith
  refine ⟨by linarith,hr,?_⟩
  have he : ((1+theta)/2)/((1-theta)/2) = (1+theta)/(1-theta) := by field_simp
  rw [he,cornerScale]
  nlinarith

/-- Graph node BNC09-04, : the two-step
smallness bound holds for EVERY allowed threshold theta0, not only 0.027. -/
theorem bnc0904_source_threshold {theta theta0 : ℝ}
    (h0 : 0 ≤ theta) (hθ : theta ≤ theta0) (hθ0 : theta0 < 1/2)
    (hsmall : (0.40:ℝ)*((1+theta0)/(1-theta0))^4 ≤ 1/2) :
    max (0.367:ℝ) 0.396*(cornerScale theta)^2 ≤ 1/2 := by
  have hd0 : 0 < 1-theta0 := by linarith
  have hd : 0 < 1-theta := by linarith
  have hratio : (1+theta)/(1-theta) ≤ (1+theta0)/(1-theta0) :=
    div_le_div₀ (by linarith) (by linarith) hd0 (by linarith)
  have hnonneg : 0 ≤ (1+theta)/(1-theta) := by positivity
  have hp := pow_le_pow_left₀ hnonneg hratio 4
  have he : (cornerScale theta)^2 = ((1+theta)/(1-theta))^4 := by
    unfold cornerScale
    ring
  rw [he,show max (0.367:ℝ) 0.396=0.396 by norm_num]
  nlinarith [pow_nonneg hnonneg 4]

/-- Graph node BNC09-04, : the explicit
threshold 0.027 obeys the amended source's sign and numerical conditions. -/
theorem bnc0904_permitted_threshold :
    (0:ℝ)<0.027 ∧ (0.027:ℝ)<1/2 ∧
    (0.40:ℝ)*((1+0.027)/(1-0.027))^4 ≤ 1/2 := by norm_num

end CriticalCollapse.Bnc04d
