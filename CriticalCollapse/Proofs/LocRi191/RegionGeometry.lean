module

public import Mathlib
public import CriticalCollapse.Section3.RegionI

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1123–1127):
the geometric definition of Region I supplies the small power |u|^(2-alpha).
The coefficient is fixed by c and |Lambda| before the point or radius value. -/
theorem improveA3_region_weight (c Λ : ℝ) (hc : 0 < c^2) (hΛ : Λ ≠ 0)
    {uIn u v R : ℝ} (hp : (u,v) ∈ regionI c Λ uIn)
    (hR : 0 ≤ R) (hRu : R ≤ 4*|u|) :
    R^2*(|u|/|v|)^(c^2) ≤
      (16*((4:ℝ)^zC c*|Λ|^(1/c^2))^(-(c^2)))*|u|^(2-alphaC c) := by
  let d := c^2
  let α := alphaC c
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ) _)
  have hu : u < 0 := hp.2.1
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hthreshold : v ≤ -(K*|u|^(1+α/d)) := hp.2.2.2
  have hv : v < 0 := hthreshold.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos hU _)))
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hbase : K*|u|^(1+α/d) ≤ |v| := by rw [abs_of_neg hv]; linarith
  have hpowers := Real.rpow_le_rpow (mul_nonneg hK.le (Real.rpow_nonneg hU.le _)) hbase hc.le
  have hExp : (1+α/d)*d = d+α := by field_simp [ne_of_gt (show 0 < d from hc)]
  change (K*|u|^(1+α/d))^d ≤ |v|^d at hpowers
  have hpowers' : K^d*|u|^(d+α) ≤ |v|^d := by
    simpa only [Real.mul_rpow hK.le (Real.rpow_nonneg hU.le _),
      ← Real.rpow_mul hU.le,hExp] using hpowers
  have hratio : (|u|/|v|)^d ≤ K^(-d)*|u|^(-α) := by
    rw [Real.div_rpow hU.le hV.le]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hV d)).mpr
    have hm := mul_le_mul_of_nonneg_left hpowers'
      (mul_nonneg (Real.rpow_nonneg hK.le (-d)) (Real.rpow_nonneg hU.le (-α)))
    have he : (K^(-d)*|u|^(-α))*(K^d*|u|^(d+α)) = |u|^d := by
      calc
        _ = (K^(-d)*K^d)*(|u|^(-α)*|u|^(d+α)) := by ring
        _ = _ := by rw [← Real.rpow_add hK,← Real.rpow_add hU]; ring_nf; simp
    rw [he] at hm
    exact hm
  have hR2 : R^2 ≤ 16*|u|^2 := by nlinarith
  have hmulU : |u|^2*|u|^(-α) = |u|^(2-α) := by
    rw [← Real.rpow_two]
    simpa only [sub_eq_add_neg] using (Real.rpow_add hU (2:ℝ) (-α)).symm
  calc
    R^2*(|u|/|v|)^d ≤ (16*|u|^2)*(K^(-d)*|u|^(-α)) :=
      mul_le_mul hR2 hratio (Real.rpow_nonneg (by positivity) d) (by positivity)
    _ = (16*K^(-d))*|u|^(2-α) := by rw [← hmulU]; ring

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1127):
for x>=1/2 the logarithmic error is at most twice the derivative error. -/
theorem improveA3_log_scalar {x : ℝ} (hx : 1/2 ≤ x) :
    |Real.log x-Real.log (1/2)| ≤ 2*|x-1/2| := by
  have hxp : 0 < x := by linarith
  have hdiv : x/(1/2:ℝ) = 2*x := by ring
  rw [← Real.log_div hxp.ne' (by norm_num),hdiv,
    abs_of_nonneg (Real.log_nonneg (by linarith)),abs_of_nonneg (by linarith : 0 ≤ x-1/2)]
  have hh := Real.log_le_sub_one_of_pos (show 0 < 2*x by positivity)
  linarith

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1127):
the selected exponent delta3=(2-alpha)/2 gives a uniform smallness cutoff.
C and beta are fixed before U and before the point x. -/
theorem improveA3_bootstrap_power (C β : ℝ) (hC : 0 ≤ C) (hβ : 0 < β) :
    ∃ U > 0, ∀ x ∈ Icc (0:ℝ) U, C*x^(2*β) ≤ (1/2)*x^β := by
  let b := (1:ℝ)/(2*(C+1))
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b^(β⁻¹),Real.rpow_pos_of_pos hb _,?_⟩
  intro x hx
  have hp : x^β ≤ b := by
    calc
      x^β ≤ (b^(β⁻¹))^β := Real.rpow_le_rpow hx.1 hx.2 hβ.le
      _ = b := Real.rpow_inv_rpow hb.le hβ.ne'
  have hden : 0 < 2*(C+1) := by positivity
  have hp' := (le_div_iff₀ hden).mp hp
  have hn : 0 ≤ x^β := Real.rpow_nonneg hx.1 β
  have hm : C*x^β ≤ 1/2 := by nlinarith
  have he : x^(2*β) = (x^β)^2 := by rw [← Real.rpow_two,← Real.rpow_mul hx.1]; congr 1; ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right hm hn]

end CriticalCollapse.LocRi191
