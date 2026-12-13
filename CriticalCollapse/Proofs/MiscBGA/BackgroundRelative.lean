module

public import CriticalCollapse.Proofs.MiscBGA.Relative

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set

/-- Uniform smallness choice for Graph node BG-CEPS-B1P
: the cutoff is chosen from the common coefficient and
the positive exponent before the cone, epsilon, or evaluation point. -/
theorem bgCepsB1p_uniformCutoff {D p : ℝ} (hD : 0 < D) (hp : 0 < p) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ U : ℝ, 0 < U → U ≤ U0 → D*U^p ≤ 1/4 := by
  let b := 1/(4*D)
  have hb : 0 < b := by dsimp [b]; positivity
  let U0 := min 1 (b^(1/p))
  have hU0 : 0 < U0 := by dsimp [U0]; positivity
  refine ⟨U0,hU0,min_le_left _ _,?_⟩
  intro U hU hUU
  have hUb : U ≤ b^(1/p) := hUU.trans (min_le_right _ _)
  have hpow := Real.rpow_le_rpow hU.le hUb hp.le
  have hbpow : (b^(1/p))^p=b := by
    rw [← Real.rpow_mul hb.le,one_div_mul_cancel hp.ne',Real.rpow_one]
  rw [hbpow] at hpow
  have hh := mul_le_mul_of_nonneg_left hpow hD.le
  have heq : D*b=(1/4:ℝ) := by dsimp [b]; field_simp
  exact hh.trans_eq heq

/-- Geometric monomial estimate for Graph node BG-CEPS-B1P
. The wider z-1 strip contributes precisely
K^(-d), where K is that strip's positive coefficient. -/
theorem bgCepsB1p_stripMonomial {U v K d : ℝ}
    (hU : 0 < U) (hv : 0 < v) (hK : 0 < K) (hd : 0 ≤ d)
    (hstrip : K*U^(d+2) ≤ v) :
    U^2*(U/v)^d ≤ K^(-d)*U^(2-d*(d+1)) := by
  have hpow := Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < K*U^(d+2)) hstrip (neg_nonpos.mpr hd)
  have heq : U^2*(U/v)^d=U^(d+2)*v^(-d) := by
    rw [Real.div_rpow hU.le hv.le,Real.rpow_neg hv.le,
      Real.rpow_add hU,Real.rpow_two]
    ring_nf
  rw [heq]
  calc
    _ ≤ U^(d+2)*(K*U^(d+2))^(-d) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = K^(-d)*U^(2-d*(d+1)) := by
      rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hU.le]
      rw [mul_left_comm,← Real.rpow_add hU]
      congr 1
      ring_nf

/-- Relative scalar error for Graph node BG-CEPS-B1P. The absolute source C1 error implies the relative error with a
constant depending only on C,K,c. The simple bound sqrt(Uv)+v <= 2U
avoids any loss near the centre. This is an estimate adapter, not a full
predecessor contract. -/
theorem bgCepsB1p_scalarRelative {U v K d C c p : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hv : 0 < v) (hvU : v ≤ U)
    (hK : 0 < K) (hd : 0 ≤ d) (hC : 0 ≤ C) (hc : c ≠ 0)
    (hstrip : K*U^(d+2) ≤ v)
    (hp : |p-c/(Real.sqrt (U*v)+v)| ≤
      C*(U^(d+1)*v^(-d)+U^(1+(d+1)/2-d*(d+1)))) :
    |p/(c/(Real.sqrt (U*v)+v))-1| ≤
      (2*C/|c|)*(K^(-d)+1)*U^(2-d*(d+1)) := by
  have hsqrt : Real.sqrt (U*v) ≤ U := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hU.le,by nlinarith⟩
  have hden : 0 < Real.sqrt (U*v)+v := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hv
  have hbase : c/(Real.sqrt (U*v)+v) ≠ 0 := div_ne_zero hc hden.ne'
  have hmon := bgCepsB1p_stripMonomial hU hv hK hd hstrip
  have hmon' : U*(U^(d+1)*v^(-d)) ≤ K^(-d)*U^(2-d*(d+1)) := by
    convert hmon using 1
    rw [Real.div_rpow hU.le hv.le,Real.rpow_neg hv.le,
      Real.rpow_add hU,Real.rpow_one]
    ring_nf
  have hother : U*U^(1+(d+1)/2-d*(d+1)) ≤ U^(2-d*(d+1)) := by
    calc
      _ = U^(1+(1+(d+1)/2-d*(d+1))) := by rw [Real.rpow_add hU,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  rw [div_sub_one hbase,abs_div,abs_div,abs_of_pos hden]
  rw [div_div_eq_mul_div]
  calc
    _ ≤ (C*(U^(d+1)*v^(-d)+U^(1+(d+1)/2-d*(d+1))))*(2*U)/|c| := by
      apply div_le_div_of_nonneg_right _ (abs_nonneg c)
      exact mul_le_mul hp (by linarith) hden.le (by positivity)
    _ = (2*C/|c|)*(U*(U^(d+1)*v^(-d))+U*U^(1+(d+1)/2-d*(d+1))) := by ring
    _ ≤ (2*C/|c|)*(K^(-d)*U^(2-d*(d+1))+U^(2-d*(d+1))) :=
      mul_le_mul_of_nonneg_left (add_le_add hmon' hother) (by positivity)
    _ = _ := by ring

/-- Relative radius error for Graph node BG-CEPS-B1P: the source cubic radius error and r <= 2 r_G yield the relative
factor, including r_G=0 on the centre. No division by a vanishing leading
radius is assumed. -/
theorem bgCepsB1p_radiusRelative {r rG B : ℝ}
    (hr : 0 ≤ r) (hrG : 0 ≤ rG) (hcomp : r ≤ 2*rG) (hB : 0 ≤ B)
    (herr : |r-rG| ≤ B*r) :
    ∃ a2 : ℝ, r=rG*(1+a2) ∧ |a2| ≤ 2*B := by
  by_cases hz : rG=0
  · have hr0 : r=0 := by rw [hz] at hcomp; linarith
    exact ⟨0,by simp [hz,hr0],by simpa only [abs_zero] using (show (0:ℝ) ≤ 2*B by positivity)⟩
  · have hrGp : 0 < rG := lt_of_le_of_ne hrG (Ne.symm hz)
    refine ⟨(r-rG)/rG,?_,?_⟩
    · field_simp
      ring_nf
    · rw [abs_div,abs_of_pos hrGp,div_le_iff₀ hrGp]
      nlinarith

end CriticalCollapse.MiscBGA
