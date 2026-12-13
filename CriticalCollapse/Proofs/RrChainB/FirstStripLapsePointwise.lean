module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory

/-- RR-64-B1 (B1-ΩV), RR64B-CLOSE §4.4. Integration of the
outgoing logarithmic lapse equation along an incoming segment
preserves the curve term and gives the required bulk weight. -/
theorem rr64B1_outgoingLapseOnIncomingSegment (A : ℝ) (hA : 0 ≤ A)
    {B x m W Uc U L Lc : ℝ} {F : ℝ → ℝ} (hB : 0 ≤ B)
    (hx : 0 ≤ x)
    (hW : 0 < W) (hUc : 0 < Uc) (hUUc : Uc ≤ U)
    (hBound : ∀ t ∈ Icc Uc U, |F t| ≤ B*(t^x+W^(m-1)*t^(-3/2:ℝ)))
    (hCurve : |Lc| ≤ A*W^(m-1)*Uc^(-1/2:ℝ))
    (hTransport : L = Lc+∫ t in Uc..U, F t) :
    |L|+|Lc| ≤ (1+2*A+2*B)*(U^(x+1)+W^(m-1)*Uc^(-1/2:ℝ)) := by
  have hU := hUc.trans_le hUUc
  have hx1 : 0 < x+1 := by linarith only [hx]
  have hPos (t : ℝ) (ht : t ∈ Icc Uc U) : 0 < t := hUc.trans_le ht.1
  have hPow (q : ℝ) : ContinuousOn (fun t : ℝ => t^q) (Icc Uc U) :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (hPos t ht).ne')
  have hReg : ContinuousOn (fun t : ℝ => B*(t^x+W^(m-1)*t^(-3/2:ℝ))) (Icc Uc U) :=
    continuousOn_const.mul ((hPow x).add (continuousOn_const.mul (hPow _)))
  have hZero : (0:ℝ) ∉ uIcc Uc U := by
    rw [uIcc_of_le hUUc]
    exact fun hz => (hPos 0 hz).false
  have hInt : |∫ t in Uc..U, F t| ≤ ∫ t in Uc..U, B*(t^x+W^(m-1)*t^(-3/2:ℝ)) := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hUUc _
      (hReg.intervalIntegrable_of_Icc hUUc)
    filter_upwards [] with t
    intro ht
    rw [Real.norm_eq_abs]
    exact hBound t ⟨ht.1.le,ht.2⟩
  have hRegInt : (∫ t in Uc..U, t^x) ≤ U^(x+1) := by
    rw [integral_rpow (Or.inr ⟨by linarith only [hx],hZero⟩)]
    apply (div_le_iff₀ hx1).2
    have hUpper : U^(x+1) ≤ U^(x+1)*(x+1) :=
      le_mul_of_one_le_right (by positivity) (by linarith only [hx])
    linarith only [hUpper,Real.rpow_nonneg hUc.le (x+1)]
  have hSingInt : (∫ t in Uc..U, t^(-3/2:ℝ)) ≤ 2*Uc^(-1/2:ℝ) := by
    rw [integral_rpow (Or.inr ⟨by norm_num,hZero⟩)]
    norm_num
    linarith only [Real.rpow_nonneg hU.le (-1/2:ℝ)]
  have hInt' : |∫ t in Uc..U, F t| ≤
      B*(U^(x+1)+2*W^(m-1)*Uc^(-1/2:ℝ)) := by
    apply hInt.trans
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      ((hPow x).intervalIntegrable_of_Icc hUUc)
      (((hPow (-3/2:ℝ)).const_mul (W^(m-1))).intervalIntegrable_of_Icc hUUc),
      intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hB
    rw [show 2*W^(m-1)*Uc^(-1/2:ℝ) = W^(m-1)*(2*Uc^(-1/2:ℝ)) by ring]
    exact add_le_add hRegInt (mul_le_mul_of_nonneg_left hSingInt (by positivity))
  rw [hTransport]
  have hTriangle := abs_add_le Lc (∫ t in Uc..U, F t)
  have hX : 0 ≤ U^(x+1) := Real.rpow_nonneg hU.le _
  have hY : 0 ≤ W^(m-1)*Uc^(-1/2:ℝ) := by positivity
  nlinarith only [hTriangle,hCurve,hInt',mul_nonneg hA hX,mul_nonneg hB hX,hX,hY]


/-- RR-64-B1 (B1-ΩV), RR64B-CLOSE §4.4. The null lapse transport
equation and the scalar and lapse bulk rows yield the outgoing lapse
bound on each closed fixed-outgoing segment. -/
theorem rr64B1_outgoingLapseFromTransport (A : ℝ) (hA : 0 ≤ A)
    {Λ B x m W u uC : ℝ} {ω φu φV ell : ℝ → ℝ}
    (hB : 0 ≤ B) (hx : 0 ≤ x) (hW : 0 < W) (hu : u ≤ uC) (huC : uC < 0)
    (hCurve : |ell uC| ≤ A*W^(m-1)*|uC|^(-1/2:ℝ))
    (hω : ∀ t ∈ Icc u uC, |ω t| ≤ B*|t|^x)
    (hφu : ∀ t ∈ Icc u uC, |φu t| ≤ B*|t|⁻¹)
    (hφV : ∀ t ∈ Icc u uC, |φV t| ≤ B*(W^(m-1)*|t|^(-1/2:ℝ)+|t|^(x+1)))
    (hF : ContinuousOn (fun t => (Λ/2)*ω t-φu t*φV t) (Icc u uC))
    (hEq : ∀ t ∈ Icc u uC,
      HasDerivWithinAt ell ((Λ/2)*ω t-φu t*φV t) (Icc u uC) t) :
    |ell u|+|ell uC| ≤ (1+2*A+2*(|Λ/2| *B+B^2))*
      (|u|^(x+1)+W^(m-1)*|uC|^(-1/2:ℝ)) := by
  let f := fun t => (Λ/2)*ω t-φu t*φV t
  have hU : u < 0 := hu.trans_lt huC
  have hUorder : -uC ≤ -u := neg_le_neg hu
  have hUpos : 0 < -uC := neg_pos.mpr huC
  have hInt := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu
    (fun t ht => (hEq t ht).continuousWithinAt)
    (fun t ht => ((hEq t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (hF.intervalIntegrable_of_Icc hu)
  have hTransport : ell u = ell uC+∫ t in -uC..-u, -f (-t) := by
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg,neg_neg,neg_neg]
    change (∫ t in u..uC, f t) = ell uC-ell u at hInt
    linarith only [hInt]
  rw [abs_of_neg hU,abs_of_neg huC]
  rw [abs_of_neg huC] at hCurve
  apply rr64B1_outgoingLapseOnIncomingSegment A hA
    (by positivity : 0 ≤ |Λ/2| *B+B^2) hx hW hUpos hUorder _ hCurve hTransport
  intro t ht
  have hSeg : -t ∈ Icc u uC := ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have ht0 : 0 < t := hUpos.trans_le ht.1
  have hω' := hω (-t) hSeg
  have hφu' := hφu (-t) hSeg
  have hφV' := hφV (-t) hSeg
  rw [abs_neg,abs_of_pos ht0] at hω' hφu' hφV'
  rw [abs_neg]
  have hProd : |φu (-t)*φV (-t)| ≤
      B^2*(W^(m-1)*t^(-3/2:ℝ)+t^x) := by
    rw [abs_mul]
    calc
      _ ≤ (B*t⁻¹)*(B*(W^(m-1)*t^(-1/2:ℝ)+t^(x+1))) :=
        mul_le_mul hφu' hφV' (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [← Real.rpow_neg_one,show (B*t^(-1:ℝ))*(B*(W^(m-1)*t^(-1/2:ℝ)+t^(x+1))) =
          B^2*(W^(m-1)*(t^(-1:ℝ)*t^(-1/2:ℝ))+t^(-1:ℝ)*t^(x+1)) by ring,
          ← Real.rpow_add ht0,← Real.rpow_add ht0,
          show (-1:ℝ)+(-1/2) = -3/2 by norm_num,show -1+(x+1) = x by ring]
  dsimp only [f]
  calc
    _ ≤ |(Λ/2)*ω (-t)|+|φu (-t)*φV (-t)| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        abs_sub_le ((Λ/2)*ω (-t)) 0 (φu (-t)*φV (-t))
    _ ≤ |Λ/2| *(B*t^x)+B^2*(W^(m-1)*t^(-3/2:ℝ)+t^x) := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hω' (abs_nonneg _)) hProd
    _ ≤ _ := by
      nlinarith only [show 0 ≤ |Λ/2| *B*(W^(m-1)*t^(-3/2:ℝ)) by positivity]

end CriticalCollapse.RrChainB
