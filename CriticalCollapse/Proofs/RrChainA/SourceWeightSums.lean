module

public import CriticalCollapse.Proofs.Rrx294.SumComparisons

@[expose] public section
namespace CriticalCollapse.RrChainA
open Elem NCData Rrx294

/-- RR-P5(iii) (P63-65-RERUNS L131–145): the literal two-term weights
meet the displayed comparison constants, including at V=0. -/
theorem rrP_sourceWeightSums {c eps U W m : ℝ} (hc : c^2 ≤ 1)
    (he : 0 < eps) (he16 : eps ≤ 1/16)
    (hU : |uEps eps| ≤ U) (hU1 : U ≤ 1)
    (hW : 0 ≤ W) (hW1 : W ≤ 1) (hm : 0 < m) :
    U^(c^2+2)+W^m ≤ U^((cEps c eps)^2+2)+W^(m*(1-eps)^2) ∧
    U^((cEps c eps)^2+2)+W^(m*(1-eps)^2) ≤ 64*(U^(c^2+2)+W^m) := by
  let a := U^(c^2+2)
  let b := W^m
  let s := (1-eps)^2
  have hU0 : 0 < U := (abs_pos.mpr (uEps_neg he).ne).trans_le hU
  have ha : 0 < a := Real.rpow_pos_of_pos hU0 _
  have hb : 0 ≤ b := Real.rpow_nonneg hW _
  have hs : 1/4 ≤ s := by dsimp [s]; nlinarith only [he16,sq_nonneg eps]
  have hs1 : s ≤ 1 := by
    dsimp [s]
    nlinarith only [mul_nonneg he.le (show 0 ≤ 2-eps by linarith only [he16])]
  have hf : U^((cEps c eps)^2+2) ≤ 4*a := by
    have hpow := (rrP_powerWidth he hU hU1 (-(c^2*(2-eps)))).2
    have habs : |-(c^2*(2-eps))| ≤ 2 := by
      have he2 : 0 ≤ 2-eps := by linarith only [he16]
      rw [abs_of_nonpos (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) he2))]
      nlinarith only [mul_le_mul_of_nonneg_right hc he2,he]
    have h4 : U^(-(c^2*(2-eps))*eps) ≤ 4 := calc
      _ ≤ (2 : ℝ)^|-(c^2*(2-eps))| := hpow
      _ ≤ (2 : ℝ)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) habs
      _ = 4 := by norm_num
    have heq : (cEps c eps)^2+2 = (c^2+2)+ (-(c^2*(2-eps)))*eps := by
      unfold cEps
      ring
    rw [heq,Real.rpow_add hU0]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left h4 ha.le
  have h64 : a^(s-1) ≤ 64 := by
    dsimp [a]
    rw [← Real.rpow_mul hU0.le]
    have heq : (c^2+2)*(s-1) = (-(c^2+2)*(2-eps))*eps := by dsimp [s]; ring
    rw [heq]
    have he2 : 0 ≤ 2-eps := by linarith only [he16]
    have habs : |-(c^2+2)*(2-eps)| ≤ 6 := by
      rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) he2)]
      nlinarith only [mul_le_mul_of_nonneg_right (show c^2+2 ≤ 3 by linarith) he2,he]
    calc
      _ ≤ (2 : ℝ)^|-(c^2+2)*(2-eps)| := (rrP_powerWidth he hU hU1 _).2
      _ ≤ (2 : ℝ)^(6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) habs
      _ = 64 := by norm_num
  have hA : a^s ≤ 64*a := by
    rw [show s = 1+(s-1) by ring, Real.rpow_add ha,Real.rpow_one]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left h64 ha.le
  refine ⟨(rrP_weightSums (sq_nonneg c) hc he he16 hU hU1 hW hW1 hm).1,?_⟩
  change _ + W^(m*s) ≤ 64*(a+b)
  rw [Real.rpow_mul hW]
  by_cases hab : a ≤ b
  · have hbp := ha.trans_le hab
    have hbpower : b^s ≤ 64*b := by
      have ht := (Real.rpow_le_rpow_of_nonpos ha hab (sub_nonpos.mpr hs1)).trans h64
      have heq : b^s = b*b^(s-1) := by
        conv_lhs => rw [show s = 1+(s-1) by ring,Real.rpow_add hbp,Real.rpow_one]
      rw [heq]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left ht hb
    linarith only [hf,hbpower,ha.le]
  by_cases hba : a/16 ≤ b
  · have hbpower := (Real.rpow_le_rpow hb (le_of_not_ge hab) (by linarith only [hs])).trans hA
    linarith only [hf,hbpower,hba]
  · have hconst : (1/16 : ℝ)^s ≤ 1/2 := by
      have ht := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1/16)
        (by norm_num) hs
      have heq : (1/16 : ℝ)^(1/4 : ℝ) = 1/2 := by
        rw [show (1/16 : ℝ) = (1/2 : ℝ)^(4 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
        norm_num
      rw [heq] at ht
      exact ht
    have hbpower : b^s ≤ 32*a := by
      have hsmall := Real.rpow_le_rpow hb (le_of_not_ge hba) (by linarith only [hs] : 0 ≤ s)
      rw [div_eq_mul_one_div,Real.mul_rpow ha.le (by norm_num : (0:ℝ) ≤ 1/16)] at hsmall
      calc
        _ ≤ a^s*(1/16 : ℝ)^s := hsmall
        _ ≤ (64*a)*(1/2) := mul_le_mul hA hconst (by positivity) (by positivity)
        _ = _ := by ring
    linarith only [hf,hbpower,ha.le,hb]

end CriticalCollapse.RrChainA
