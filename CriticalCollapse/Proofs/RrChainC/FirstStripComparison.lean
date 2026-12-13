module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set NCData Elem Rrx294 RrChainA

/-- Graph node RR-64-B-W (RR-P2 and RR-64-B §1.3): the actual real
index is positive and bounded by the fixed integer n throughout the
reviewed epsilon range. -/
theorem rr64bW_indexBounds {n : ℕ} {c eps : ℝ}
    (hn : 4 ≤ n) (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1/16) :
    1 ≤ 2*firstStripIndex c eps ∧ firstStripIndex c eps ≤ n ∧
      (cEps c eps)^2 < 1 := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp := rrP_sourceParameterBounds hn hc
  have hs := rrP_parameterShifts hp.1 hp.2 heps heps1
  have ha : (cEps c eps)^2 < 1 := hs.2.2.2.2.1.trans_lt hp.2
  have hd : 0 < 2*(1-(cEps c eps)^2) := by linarith
  have hnid : 2*(n : ℝ)*(1-c^2) = 1 := by rw [hc]; field_simp; ring
  refine ⟨?_,?_,ha⟩
  · unfold firstStripIndex
    rw [mul_one_div]
    apply (le_div_iff₀ hd).mpr
    nlinarith only [sq_nonneg (cEps c eps)]
  · unfold firstStripIndex
    apply (div_le_iff₀ hd).mpr
    nlinarith only [hs.2.2.2.2.1,hnid,hn0]

/-- Graph node RR-64-B-W (RR-64-B §3.5, invariant gamma): the
literal C0 gamma weight is the homogeneous gamma weight used by W.
This is an algebraic equivalence, without any domain premise. -/
theorem rr64bW_gammaWeight {U Y a : ℝ} (hU : 0 < U) (hY : 0 ≤ Y) :
    (U^2+Y*U^(-a))⁻¹ = U^a/(U^(a+2)+Y) := by
  have hu : 0 < U^a := Real.rpow_pos_of_pos hU _
  have hpow : U^(a+2) = U^a*U^2 := by rw [Real.rpow_add hU,Real.rpow_two]
  rw [Real.rpow_neg hU.le,hpow]
  field_simp

/-- Graph node RR-64-B-W (RR-64-B §§3.5,4.2): projecting the power
chart's complete C0 row gives all six physical-coordinate comparisons
needed by the checked W calculation. The chart coefficient 2m is kept,
and one B works uniformly for m ≤ n. This is an analytic helper; its
C0 input is not named as the complete RR-64-B1 predecessor. -/
theorem rr64bW_fromPowerC0 {n A m U Y a rv gamma r : ℝ}
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hm0 : 1 ≤ 2*m) (hm1 : m ≤ n)
    (hU : 0 < U) (hY : 0 < Y)
    (hr0 : A⁻¹*U ≤ r) (hr1 : r ≤ A*U)
    (hg0 : A⁻¹*(U^2+Y*U^(-a))⁻¹ ≤ gamma)
    (hg1 : gamma ≤ A*(U^2+Y*U^(-a))⁻¹)
    (hv0 : A⁻¹*(U^(a+2)+Y) ≤ 2*m*Y*rv)
    (hv1 : 2*m*Y*rv ≤ A*(U^(a+2)+Y)) :
    let B := 2*n*A
    (U^(a+2)+Y)/(B*Y) ≤ rv ∧ rv ≤ B*(U^(a+2)+Y)/Y ∧
    U^(a+2)/(B*(U^(a+2)+Y)*U^2) ≤ gamma ∧
    gamma ≤ B*U^(a+2)/((U^(a+2)+Y)*U^2) ∧
    U/B ≤ r ∧ r ≤ B*U := by
  have hA0 : 0 < A := by linarith
  have hn0 : 0 < n := by linarith
  have hm : 0 < 2*m := by linarith
  let B := 2*n*A
  have hB : 0 < B := by dsimp only [B]; positivity
  have hAB : A ≤ B := by dsimp only [B]; nlinarith only [hn,hA0]
  have hmA : A*(2*m) ≤ B := by dsimp only [B]; nlinarith only [hm1,hA0]
  have hsum : 0 < U^(a+2)+Y := by positivity
  have hrv : 0 < rv := by
    have hl : 0 < A⁻¹*(U^(a+2)+Y) := by positivity
    have hh := hl.trans_le hv0
    nlinarith only [hh,mul_pos hm hY]
  have hnorm : U^(a+2)/((U^(a+2)+Y)*U^2) = (U^2+Y*U^(-a))⁻¹ := by
    rw [rr64bW_gammaWeight hU hY.le,Real.rpow_add hU,Real.rpow_two]
    field_simp
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply (div_le_iff₀ (mul_pos hB hY)).mpr
    have hh := (inv_mul_le_iff₀ hA0).mp hv0
    nlinarith only [hh,mul_le_mul_of_nonneg_right hmA (mul_nonneg hY.le hrv.le)]
  · apply (le_div_iff₀ hY).mpr
    have hh : Y*rv ≤ 2*m*Y*rv := by nlinarith only [hm0,mul_pos hY hrv]
    simpa only [mul_comm rv Y] using hh.trans (hv1.trans (mul_le_mul_of_nonneg_right hAB hsum.le))
  · have hi : B⁻¹ ≤ A⁻¹ := inv_anti₀ hA0 hAB
    have h := (mul_le_mul_of_nonneg_right hi (inv_nonneg.mpr (by positivity))).trans hg0
    convert h using 1
    rw [show U^(a+2)/(B*(U^(a+2)+Y)*U^2) = B⁻¹*(U^(a+2)/((U^(a+2)+Y)*U^2)) by simp only [div_eq_mul_inv,mul_inv_rev]; ring,hnorm]
  · calc
      gamma ≤ A*(U^2+Y*U^(-a))⁻¹ := hg1
      _ ≤ B*(U^2+Y*U^(-a))⁻¹ := mul_le_mul_of_nonneg_right hAB (by positivity)
      _ = _ := by rw [← hnorm]; ring
  · calc
      U/B ≤ A⁻¹*U := by rw [div_eq_mul_inv,mul_comm]; exact mul_le_mul_of_nonneg_right (inv_anti₀ hA0 hAB) hU.le
      _ ≤ r := hr0
  · exact hr1.trans (mul_le_mul_of_nonneg_right hAB hU.le)

end CriticalCollapse.RrChainC
