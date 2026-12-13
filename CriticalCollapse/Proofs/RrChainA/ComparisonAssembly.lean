module

public import CriticalCollapse.Proofs.RrChainA.ApproximateEstimates

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294 GammaCe

/-- Graph node RR-65-1 (P63-65-RERUNS L410–415), comparison calculus:
a common coefficient controls the reciprocal lapse and radius derivative,
and also the background weight, without losing an epsilon-dependent factor.
This lemma is an analytic implication, not a source predecessor export. -/
theorem rr651_comparisonChain {L H C W Wbg N R : ℝ}
    (hL : 0 < L) (hH : 0 ≤ H) (hC : 1 ≤ C)
    (hW : 0 ≤ W) (hbg : Wbg ≤ W) (hpair : W ≤ 68*Wbg)
    (hNlo : L*W ≤ N) (hNhi : N ≤ H*W)
    (hRlo : C⁻¹*N ≤ R) (hRhi : R ≤ C*N) :
    let B := 68*(1+L⁻¹+H)*(1+C)
    0 < B ∧ B⁻¹*W ≤ N ∧ N ≤ B*W ∧
      B⁻¹*W ≤ R ∧ R ≤ B*W ∧
      B⁻¹*Wbg ≤ N ∧ N ≤ B*Wbg ∧
      B⁻¹*Wbg ≤ R ∧ R ≤ B*Wbg := by
  intro B
  have hCp : 0 < C := by linarith
  have hLi : 0 < L⁻¹ := inv_pos.mpr hL
  have hA : 0 < 1+L⁻¹+H := by positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hN : 0 ≤ N := (mul_nonneg hL.le hW).trans hNlo
  have hR : 0 ≤ R := (mul_nonneg (inv_pos.mpr hCp).le hN).trans hRlo
  have hWbg : 0 ≤ Wbg := by linarith only [hW,hpair]
  have hWN : W ≤ L⁻¹*N := by
    have hh := mul_le_mul_of_nonneg_left hNlo hLi.le
    simpa only [← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul] using hh
  have hNR : N ≤ C*R := by
    have hh := mul_le_mul_of_nonneg_left hRlo hCp.le
    simpa only [← mul_assoc,mul_inv_cancel₀ hCp.ne',one_mul] using hh
  have hWR : W ≤ (L⁻¹*C)*R := hWN.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hNR hLi.le)
  have hcoef : L⁻¹ ≤ B ∧ H ≤ B ∧ L⁻¹*C ≤ B ∧ C*H ≤ B := by
    have h1 : L⁻¹ ≤ 1+L⁻¹+H := by linarith
    have h2 : H ≤ 1+L⁻¹+H := by linarith
    have h3 : 1 ≤ 1+C := by linarith
    have h4 : C ≤ 1+C := by linarith
    have h5 : 1+L⁻¹+H ≤ (1+L⁻¹+H)*(1+C) := by nlinarith
    dsimp [B]
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor
    · have hh := mul_le_mul h1 h4 hCp.le hA.le
      nlinarith
    · have hh := mul_le_mul h2 h4 hCp.le hA.le
      nlinarith
  have hcoef68 : 68*H ≤ B ∧ 68*(C*H) ≤ B := by
    dsimp [B]
    have hh := mul_le_mul (show H ≤ 1+L⁻¹+H by linarith)
      (show C ≤ 1+C by linarith) hCp.le hA.le
    constructor <;> nlinarith
  have hNup : N ≤ B*W := hNhi.trans (mul_le_mul_of_nonneg_right hcoef.2.1 hW)
  have hRup : R ≤ B*W := hRhi.trans ((mul_le_mul_of_nonneg_left hNhi hCp.le).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef.2.2.2 hW))
  have hNlow : B⁻¹*W ≤ N := by
    have hh : W ≤ B*N := hWN.trans (mul_le_mul_of_nonneg_right hcoef.1 hN)
    have hi := mul_le_mul_of_nonneg_left hh (inv_pos.mpr hB).le
    simpa only [← mul_assoc,inv_mul_cancel₀ hB.ne',one_mul] using hi
  have hRlow : B⁻¹*W ≤ R := by
    have hh : W ≤ B*R := hWR.trans (mul_le_mul_of_nonneg_right hcoef.2.2.1 hR)
    have hi := mul_le_mul_of_nonneg_left hh (inv_pos.mpr hB).le
    simpa only [← mul_assoc,inv_mul_cancel₀ hB.ne',one_mul] using hi
  refine ⟨hB,hNlow,hNup,hRlow,hRup,
    (mul_le_mul_of_nonneg_left hbg (inv_pos.mpr hB).le).trans hNlow,?_,
    (mul_le_mul_of_nonneg_left hbg (inv_pos.mpr hB).le).trans hRlow,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hpair hH
    exact hNhi.trans (hh.trans (by
      simpa only [mul_left_comm,mul_assoc] using
        mul_le_mul_of_nonneg_right hcoef68.1 hWbg))
  · have hh := mul_le_mul_of_nonneg_left hpair (mul_nonneg hCp.le hH)
    have hRhi' : R ≤ (C*H)*W := hRhi.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hNhi hCp.le)
    exact hRhi'.trans (hh.trans (by
      simpa only [mul_left_comm,mul_assoc] using
        mul_le_mul_of_nonneg_right hcoef68.2 hWbg))

end CriticalCollapse.RrChainA
