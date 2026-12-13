module

public import CriticalCollapse.Proofs.RiEps.EpsilonGeometry
public import CriticalCollapse.Proofs.RrChainA.TableActual

@[expose] public section
namespace CriticalCollapse.RiEps
open Set NCData Elem

/-- Graph node RIE-BC3 (RIEPS-CLOSE §§4.2 and 5.3): the
unshifted gamma radial weight is bounded by a fixed multiple of
the intrinsic shifted weight on the full source epsilon range. -/
theorem rieBC3_radialWeight_shift {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ C ≥ 1, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn : ℝ, -1 ≤ uIn → ∀ eps ∈ Ioc (0:ℝ) (1/16),
      ∀ p ∈ regionIEps uIn (uEps eps) c L eps,
        |p.1/p.2|^(c^2) ≤ C*|p.1/p.2|^((cEps c eps)^2) := by
  obtain ⟨K,hK,_,_,HK⟩ := epsilonCurveCoefficient_bounds hn hL
  let M := |Real.log K|+2*Real.log 2
  let C := Real.exp (2*M)
  refine ⟨C,(Real.one_le_exp_iff.mpr (by dsimp [M]; positivity)),?_⟩
  intro c hc uIn huIn eps he p hp
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he.2])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hce2 : (cEps c eps)^2 ≤ c^2 := by
    change ((1-eps)*c)^2 ≤ c^2
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [he.1,he.2])
      (sq_nonneg c)).trans_eq (one_mul _)
  obtain ⟨_,_,hX,hlog⟩ := epsilonRegion_scaleFacts hK (HK c eps hc he.1.le he.2).1
    hL hce (hce2.trans hc1.le) he.1 (he.2.trans (by norm_num)) huIn hp
  let X := |p.1/p.2|
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hsmall : c^2-(cEps c eps)^2 ≤ 2*eps := by
    rw [cEps,mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg eps) (sq_nonneg c),
      mul_nonneg (sub_nonneg.mpr hc1.le) he.1.le]
  have hE : X^(c^2-(cEps c eps)^2) ≤ C := by
    rw [Real.rpow_def_of_pos hX0]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hsmall (Real.log_nonneg hX)
    nlinarith only [h,hlog]
  calc
    _ = X^(c^2-(cEps c eps)^2)*X^((cEps c eps)^2) := by
      rw [← Real.rpow_add hX0]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hX0.le _)

end CriticalCollapse.RiEps
