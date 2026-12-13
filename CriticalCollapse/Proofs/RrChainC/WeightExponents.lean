module

public import CriticalCollapse.Proofs.RrChainC.WeightConversion
public import CriticalCollapse.Proofs.RrChainC.WeightWidths

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem NCData Rrx294 RrChainA

/-- Graph node RR-64-B-W (RR-64-B §4.2): on the whole actual
fixed-v segment, including its matching-curve endpoint, the epsilon
X weights lie between X and 4X and the epsilon Y weight lies between
Y and 256Y. One pair of cutoffs precedes all varying parameters and
points; the factors are absolute. -/
theorem rr64bW_segmentPowerComparisons {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsB → -U ≤ uIn →
      ∀ p ∈ regionIIEps uIn (uEps eps) c Λ eps,
        p.2 ≤ epsilonSeam c Λ eps →
        ∀ s ∈ Icc p.1 (inverseEpsilonCurve c Λ eps p.2),
          (s,p.2) ∈ regionIIEps uIn (uEps eps) c Λ eps ∧
          |p.1|^(c^2+2) ≤ |p.1|^((cEps c eps)^2+2) ∧
          |p.1|^((cEps c eps)^2+2) ≤ 4*|p.1|^(c^2+2) ∧
          |s|^(c^2+2) ≤ |s|^((cEps c eps)^2+2) ∧
          |s|^((cEps c eps)^2+2) ≤ 4*|s|^(c^2+2) ∧
          |p.2|^(c^2) ≤ |p.2|^((cEps c eps)^2) ∧
          |p.2|^((cEps c eps)^2) ≤ 256*|p.2|^(c^2) := by
  obtain ⟨U,hU,hU1,epsB,heB,heB1,HW⟩ := rr64bW_firstStripWidths hn hΛ
  refine ⟨U,hU,hU1,epsB,heB,heB1,?_⟩
  intro c eps uIn hc heps heCut huIn p hp hpEnd s hs
  have hcp := rrP_sourceParameterBounds hn hc
  have hpar := rrP_parameterShifts hcp.1 hcp.2 heps.le (heCut.trans heB1)
  have hce : cEps c eps ≠ 0 := by
    apply sq_pos_iff.mp
    linarith [hpar.2.2.2.1]
  have hsegment := rr64bW_segmentInStrip hΛ hce (uEps_neg heps) rfl hp hpEnd hs
  obtain ⟨hu,hv,hTU,hUunit,hVunit,hwidthU,hwidthV⟩ :=
    HW c eps uIn hc heps heCut huIn p hp hpEnd
  obtain ⟨hs0,_,_,hsunit,_,hwidthS,_⟩ :=
    HW c eps uIn hc heps heCut huIn (s,p.2) hsegment.1 hpEnd
  have he2 : Real.exp (2*Real.log 2) = (4 : ℝ) := by
    rw [show 2*Real.log 2 = Real.log 2+Real.log 2 by ring,Real.exp_add,
      Real.exp_log (by norm_num)]
    norm_num
  have he8 : Real.exp (2*(4*Real.log 2)) = (256 : ℝ) := by
    rw [show 2*(4*Real.log 2) = (8 : ℕ)*Real.log 2 by ring,Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
    norm_num
  have hshift : c^2+2-(c^2-(cEps c eps)^2) = (cEps c eps)^2+2 := by ring
  have hd : 0 ≤ c^2-(cEps c eps)^2 :=
    (mul_nonneg heps.le (sq_nonneg c)).trans hpar.2.1
  have hpu := rr64bW_shiftedPower (b := c^2+2) (abs_pos.mpr hu.ne) hUunit
    hd hpar.2.2.1 hwidthU
  have hps := rr64bW_shiftedPower (b := c^2+2) (abs_pos.mpr hs0.ne) hsunit
    hd hpar.2.2.1 hwidthS
  have hpv := rr64bW_shiftedPower (b := c^2) (abs_pos.mpr hv.ne) hVunit
    hd hpar.2.2.1 hwidthV
  rw [hshift,he2] at hpu hps
  rw [sub_sub_cancel,he8] at hpv
  exact ⟨hsegment.1,hpu.1,hpu.2,hps.1,hps.2,hpv.1,hpv.2⟩

end CriticalCollapse.RrChainC
