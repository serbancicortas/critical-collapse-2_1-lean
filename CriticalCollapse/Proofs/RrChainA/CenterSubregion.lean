module

public import CriticalCollapse.Proofs.RrChainA.CenterIdentification
public import CriticalCollapse.Proofs.Riabc272.RegionRegular
public import CriticalCollapse.Proofs.SmallB151.EnergyRhoT

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set NCData Ri211 Riabc272 CentreExt DoubleNull

/-- Graph node RR-63-A (RR-63A-CLOSE L81–142): the subregion at and
below the seam has unique within-domain derivatives, including its centre,
initial corner, and seam endpoints. -/
theorem rr63a_belowSeam_uniqueDiff {c Λ eps uIn a : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (huIn : uIn < a) (ha : a < 0)
    (hP1 : curveCoeffEps c Λ eps * |uIn|^((cEps c eps)^2+1) < 1) :
    UniqueDiffOn ℝ (regionIEps uIn a c Λ eps ∩ {p | p.2 ≤ a}) := by
  let K := curveCoeffEps c Λ eps
  let d := (cEps c eps)^2
  have hK : 0 < K := rrP_curveCoefficient_pos (c := c) (eps := eps) hΛ
  have hcurve {s : ℝ} (hsIn : uIn ≤ s) (hs : s < 0) :
      s < vCurveEps c Λ eps s := by
    have hm : |s| ≤ |uIn| := by rw [abs_of_neg hs, abs_of_neg (huIn.trans ha)]; linarith
    have hsmall : K * |s|^(d+1) < 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hm (by dsimp [d]; positivity))
        hK.le).trans_lt hP1
    have hpow : |s|^(d+2) = |s|^(d+1)*|s| := by
      rw [show d+2 = (d+1)+1 by ring, Real.rpow_add (abs_pos.mpr hs.ne), Real.rpow_one]
    rw [rrP_curveFormula hc]
    change s < -(K * |s|^(d+2))
    rw [hpow, ← mul_assoc, ← neg_lt_neg_iff, neg_neg, ← abs_of_neg hs]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall (abs_pos.mpr hs.ne)
  have htri {s t : ℝ} (hq : (s,t) ∈ regionIEps uIn a c Λ eps) (ht : t ≤ a) :
      centreTriangle s t ⊆ regionIEps uIn a c Λ eps ∩ {p | p.2 ≤ a} := by
    intro q hqT
    exact ⟨rr63a_centerTriangle hΛ hc ha hq ht hqT, hqT.2.2.trans ht⟩
  intro p hp
  by_cases hlt : p.1 < p.2
  · exact (uniqueDiffOn_centreTriangle hlt p ⟨le_rfl, hlt.le, le_rfl⟩).mono (htri hp.1 hp.2)
  have hdiag : p.1 = p.2 := le_antisymm hp.1.2.2.1 (le_of_not_gt hlt)
  by_cases hpA : p.1 < a
  · let t := min a (vCurveEps c Λ eps p.1)
    have ht : p.1 < t := lt_min hpA (hcurve hp.1.1 (hpA.trans ha))
    have hpt : (p.1,t) ∈ regionIEps uIn a c Λ eps :=
      ⟨hp.1.1, hpA.le, ht.le, min_le_right _ _⟩
    exact (uniqueDiffOn_centreTriangle ht p
      ⟨le_rfl, hdiag.le, hdiag.ge.trans ht.le⟩).mono (htri hpt (min_le_left _ _))
  have hp1 : p.1 = a := le_antisymm hp.1.2.1 (le_of_not_gt hpA)
  have hp2 : p.2 = a := hdiag.symm.trans hp1
  have hcont : Continuous (vCurveEps c Λ eps) := by
    rw [show vCurveEps c Λ eps = fun s => -(K * |s|^(d+2)) from funext (rrP_curveFormula hc)]
    exact (continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr (by positivity)))).neg
  obtain ⟨δ,hδ,Hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    (vCurveEps c Λ eps a - a) (sub_pos.mpr (hcurve huIn.le ha))
  let s := max ((uIn+a)/2) (a-δ/2)
  have hsIn : uIn ≤ s := le_trans (by linarith) (le_max_left _ _)
  have hsa : s < a := max_lt (by linarith) (by linarith)
  have hdist : dist s a < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsa)]
    have hsδ : a-δ/2 ≤ s := le_max_right _ _
    linarith
  have hbound := Hδ hdist
  rw [Real.dist_eq] at hbound
  have hsaRegion : (s,a) ∈ regionIEps uIn a c Λ eps := by
    exact ⟨hsIn, hsa.le, hsa.le, by linarith [(abs_lt.mp hbound).1]⟩
  exact (uniqueDiffOn_centreTriangle hsa p
    ⟨hp1 ▸ hsa.le, hdiag.le, hp2.le⟩).mono (htri hsaRegion le_rfl)

/-- Graph node RR-63-A (RR-63A-CLOSE L81–142): when two representatives
agree on the common subregion, their within-domain partial derivatives
agree there as well. -/
theorem rr63a_partialAgreement {S D E : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hSD : S ⊆ D) (hSE : S ⊆ E) (hS : UniqueDiffOn ℝ S)
    (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g E)
    (hfg : EqOn f g S) :
    EqOn (partialU D f) (partialU E g) S ∧ EqOn (partialV D f) (partialV E g) S := by
  constructor <;> intro p hp
  · rw [← (SmallB151.partial_mono hSD (hf p (hSD hp)) (hS p hp)).1,
      ← (SmallB151.partial_mono hSE (hg p (hSE hp)) (hS p hp)).1]
    exact partialU_congr hfg hp
  · rw [← (SmallB151.partial_mono hSD (hf p (hSD hp)) (hS p hp)).2,
      ← (SmallB151.partial_mono hSE (hg p (hSE hp)) (hS p hp)).2]
    exact partialV_congr hfg hp

/-- Graph node RR-63-A (RR-63A-CLOSE L81–142): all jets through the
available regularity transfer on the closed common subregion. -/
theorem rr63a_jetAgreement {S D E : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {j : ℕ}
    (hSD : S ⊆ D) (hSE : S ⊆ E) (hS : UniqueDiffOn ℝ S)
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E)
    (hf : ContDiffOn ℝ j f D) (hg : ContDiffOn ℝ j g E) (hfg : EqOn f g S) :
    EqOn (iteratedFDerivWithin ℝ j f D) (iteratedFDerivWithin ℝ j g E) S := by
  intro p hp
  rw [← iteratedFDerivWithin_subset hSD hS hD hf hp,
    ← iteratedFDerivWithin_subset hSE hS hE hg hp]
  exact iteratedFDerivWithin_congr hfg hp j

end CriticalCollapse.RrChainA
