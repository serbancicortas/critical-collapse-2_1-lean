module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.CorrectedSetup
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.AttainedInterior
public import CriticalCollapse.Proofs.Prio10.StandingBackgroundSlopes

@[expose] public section

namespace CriticalCollapse.Cond
open Set B0 B0x287 LocRi191 Geom DoubleNull

/-- Geometry for identifying the two prescribed solutions in their frozen coordinates.
Both the shape and the nonzero seam Jacobian hold before the solutions are chosen. -/
theorem exteriorPrescribed_overlapGeometry (n : ℕ) (hn : 4 ≤ n) {c Λ Cbg : ℝ}
    (hc : 0 < c) (hcn : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0) (hC : 0 < Cbg) :
    ∃ U > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ O r φ OV rV φV : ℝ × ℝ → ℝ,
    IsSection3to5Background n c Λ a V₀ Cbg O r φ OV rV φV →
    let P := (fun p : ℝ × ℝ => (p.1,coordV n p.2)) ''
      (CriticalCollapse.regionI c Λ a ∪ CriticalCollapse.regionII c Λ a) ∪ regionExt a V₀
    let R := fun p : ℝ × ℝ => if p.2 < 0 then r (p.1,-|p.2|^(2*(n:ℝ))) else rV p
    let L := fun p : ℝ × ℝ => if p.2 < 0 then 2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1) *
      O (p.1,-|p.2|^(2*(n:ℝ))) else OV p
    ∃ e > 0, ∀ ε ∈ Ioo 0 e,
      let b := uEpsVal ε
      let s := vCurve ((1-ε)*c) Λ b
      let S := coordV n s
      let T := CriticalCollapse.tildeVMap P c b ε L R
      let D := CriticalCollapse.regionIEpsSet c Λ a ε ∪ CriticalCollapse.regionIIEpsS1Set c Λ a ε
      let N := (fun p : ℝ × ℝ => (p.1,T p.2)) '' {p | a ≤ p.1 ∧ p.1 ≤ b ∧ S ≤ p.2 ∧ p.2 ≤ 0}
      b < s ∧ S < 0 ∧ D = kM a b s ∧ T S < 0 ∧ 0 < deriv T S ∧
        T '' Icc S 0 = Icc (T S) 0 ∧ N = Icc a b ×ˢ Icc (T S) 0 := by
  obtain ⟨UC,hUC,setup⟩ := exteriorCorrectedSetup n hn c hc hcn hΛ hC
  obtain ⟨US,hUS,seam⟩ := exteriorCorrectedSeam_in_fullCone n hn hc hΛ
  let H := NCData.curveCoeffEps c Λ 0 ^ (-(1/(c^2+1)))
  have hH : 0 < H := Real.rpow_pos_of_pos (RrChainA.rrP_curveCoefficient_pos hΛ) _
  refine ⟨min UC (min US (H/2)),lt_min hUC (lt_min hUS (half_pos hH)),?_⟩
  intro a ha V₀ hV O r φ OV rV φV hBg P R L
  obtain ⟨hFull,sol,_,_,_,_,slope,_,_,eC,heC,chart⟩ := setup a
    ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩ V₀ hV O r φ OV rV φV hBg
  obtain ⟨eS,heS,labels⟩ := seam a ⟨(neg_le_neg (min_le_of_right_le (min_le_left _ _))).trans ha.1,ha.2⟩
  have hSmall : |a| < H := by
    rw [abs_of_neg ha.2]
    have h := neg_le.mp ha.1
    linarith only [h.trans (min_le_of_right_le (min_le_right US (H/2))),hH]
  obtain ⟨eF,heF,order⟩ := NCData.exists_smallEps_orderCutoff hΛ hc.ne' hSmall
  refine ⟨min eC (min eS eF),lt_min heC (lt_min heS heF),?_⟩
  intro ε hε b s S T D N
  obtain ⟨hb,hS,_⟩ := labels ε ⟨hε.1,hε.2.trans_le (min_le_of_right_le (min_le_left _ _))⟩
  obtain ⟨_,hj,_,_⟩ := chart ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hce,hF⟩ := order ε hε.1 (hε.2.trans_le (min_le_of_right_le (min_le_right _ _)))
  have hCurve (u : ℝ) (hu : u ∈ Icc a b) :
      u < vCurve ((1-ε)*c) Λ u ∧ vCurve ((1-ε)*c) Λ u ≤ s := by
    have hfloor := NCData.vCurveEps_gt_u_onInterval hΛ hce ha.2 hb.2 hF u hu
    have hceil := (RrChainC.rr64bW_curveStrictMono hΛ hce).monotoneOn
      (hu.2.trans hb.2.le) hb.2.le hu.2
    simpa only [s,Eps290.vCurveEps_eq_vCurve,NCData.cEps] using And.intro hfloor hceil
  change P = b0P n a V₀ at hFull
  change IsDoubleNullSolution 3 Λ P L R _ at sol
  change ∀ p ∈ P, 0 < partialV P R p at slope
  have hm := exteriorTildeVMap_domain (c := c) (ε := ε) ⟨hb.1.le,hb.2⟩ hS.2 hV hS.1.le
    (hFull ▸ sol) (hFull ▸ slope)
  rw [← hFull] at hm
  obtain ⟨h0,hT,_,dif,_⟩ := hm
  change IsIncrDiffeoOn 4 T _ (Icc S V₀) _ at dif
  have hSub : Icc S 0 ⊆ Icc S V₀ := Icc_subset_Icc_right hV.le
  have hImg : T '' Icc S 0 = Icc (T S) 0 := by
    rw [(dif.contDiffOn.continuousOn.mono hSub).image_Icc_of_monotoneOn hS.2.le
      (dif.strictMonoOn.monotoneOn.mono hSub),show T 0 = 0 from h0]
  refine ⟨(hCurve b ⟨hb.1.le,le_rfl⟩).1,hS.2,exteriorFirstDomain_eq
    (fun u hu => ⟨(hCurve u hu).1.le,(hCurve u hu).2⟩),hT,hj,hImg,?_⟩
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨hz.1,hz.2.1⟩,hImg ▸ mem_image_of_mem T hz.2.2⟩
  · intro hp
    obtain ⟨v,hv,he⟩ := (hImg.symm ▸ hp.2 : p.2 ∈ T '' Icc S 0)
    exact ⟨(p.1,v),⟨hp.1.1,hp.1.2,hv⟩,Prod.ext rfl he⟩

end CriticalCollapse.Cond
