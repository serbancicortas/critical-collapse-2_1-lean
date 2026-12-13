module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.CorrectedStatement
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.DevelopmentMatching
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps
import CriticalCollapse.Proofs.O2Chain.CharacteristicExchange
import CriticalCollapse.Proofs.RrChainC.RadiusMonotonicity

@[expose] public section

namespace CriticalCollapse.Cond

open Set Geom B0 Elem B0x287 NCData RrChainC Ri211 RrChainB FirstStripCorrected

set_option autoImplicit false

/-- The frozen strip uses the same closed carrier as the audited existence interface. -/
theorem firstStrip_frozenCarrier (c Λ uIn ε : ℝ) (hEnd : vCurve ((1 - ε) * c) Λ (uEpsVal ε) < 0) :
    regionIIEpsS1Set c Λ uIn ε = RrChainC.firstStrip c Λ uIn ε := by
  unfold regionIIEpsS1Set RrChainC.firstStrip NCData.regionIIEps Rrx294.epsilonSeam
  simp only [Eps290.vCurveEps_eq_vCurve, cEps, uEpsVal]
  ext p
  constructor
  · intro hp
    exact ⟨⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hEnd.le⟩, hp.2.2.2⟩
  · intro hp
    exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.2⟩

/-- The union of Region I and the strip is the full mixed polygon. Its
terminal cone lies in Region I, including the final matching point. -/
theorem firstStrip_frozenMixedDomain {c Λ uIn ε : ℝ} (hΛ : Λ < 0)
    (hc : 0 < c) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hCurve : ∀ u ∈ Icc uIn (uEpsVal ε), u ≤ vCurve ((1 - ε) * c) Λ u) :
    let t := uEpsVal ε
    let X := vCurve ((1 - ε) * c) Λ t
    let I := regionIEpsSet c Λ uIn ε
    let S := regionIIEpsS1Set c Λ uIn ε
    I ∪ S = kM uIn t X ∧
      (∀ v, (t,v) ∈ I ∪ S → (t,v) ∈ I) ∧
      (∀ p ∈ I ∪ S, p.1 = p.2 → p ∈ I) := by
  intro t X I S
  have ht : t < 0 := uEps_neg he.1
  have hd : 0 < (1 - ε) * c := mul_pos (sub_pos.mpr he.2) hc
  have hOrder (u : ℝ) (hu : u ≤ t) : vCurve ((1 - ε) * c) Λ u ≤ X :=
    (O2Chain.o2Mj_curveMonotone (sq_pos_of_pos hd) hΛ).monotoneOn
      (hu.trans ht.le) ht.le hu
  have hD : I ∪ S = kM uIn t X := by
    ext p
    constructor
    · rintro (hp | hp)
      · exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans (hOrder p.1 hp.2.1)⟩
      · exact ⟨hp.1, hp.2.1, (hCurve p.1 ⟨hp.1,hp.2.1⟩).trans hp.2.2.1, hp.2.2.2⟩
    · intro hp
      rcases le_total p.2 (vCurve ((1 - ε) * c) Λ p.1) with hv | hv
      · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,hv⟩
      · exact Or.inr ⟨hp.1,hp.2.1,hv,hp.2.2.2⟩
  refine ⟨hD, ?_, ?_⟩
  · intro v hv
    rw [hD] at hv
    exact ⟨hv.1,le_rfl,hv.2.2.1,hv.2.2.2⟩
  · intro p hp heq
    rw [hD] at hp
    exact ⟨hp.1,hp.2.1,hp.2.2.1,heq ▸ hCurve p.1 ⟨hp.1,hp.2.1⟩⟩

/-- Once the Region I and strip pieces fill the ambient polygon, the
solution and prescribed centre data restrict to the frozen physical domain. -/
theorem firstStrip_frozenPhysicalData {Λ a t X : ℝ}
    {I S : Set (ℝ × ℝ)} {f : ℝ → ℝ} {O R F : ℝ × ℝ → ℝ}
    (dev : LocRi191.BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine f O R F)
    (hCover : kM a t X ⊆ dev.domain)
    (hDomain : I ∪ S = kM a t X) (hUniqueI : UniqueDiffOn ℝ I)
    (hCenterI : HasCenterData I f dev.lapse dev.radius dev.scalar)
    (hCenters : ∀ p ∈ I ∪ S, p.1 = p.2 → p ∈ I) :
    dev.domain = I ∪ S ∧
    IsDoubleNullSolution 3 Λ (I ∪ S) dev.lapse dev.radius dev.scalar ∧
    HasCenterData (I ∪ S) f dev.lapse dev.radius dev.scalar := by
  have hEq : dev.domain = I ∪ S := (Subset.antisymm dev.sub hCover).trans hDomain.symm
  have hs : IsDoubleNullSolution 3 Λ (I ∪ S) dev.lapse dev.radius dev.scalar :=
    hEq ▸ dev.solution
  refine ⟨hEq,hs,?_,?_⟩
  · intro p hp
    by_cases h : p.1 = p.2
    · exact hCenterI.1 p (hCenters p hp h)
    · have hPos := dev.positive p (hEq.symm ▸ hp) h
      exact ⟨hPos.le, iff_of_false hPos.ne' h⟩
  · intro p hp heq
    have hI := hCenters p hp heq
    have hr := Model2.partialV_subset subset_union_left hUniqueI hI
      (hs.2.2.2.1.differentiableOn (by norm_num) _ hp)
    have hφ := hs.2.2.2.2.1.differentiableOn (by norm_num) _ hp
    have hΩ := hs.2.2.1.differentiableOn (by norm_num) _ hp
    rw [← hr, ← Model2.partialU_subset subset_union_left hUniqueI hI hφ,
      ← Model2.partialV_subset subset_union_left hUniqueI hI hφ,
      ← Model2.partialU_subset subset_union_left hUniqueI hI hΩ,
      ← Model2.partialV_subset subset_union_left hUniqueI hI hΩ]
    exact hCenterI.2 p hI heq

/-- The radius wave equation propagates the terminal and centre slope
bounds to every point of the frozen physical domain. -/
theorem firstStrip_frozenPhysicalSlope {Λ a t X : ℝ} (hΛ : Λ < 0)
    {Ω r φ : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hSolution : IsDoubleNullSolution 3 Λ (kM a t X) Ω r φ)
    (hCenter : HasCenterData (kM a t X) f Ω r φ)
    (hSlope : ∀ v ∈ Icc t X, 0 < partialV (kM a t X) r (t,v)) :
    ∀ p ∈ kM a t X, 0 < partialV (kM a t X) r p := by
  rintro ⟨u,v⟩ hp
  let b := min t v
  have hb : u ≤ b := le_min hp.2.1 hp.2.2.1
  have hSeg (w : ℝ) (hw : w ∈ Icc u b) : (w,v) ∈ kM a t X :=
    ⟨hp.1.trans hw.1,hw.2.trans (min_le_left _ _),hw.2.trans (min_le_right _ _),hp.2.2.2⟩
  have hAnti := rr64bW_radiusDerivativeAntitone hSolution hΛ
    hSeg (fun w hw => (hCenter.1 _ (hSeg w hw)).1)
  have hPos : 0 < partialV (kM a t X) r (b,v) := by
    rcases le_total t v with h | h
    · rw [show b = t from min_eq_left h]
      exact hSlope v ⟨h,hp.2.2.2⟩
    · have hEq : b = v := min_eq_right h
      rw [hEq, (hCenter.2 _ (hEq ▸ hSeg b ⟨hb,le_rfl⟩) rfl).1]
      norm_num
  exact hPos.trans_le (hAnti ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hb)

end CriticalCollapse.Cond
