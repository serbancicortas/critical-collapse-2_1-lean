module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripContinuationBoundary
public import CriticalCollapse.Proofs.EpsChainB.FirstStripCoveredScalar
public import CriticalCollapse.Proofs.LocRi191.Backward
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Geom NCData Elem RrChainC EpsChainB LocRi191

/-- RR-64-B1 (GT-CONT §2.9). In a covered mixed development the physical
strip and its covered part have unique within-domain derivatives.
The closure of the interior contains the covered power image,
and every covered strip point has positive radius. -/
theorem rr64b1_mixedCoveredDomains {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c eps : ℝ, 0 < eps → 3/4 ≤ (cEps c eps)^2 → (cEps c eps)^2 < 1 →
      ∀ uIn ∈ Ico (-U) 0, ∀ X : ℝ,
        let t := uEps eps
        let d := cEps c eps
        let b := 1-d^2
        let S := firstStrip c Λ uIn eps
        let P := kM uIn t X
        uIn < t → S ⊆ P →
        ∀ {a₀ : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
        (M : BackwardDevelopment 3 Λ P (dataM uIn t X) centerLine a₀ Ωd rd φd),
        let T := S ∩ M.domain
        let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
        (∀ u ∈ Icc uIn t, (u,vCurve d Λ u) ∈ M.domain ∧
          0 < M.radius (u,vCurve d Λ u) ∧
          0 < partialV M.domain M.radius (u,vCurve d Λ u)) →
        MapsTo Prod.fst M.domain (Icc uIn t) ∧
        UniqueDiffOn ℝ S ∧ UniqueDiffOn ℝ T ∧
        F '' T ⊆ closure (interior (F '' T)) ∧
        (∀ p ∈ T, 0 < M.radius p) := by
  obtain ⟨U,hU,H⟩ := firstStrip_continuationBoundary hΛ
  refine ⟨U,hU,?_⟩
  intro c eps he ha ha₁ uIn hu X t d b S P hIn hSP a₀ Ωd rd φd M T F hCurve
  have hSol : IsDoubleNullSolution 2 Λ M.domain M.lapse M.radius M.scalar := by
    obtain ⟨_,hD,hΩ,hr,hφ,hpos,hEq⟩ := M.solution
    exact ⟨by norm_num,hD,hΩ.of_le (by norm_num),hr.of_le (by norm_num),
      hφ.of_le (by norm_num),hpos,hEq⟩
  obtain ⟨hSimage,hTimage,hInterior,_,_⟩ :=
    firstStrip_coveredScalarRegularity hΛ he hIn ha ha₁ hSol M.relativeOpen hSP hCurve
  have hMap : MapsTo Prod.fst M.domain (Icc uIn t) := fun _ hp =>
    ⟨(M.sub hp).1,(M.sub hp).2.1⟩
  have hAbove := (H c eps he ha uIn hu hIn).2
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have hb : 0 < b := sub_pos.mpr ha₁
  have hUnique (D : Set (ℝ × ℝ)) (hDS : D ⊆ S) (hDiff : UniqueDiffOn ℝ (F '' D)) :
      UniqueDiffOn ℝ D := by
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    have hDneg (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 :=
      firstStrip_negativeOutgoing hΛ he hd q (hDS hq)
    have hImgNeg (q : ℝ × ℝ) (hq : q ∈ F '' D) : q.2 < 0 := by
      obtain ⟨p,hp,rfl⟩ := hq
      exact neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr (hDneg p hp)) _)
    have hInvImage : w '' (F '' D) = D := by
      rw [Set.image_image]
      have hw : EqOn (w ∘ F) id D := by
        intro q hq
        simp only [Function.comp_apply,w,F,negativePowerChart_inverse hb.ne' (hDneg q hq),Prod.eta,id_eq]
      change (w ∘ F) '' D = D
      rw [hw.image_eq,image_id]
    rw [← hInvImage]
    exact (negativePowerChart_nullReparam (inv_pos.mpr hb) hImgNeg 2).uniqueDiffOn_image
      (by norm_num) hDiff
  refine ⟨hMap,hUnique S Subset.rfl hSimage,hUnique T inter_subset_left hTimage,hInterior,?_⟩
  intro p hp
  have hpAbove : p.1 < p.2 := hAbove p hp.1
  exact M.positive p hp.2 (fun hContra => hpAbove.ne hContra)

end CriticalCollapse.RrChainD
