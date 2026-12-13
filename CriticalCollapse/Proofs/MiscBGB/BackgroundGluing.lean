module

public import CriticalCollapse.Proofs.MiscBGB.U9SelectedSource
public import CriticalCollapse.Proofs.MiscBGB.CurveInclusion
public import CriticalCollapse.Proofs.MiscBGB.SourceRegion
public import CriticalCollapse.Proofs.B0in286.B0In31

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Elem Ri211 Ria279
open scoped ContDiff

/-- BRANCH-ZERO L393-398 and STRIP-UNIQ section 2.3(d): the background
field in the centre-normalized raw chart is the Region I field below
the matching curve and the Region II field on the other side. -/
noncomputable def sourceGluedField (n : ℕ) (Lambda uIn : ℝ)
    (fI fII : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := by
  classical
  exact (B0.regionI n Lambda uIn).piecewise fI fII

/-- BG-STRIP source identification (STRIP-UNIQ section 2.3(d)):
the literal source pasting agrees with the physical gluing export on
the enlarged region; the equality is proved from the two restrictions. -/
theorem sourceGluedField_eqOn {n : ℕ} (hn : 4 ≤ n) {Lambda uIn : ℝ}
    (hLambda : Lambda < 0) {f fI fII : ℝ × ℝ → ℝ}
    (hI : EqOn f fI (B0.regionI n Lambda uIn))
    (hII : EqOn f fII (B0.regionII n Lambda uIn)) :
    EqOn (sourceGluedField n Lambda uIn fI fII) f
      (regionK (b0c n ^ 2)
        ((4 : ℝ) ^ (zC (b0c n) - 1) * |Lambda| ^ (1 / b0c n ^ 2)) uIn) := by
  classical
  have hc : 0 < b0c n ^ 2 := sq_pos_of_pos (b0Par_c_pos n hn)
  have hK : 0 < (4 : ℝ) ^ (zC (b0c n) - 1) * |Lambda| ^ (1 / b0c n ^ 2) := by
    have hL := abs_pos.mpr hLambda.ne
    positivity
  have hRI := B0in286.b0RegionI_eq_regionI hn Lambda uIn
  have hRII : B0.regionII n Lambda uIn = regionII (b0c n) Lambda uIn := by
    have he : 1 + alphaC (b0c n) / b0c n ^ 2 = b0c n ^ 2 + 2 := by
      rw [alphaC, mul_div_cancel_left₀ _ hc.ne']
      ring
    ext p
    simp only [B0.regionII, regionII, b0vC, b0K, he, neg_mul]
    rfl
  intro p hp
  have hpUnion := bgStrip_subset_sourceUnion (Lambda := Lambda) hc hK hp
  by_cases hmem : p ∈ B0.regionI n Lambda uIn
  · simp only [sourceGluedField, piecewise_eq_of_mem _ _ _ hmem]
    exact (hI hmem).symm
  · have hpII : p ∈ B0.regionII n Lambda uIn := by
      rw [hRII]
      rcases hpUnion with hpI | hpII
      · exact False.elim (hmem (hRI.symm ▸ hpI))
      · exact hpII
    simp only [sourceGluedField, piecewise_eq_of_notMem _ _ _ hmem]
    exact (hII hpII).symm

/-- Graph node BG-STRIP (STRIP-UNIQ section 2.3(a)-(e)):
the COMPLETE physical B0-SOL gluing conclusion identifies the source
background with every Prop. 3.1 representative on the enlarged region,
at all admissible C-epsilon points, and on the original region. The
named predecessor retains both source restrictions, all-order solution
regularity, centre and mass data, and ALL matching jets. It is exactly
the full conclusion of the audited physical gluing producer, repeated
for the source family. No Region II parent is an input. -/
theorem bgStrip_of_graph_gluing {n : ℕ} (hn : 4 ≤ n)
    {Lambda UB0 : ℝ} (hLambda : Lambda < 0) (hUB0 : 0 < UB0)
    {OmegaI rI phiI OmegaII rII phiII : ℝ → ℝ × ℝ → ℝ}
    (hB0SolGlue : ∀ uIn ∈ Ico (-UB0) 0,
      ∃ Omega r phi : ℝ × ℝ → ℝ,
        (EqOn Omega (OmegaI uIn) (B0.regionI n Lambda uIn) ∧
          EqOn r (rI uIn) (B0.regionI n Lambda uIn) ∧
          EqOn phi (phiI uIn) (B0.regionI n Lambda uIn)) ∧
        (EqOn Omega (OmegaII uIn) (B0.regionII n Lambda uIn) ∧
          EqOn r (rII uIn) (B0.regionII n Lambda uIn) ∧
          EqOn phi (phiII uIn) (B0.regionII n Lambda uIn)) ∧
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Lambda (B0.b0D uIn) Omega r phi) ∧
        HasCenterData (B0.b0D uIn) (phiCenterLog (b0c n)) Omega r phi ∧
        (∀ u ∈ Ico uIn 0,
          r (u,u) = 0 ∧ partialU (B0.b0D uIn) r (u,u) = -(1/2) ∧
          hawkingMass Lambda (B0.b0D uIn) Omega r (u,u) = 0) ∧
        (let X1 : Fin 3 → ℝ × ℝ → ℝ := ![phiI uIn, fun p => Real.log (OmegaI uIn p), rI uIn]
         let X2 : Fin 3 → ℝ × ℝ → ℝ := ![phiII uIn, fun p => Real.log (OmegaII uIn p), rII uIn]
         ∀ i, ∀ u ∈ Ico uIn 0, ∀ j : ℕ,
           iteratedFDerivWithin ℝ j (X1 i) (B0.regionI n Lambda uIn) (u,b0vC n Lambda u) =
             iteratedFDerivWithin ℝ j (X2 i) (B0.regionII n Lambda uIn) (u,b0vC n Lambda u))) :
    ∃ UBG > 0, UBG ≤ 1 ∧ UBG ≤ UB0 ∧ UBG ≤ u9SourceCutoff hn hLambda ∧
      UBG ≤ ((4 : ℝ) ^ (zC (b0c n) - 1) * |Lambda| ^ (1 / b0c n ^ 2)) ^
        (-(1 / (b0c n ^ 2 + 1))) ∧
    ∃ epsBG > 0, epsBG ≤ 1 / 16 ∧
      ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ UBG →
      ∀ OmegaX rX phiX : ℝ × ℝ → ℝ,
      let c := b0c n
      let D := regionK (c ^ 2) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2)) uIn
      let RI := regionK (c ^ 2) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2)) uIn
      let Ob := sourceGluedField n Lambda uIn (OmegaI uIn) (OmegaII uIn)
      let rb := sourceGluedField n Lambda uIn (rI uIn) (rII uIn)
      let phib := sourceGluedField n Lambda uIn (phiI uIn) (phiII uIn)
      IsDoubleNullSolution 2 Lambda D OmegaX rX phiX →
      HasCenterData D (phiCenterLog c) OmegaX rX phiX →
      EqOn OmegaX Ob D ∧ EqOn rX rb D ∧ EqOn phiX phib D ∧
      (∀ eps u : ℝ, 0 < eps → eps ≤ epsBG → u ∈ Icc uIn (Elem.uEps eps) →
        OmegaX (u, NCData.vCurveEps c Lambda eps u) = Ob (u, NCData.vCurveEps c Lambda eps u) ∧
        rX (u, NCData.vCurveEps c Lambda eps u) = rb (u, NCData.vCurveEps c Lambda eps u) ∧
        phiX (u, NCData.vCurveEps c Lambda eps u) = phib (u, NCData.vCurveEps c Lambda eps u)) ∧
      RI ⊆ D ∧ EqOn OmegaX Ob RI ∧ EqOn rX rb RI ∧ EqOn phiX phib RI := by
  obtain ⟨UC, hUC, hUC1, epsBG, hepsBG, heps16, hCurve⟩ :=
    bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hLambda
  let K := (4 : ℝ) ^ (zC (b0c n) - 1) * |Lambda| ^ (1 / b0c n ^ 2)
  have hK : 0 < K := by
    have hL := abs_pos.mpr hLambda.ne
    dsimp only [K]
    positivity
  let cap := K ^ (-(1 / (b0c n ^ 2 + 1)))
  have hcap : 0 < cap := Real.rpow_pos_of_pos hK _
  let UBG := min UB0 (min (u9SourceCutoff hn hLambda) (min UC cap))
  have hU : 0 < UBG := lt_min hUB0 (lt_min (u9SourceCutoff_spec hn hLambda).1 (lt_min hUC hcap))
  have hUB : UBG ≤ UB0 := min_le_left _ _
  have hUS : UBG ≤ u9SourceCutoff hn hLambda := (min_le_right _ _).trans (min_le_left _ _)
  have hUCut : UBG ≤ UC := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUCap : UBG ≤ cap := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨UBG, hU, hUCut.trans hUC1, hUB, hUS, hUCap, epsBG, hepsBG, heps16, ?_⟩
  intro uIn huIn hcut OmegaX rX phiX c D RI Ob rb phib hX hdX
  obtain ⟨Omega, r, phi, hI, hII, hsol, hdata, _, _⟩ :=
    hB0SolGlue uIn ⟨by have hh := hcut.trans hUB; rw [abs_of_neg huIn] at hh; linarith, huIn⟩
  have hsub : D ⊆ B0.b0D uIn := by
    intro p hp
    have hv : p.2 < 0 := hp.2.2.2.trans_lt
      (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
    exact ⟨hp.1, hp.2.2.1, hv⟩
  have hsD := Model2.isDoubleNullSolution_mono (hsol 2 le_rfl) hsub hX.2.1
  have hdD := R1fu287.hasCenterData_mono (hsol 2 le_rfl) hdata hsub hX.2.1
  have hpar := u9Source_parameter (Lambda := Lambda) hn (b0Par_c_sq n hn)
  have hscut := hcut.trans hUS
  have hsrc := u9Source_spec hn hLambda hpar huIn hscut
  obtain ⟨hOX, hrX, hpX⟩ := hsrc.2.2.2.2.2 OmegaX rX phiX hX hdX
  obtain ⟨hOG, hrG, hpG⟩ := hsrc.2.2.2.2.2 Omega r phi hsD hdD
  have eO := sourceGluedField_eqOn hn hLambda hI.1 hII.1
  have er := sourceGluedField_eqOn hn hLambda hI.2.1 hII.2.1
  have ep := sourceGluedField_eqOn hn hLambda hI.2.2 hII.2.2
  have hO : EqOn OmegaX Ob D := fun p hp => (hOX hp).symm.trans ((hOG hp).trans (eO hp).symm)
  have hr : EqOn rX rb D := fun p hp => (hrX hp).symm.trans ((hrG hp).trans (er hp).symm)
  have hf : EqOn phiX phib D := fun p hp => (hpX hp).symm.trans ((hpG hp).trans (ep hp).symm)
  have horig : RI ⊆ D := u9Bg_original_subset hLambda
  refine ⟨hO, hr, hf, ?_, horig, hO.mono horig, hr.mono horig, hf.mono horig⟩
  intro eps u he hecut hu
  have hp := hCurve eps uIn u he hecut (hcut.trans hUCut) hu
  exact ⟨hO hp, hr hp, hf hp⟩

end CriticalCollapse.MiscBGB
