module

public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.MiscBGB.PhysicalSource
public import CriticalCollapse.Proofs.P52gData.StripTriangle
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed

@[expose] public section

namespace CriticalCollapse.Prio12

open Set B0 B0x287 MiscBGB CentreExt Elem LocRi191

private theorem negativeBackgroundUniqueness {Λ uIn : ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0)
    (hS : IsDoubleNullSolution 2 Λ (b0D uIn) Ω r φ)
    (hS' : IsDoubleNullSolution 2 Λ (b0D uIn) Ω' r' φ')
    (hC : HasCenterData (b0D uIn) F Ω r φ)
    (hC' : HasCenterData (b0D uIn) F Ω' r' φ') :
    ∀ p ∈ b0D uIn, Ω p = Ω' p ∧ r p = r' p ∧ φ p = φ' p := by
  intro p hp
  rcases hp.2.1.lt_or_eq with hOff | hAxis
  · let T := centreTriangle p.1 p.2
    have hT : T ⊆ b0D uIn := fun _ hq => ⟨hp.1.trans hq.1,hq.2.1,
      hq.2.2.trans_lt hp.2.2⟩
    have hUD := uniqueDiffOn_centreTriangle hOff
    have tri {O R P : ℝ × ℝ → ℝ}
        (hs : IsDoubleNullSolution 2 Λ (b0D uIn) O R P)
        (hc : HasCenterData (b0D uIn) F O R P) :
        P52gData.TriangleClass Λ p.1 p.2 F O R P := by
      have hST := Model2.isDoubleNullSolution_mono hs hT hUD
      have hLine (s : ℝ) (hs : s ∈ Icc p.1 p.2) : (s,s) ∈ T := ⟨hs.1,le_rfl,hs.2⟩
      refine ⟨hST.2.2.1,hST.2.2.2.1.of_le (by norm_num),hST.2.2.2.2.1,
        hST.2.2.2.2.2.1,hST.2.2.2.2.2.2,?_,?_,?_,?_⟩
      · intro s hs
        exact (hc.1 _ (hT (hLine s hs))).2.mpr rfl
      · intro s hsI
        rw [Model2.partialV_subset hT hUD (hLine s hsI)
          (hs.2.2.2.1.differentiableOn (by norm_num) _ (hT (hLine s hsI)))]
        exact (hc.2 _ (hT (hLine s hsI)) rfl).1
      · intro s hs
        exact (hc.2 _ (hT (hLine s hs)) rfl).2.2.2.2.1
      · intro s hs
        exact (hc.2 _ (hT (hLine s hs)) rfl).2.1
    obtain ⟨hO,hR,hP⟩ := P52gData.stripUniq_triangle hΛ hOff (tri hS hC) (tri hS' hC')
    have hpT : p ∈ T := ⟨le_rfl,hOff.le,le_rfl⟩
    exact ⟨hO hpT,hR hpT,hP hpT⟩
  · have hc := hC.2 p hp hAxis
    have hc' := hC'.2 p hp hAxis
    exact ⟨hc.2.2.2.2.1.trans hc'.2.2.2.2.1.symm,
      ((hC.1 p hp).2.mpr hAxis).trans (((hC'.1 p hp).2.mpr hAxis).symm),
      hc.2.1.trans hc'.2.1.symm⟩

/-- RR-64-A, identification of the standing B0 fields with the canonical
physical background throughout the negative domain. Centre-triangle
uniqueness identifies the glued solution in the physical chart, including
the curve and the centre. -/
theorem rr64A_standingBackgroundNegative {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 : ℝ} (hΛ : Λ < 0)
    (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0) (hV0 : 0 < V0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hS : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ)
    (hC : HasCenterData (b0D uIn) (phiCenterLog (b0c n))
      (paperLapse n Ω) (fun p => r (toUV n p)) (fun p => φ (toUV n p))) :
    ∀ p ∈ b0D uIn,
      paperLapse n Ω p = bgSourceLapse hn hΛ uIn p ∧
      r (toUV n p) = bgSourceRadius hn hΛ uIn p ∧
      φ (toUV n p) = bgSourceScalar hn hΛ uIn p := by
  obtain ⟨_,_,Og,rg,pg,hI,hII,hG,hGC,_,_⟩ := bgSource_spec hn hΛ uIn hu
  have hPaper := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV0 hS).1
  have hEq := negativeBackgroundUniqueness hΛ (gtContU_solution_two hPaper)
    (hG 2 le_rfl) hC hGC
  intro p hp
  obtain ⟨ho,hr,hp'⟩ := hEq p hp
  have hU : p.1 < 0 := hp.2.1.trans_lt hp.2.2
  rcases le_total p.2 (b0vC n Λ p.1) with hv | hv
  · have hP : p ∈ B0.regionI n Λ uIn := ⟨hp.1,hU,hp.2.1,hv⟩
    exact ⟨ho.trans (hI.1 hP),hr.trans (hI.2.1 hP),hp'.trans (hI.2.2 hP)⟩
  · have hP : p ∈ B0.regionII n Λ uIn := ⟨hp.1,hU,hv,hp.2.2⟩
    exact ⟨ho.trans (hII.1 hP),hr.trans (hII.2.1 hP),hp'.trans (hII.2.2 hP)⟩

end CriticalCollapse.Prio12
