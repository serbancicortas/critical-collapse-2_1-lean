module

public import CriticalCollapse.Proofs.NonColl.GluedSolution

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter C3xK Gt36Q.Gluing

/-- Graph node P:non-collapsing-data-definition (L.2377, VP-8):
relative neighbourhoods preserve density of the interior of a side domain. -/
theorem nonCollapsingData_relativeDense
    {D O : Set (ℝ × ℝ)} (hD : D ⊆ closure (interior D)) (hO : IsOpen O) :
    O ∩ D ⊆ closure (interior (O ∩ D)) := by
  intro p hp
  apply mem_closure_iff.mpr
  intro W hW hpW
  obtain ⟨q,hqWO,hqD⟩ := mem_closure_iff.mp (hD hp.2)
    (W ∩ O) (hW.inter hO) ⟨hpW,hp.1⟩
  refine ⟨q,hqWO.1,?_⟩
  rw [interior_inter,hO.interior_eq]
  exact ⟨hqWO.2,hqD⟩

/-- Graph node P:non-collapsing-data-definition (L.2377, VP-8):
a closed geometric side still has nonempty interior after clipping it
by any neighbourhood of one of its points. -/
theorem nonCollapsingData_clippedInterior
    {D B : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : D ⊆ closure (interior D)) (hp : p ∈ D) (hB : B ∈ nhds p) :
    (interior (D ∩ B)).Nonempty := by
  have hpB : p ∈ interior B := mem_interior_iff_mem_nhds.mpr hB
  obtain ⟨q,hqB,hqD⟩ := mem_closure_iff.mp (hD hp)
    (interior B) isOpen_interior hpB
  rw [interior_inter]
  exact ⟨q,hqD,hqB⟩

/-- Graph node P:non-collapsing-data-definition (L.2377, BN-09):
the closed side patches needed for gluing exist inside arbitrary relative
neighbourhoods of the full cone, including its centre and terminal endpoints.
No jet or regularity matching is assumed in this geometric construction. -/
theorem nonCollapsingData_relativeClosedPatch
    {A a b v : ℝ} {OL OR : Set (ℝ × ℝ)}
    (hAa : A < a) (hab : a < b) (hv : v ∈ Icc a b)
    (hOL : IsOpen OL) (hOR : IsOpen OR) (hpO : (a,v) ∈ OL ∩ OR) :
    Nonempty (ClosedSidePatch (OL ∩ centreLeftPiece A a b)
      (OR ∩ CentreExt.centreTriangle a b) a b (a,v)) := by
  obtain ⟨G⟩ := bn09_triangular_geometry hAa hab
  have hpc : (a,v) ∈ centreLeftPiece A a b ∩ CentreExt.centreTriangle a b := by
    rw [G.outgoing.interface]
    exact ⟨rfl,hv⟩
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp (hOL.inter hOR) (a,v) hpO
  let δ := ρ/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let B := Icc (a-δ) (a+δ) ×ˢ Icc (v-δ) (v+δ)
  have hB : B ∈ nhds (a,v) := prod_mem_nhds
    (Icc_mem_nhds (by linarith) (by linarith))
    (Icc_mem_nhds (by linarith) (by linarith))
  have hBO : B ⊆ OL ∩ OR := by
    intro q hq
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    have hu : |q.1-a| ≤ δ := abs_le.mpr ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩
    have hw : |q.2-v| ≤ δ := abs_le.mpr ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩
    exact max_lt (hu.trans_lt (by dsimp [δ]; linarith))
      (hw.trans_lt (by dsimp [δ]; linarith))
  have hBC : IsClosed B := isClosed_Icc.prod isClosed_Icc
  have hBV : Convex ℝ B := (convex_Icc _ _).prod (convex_Icc _ _)
  have hBL : IsClosed (centreLeftPiece A a b) :=
    (gt20_centreLeft_geometry hAa hab).1
  have hBR : IsClosed (CentreExt.centreTriangle a b) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  let lo := max a (v-δ)
  let hi := min b (v+δ)
  have hlohi : lo < hi := by
    apply max_lt
    · exact lt_min hab (by linarith [hv.1])
    · exact lt_min (by linarith [hv.2]) (by linarith)
  have hinterface : (centreLeftPiece A a b ∩ B) ∩
      (CentreExt.centreTriangle a b ∩ B) =
      {q : ℝ × ℝ | q.1 = a ∧ q.2 ∈ Icc lo hi} := by
    ext q
    constructor
    · intro hq
      have hh : q ∈ centreLeftPiece A a b ∩ CentreExt.centreTriangle a b :=
        ⟨hq.1.1,hq.2.1⟩
      rw [G.outgoing.interface] at hh
      exact ⟨hh.1,max_le hh.2.1 hq.1.2.2.1,le_min hh.2.2 hq.1.2.2.2⟩
    · rintro ⟨hu,hw⟩
      have hwab : q.2 ∈ Icc a b :=
        ⟨(le_max_left _ _).trans hw.1,hw.2.trans (min_le_left _ _)⟩
      have hh : q ∈ centreLeftPiece A a b ∩ CentreExt.centreTriangle a b := by
        rw [G.outgoing.interface]
        exact ⟨hu,hwab⟩
      have hqB : q ∈ B := ⟨⟨by rw [hu]; linarith,by rw [hu]; linarith⟩,
        (le_max_right _ _).trans hw.1,hw.2.trans (min_le_right _ _)⟩
      exact ⟨⟨hh.1,hqB⟩,hh.2,hqB⟩
  have hpB : (a,v) ∈ B := mem_of_mem_nhds hB
  refine ⟨⟨centreLeftPiece A a b ∩ B,CentreExt.centreTriangle a b ∩ B,
    lo,hi,hlohi,hBL.inter hBC,hBR.inter hBC,
    (gt20_centreLeft_geometry hAa hab).2.2.2.1.inter hBV,
    (CentreExt.convex_centreTriangle a b).inter hBV,
    nonCollapsingData_clippedInterior G.denseL hpc.1 hB,
    nonCollapsingData_clippedInterior G.denseR hpc.2 hB,
    (fun q hq => ⟨(hBO hq.2).1,hq.1⟩),
    (fun q hq => ⟨(hBO hq.2).2,hq.1⟩),hinterface,?_,Or.inl ⟨hpc.1,hpB⟩,?_⟩⟩
  · intro w hw
    exact ⟨(le_max_left _ _).trans hw.1,hw.2.trans (min_le_left _ _)⟩
  · apply Filter.mem_of_superset (inter_mem_nhdsWithin
      ((OL ∩ centreLeftPiece A a b) ∪ (OR ∩ CentreExt.centreTriangle a b)) hB)
    rintro q ⟨hqD,hqB⟩
    rcases hqD with hqL | hqR
    · exact Or.inl ⟨hqL.2,hqB⟩
    · exact Or.inr ⟨hqR.2,hqB⟩

/-- Graph node P:non-collapsing-data-definition (L.2377, BN-09):
off-centre rectangular gluing patches fit inside any two open
neighbourhoods of an interior point of the outgoing cone. -/
theorem nonCollapsingData_relativeRectPatch
    {A a b v : ℝ} {OL OR : Set (ℝ × ℝ)}
    (hAa : A < a) (hv : v ∈ Ioo a b)
    (hOL : IsOpen OL) (hOR : IsOpen OR) (hpO : (a,v) ∈ OL ∩ OR) :
    Nonempty (OutgoingRectPatch (OL ∩ centreLeftPiece A a b)
      (OR ∩ CentreExt.centreTriangle a b) a v) := by
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp (hOL.inter hOR) (a,v) hpO
  let δ := min (min (a-A) (min (v-a) (b-v))) ρ / 4
  have hd : 0 < δ := div_pos (lt_min
    (lt_min (sub_pos.mpr hAa) (lt_min (sub_pos.mpr hv.1) (sub_pos.mpr hv.2)))
    hρ) (by norm_num)
  have hmin := min_le_left (min (a-A) (min (v-a) (b-v))) ρ
  have hmA := min_le_left (a-A) (min (v-a) (b-v))
  have hmv := (min_le_right (a-A) (min (v-a) (b-v))).trans (min_le_left _ _)
  have hmb := (min_le_right (a-A) (min (v-a) (b-v))).trans (min_le_right _ _)
  have hdA : δ < a-A := by dsimp [δ]; linarith
  have hdv : 2*δ < v-a := by dsimp [δ]; linarith [hv.1]
  have hdb : δ < b-v := by dsimp [δ]; linarith [hv.2]
  have hdρ : δ < ρ := by dsimp [δ]; linarith [min_le_right (min (a-A) (min (v-a) (b-v))) ρ]
  let IL := Icc (a-δ) a
  let IR := Icc a (a+δ)
  let J := Ioo (v-δ) (v+δ)
  have hbox : Icc (a-δ) (a+δ) ×ˢ J ⊆ OL ∩ OR := by
    intro q hq
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    have hu : |q.1-a| ≤ δ := abs_le.mpr ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩
    have hw : |q.2-v| < δ := abs_lt.mpr ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩
    exact max_lt (hu.trans_lt hdρ) (hw.trans hdρ)
  have subL : IL ×ˢ J ⊆ OL ∩ centreLeftPiece A a b := by
    intro p hp
    refine ⟨(hbox ⟨⟨hp.1.1,by dsimp [IL] at hp; linarith [hp.1.2]⟩,hp.2⟩).1,?_⟩
    exact ⟨⟨by dsimp [IL] at hp; linarith [hp.1.1],
      by dsimp [IL,J] at hp; linarith [hp.1.2,hp.2.1],
      by dsimp [J] at hp; linarith [hp.2.2]⟩,hp.1.2⟩
  have subR : IR ×ˢ J ⊆ OR ∩ CentreExt.centreTriangle a b := by
    intro p hp
    refine ⟨(hbox ⟨⟨by dsimp [IR] at hp; linarith [hp.1.1],hp.1.2⟩,hp.2⟩).2,?_⟩
    exact ⟨hp.1.1,by dsimp [IR,J] at hp; linarith [hp.1.2,hp.2.1],
      by dsimp [J] at hp; linarith [hp.2.2]⟩
  refine ⟨⟨IL,IR,J,ordConnected_Icc,ordConnected_Icc,ordConnected_Ioo,?_,?_,?_,?_,?_,?_,subL,subR,?_,?_⟩⟩
  · exact ⟨a-δ,⟨le_rfl,by linarith⟩,a,⟨by linarith,le_rfl⟩,by linarith⟩
  · exact ⟨a,⟨le_rfl,by linarith⟩,a+δ,⟨by linarith,le_rfl⟩,by linarith⟩
  · exact ⟨v,⟨by linarith,by linarith⟩,v+δ/2,⟨by linarith,by linarith⟩,by linarith⟩
  · exact ⟨by linarith,le_rfl⟩
  · exact ⟨le_rfl,by linarith⟩
  · exact Ioo_mem_nhds (by linarith) (by linarith)
  · intro p hp; dsimp [IL,J] at hp; linarith [hp.1.2,hp.2.1]
  · intro p hp; dsimp [IR,J] at hp; linarith [hp.1.2,hp.2.1]

end CriticalCollapse.NonColl
