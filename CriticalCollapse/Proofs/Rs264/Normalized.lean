module

public import CriticalCollapse.Proofs.Rs264.Cone
public import CriticalCollapse.Proofs.Rs264.Gauge

@[expose] public section
namespace CriticalCollapse.Rs264
open Set DoubleNull CentreExt GAb1

/-- Graph node GT-CT-RS: the frozen
development clauses imply precisely the source regular-centre conditions. -/
theorem gtCtRs_regularCentre {k : ℕ} {Λ R : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R d D Ω r φ) :
    HasRegularCentreOn Λ D centerLine Ω r := by
  refine ⟨fun p hp => (hd.2.2.2.2.2.2.1 p hp.1).2.mpr hp.2,?_,
    fun p hp => hd.2.2.2.2.2.2.2.1 p hp.1 hp.2⟩
  intro p hp
  have hh := hd.2.2.2.2.2.2.1 p hp.1
  exact lt_of_le_of_ne hh.1 (Ne.symm (fun hz => hp.2 (hh.2.mp hz)))

/-- Graph node GT-CT-RS: the old
development above the restart vertex, cut at any point of S1, becomes a
frozen model development of the induced datum in the actual local chart. -/
theorem gtCtRs_normalizedDevelopment {Λ R a l b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 2 Λ R d D Ω r φ) (hl : 0 < l)
    (hS : ∀ v ∈ Icc a (a+l), (a,v) ∈ D)
    (hpos : ∀ v ∈ Icc a (a+l), 0 < partialV D r (a,v))
    (hab : a < b) (hbl : b ≤ a+l) :
    let h := fun v => 2*r (a,v)
    let hi := Function.invFunOn h (Icc a (a+l))
    let E := D ∩ centreTriangle a b
    let Em := (fun p : ℝ × ℝ => (h p.1,h p.2)) '' E
    let Ωm := fun p : ℝ × ℝ => Ω (hi p.1,hi p.2) /
      (derivWithin h (Icc a (a+l)) (hi p.1) * derivWithin h (Icc a (a+l)) (hi p.2))
    let rm := fun p : ℝ × ℝ => r (hi p.1,hi p.2)
    let φm := fun p : ℝ × ℝ => φ (hi p.1,hi p.2)
    IsDevelopment 2 Λ (r (a,b)) (coneDatum r φ a l) Em Ωm rm φm := by
  dsimp only
  let h := fun v => 2*r (a,v)
  let hi := Function.invFunOn h (Icc a (a+l))
  let Q := centreTriangle a b
  let E := D ∩ Q
  let Em := (fun p : ℝ × ℝ => (h p.1,h p.2)) '' E
  let Ωm := fun p : ℝ × ℝ => Ω (hi p.1,hi p.2) /
    (derivWithin h (Icc a (a+l)) (hi p.1) * derivWithin h (Icc a (a+l)) (hi p.2))
  let rm := fun p : ℝ × ℝ => r (hi p.1,hi p.2)
  let φm := fun p : ℝ × ℝ => φ (hi p.1,hi p.2)
  change IsDevelopment 2 Λ (r (a,b)) (coneDatum r φ a l) Em Ωm rm φm
  obtain ⟨hI,hzero,_,hder,hdatum⟩ := gtCtRs_coneChart hd hl hS hpos
  change IsIncrDiffeoOn 3 h hi (Icc a (a+l)) (h '' Icc a (a+l)) at hI
  change h a = 0 at hzero
  have hat : (a,a+l) ∈ D := hS _ ⟨by linarith,le_rfl⟩
  have hT := hd.2.1 hat
  have hQT : Q ⊆ domainOfDependence R := fun p hp =>
    ⟨hT.1.trans hp.1,hp.2.1,hp.2.2.trans (hbl.trans hT.2.2)⟩
  obtain ⟨U,hU,hDU⟩ := hd.2.2.1
  have hEU : E = U ∩ Q := by
    ext p
    change (p ∈ D ∧ p ∈ Q) ↔ p ∈ U ∧ p ∈ Q
    rw [hDU]
    exact ⟨fun hp => ⟨hp.1.1,hp.2⟩,fun hp => ⟨⟨hp.1,hQT hp.2⟩,hp.2⟩⟩
  have hEQ : UniqueDiffOn ℝ E := by
    rw [hEU,inter_comm]
    exact (uniqueDiffOn_centreTriangle hab).inter hU
  have hsE := Model2.isDoubleNullSolution_mono hd.2.2.2.2.2.1
    (show E ⊆ D from inter_subset_left) hEQ
  have hcE := C3Gauge.loc4Gauge_regularCentre_restrict hd.2.2.2.2.2.1
    (gtCtRs_regularCentre hd) (show E ⊆ D from inter_subset_left) hEQ
  have hboxQ : Q ⊆ Icc a (a+l) ×ˢ Icc a (a+l) := fun p hp =>
    ⟨⟨hp.1,(hp.2.1.trans hp.2.2).trans hbl⟩,
      ⟨hp.1.trans hp.2.1,hp.2.2.trans hbl⟩⟩
  have hbox : E ⊆ Icc a (a+l) ×ˢ Icc a (a+l) := fun p hp => hboxQ hp.2
  have G : IsNullReparam 3 h hi h hi (Icc a (a+l)) (h '' Icc a (a+l))
      (Icc a (a+l)) (h '' Icc a (a+l)) E Em := ⟨hI,hI,hbox,rfl⟩
  have hr : ∀ p ∈ E, rm (h p.1,h p.2) = r p := by
    intro p hp
    change r (hi (h p.1),hi (h p.2)) = r p
    rw [hI.leftInvOn (hbox hp).1,hI.leftInvOn (hbox hp).2]
  have hφ : ∀ p ∈ E, φm (h p.1,h p.2) = φ p := by
    intro p hp
    change φ (hi (h p.1),hi (h p.2)) = φ p
    rw [hI.leftInvOn (hbox hp).1,hI.leftInvOn (hbox hp).2]
  have hΩ : ∀ p ∈ E, Ωm (h p.1,h p.2) = Ω p /
      (derivWithin h (Icc a (a+l)) p.1 * derivWithin h (Icc a (a+l)) p.2) := by
    intro p hp
    change Ω (hi (h p.1),hi (h p.2)) / _ = _
    rw [hI.leftInvOn (hbox hp).1,hI.leftInvOn (hbox hp).2]
  have hs := (isDoubleNullSolution_reparam_iff G hr hφ hΩ).mpr hsE
  have hc := diagonal_regularCentre G hr hφ hΩ hsE hcE
  have him := gtCtRs_chartTriangle hI hab hbl hzero
  have hDom : centreTriangle 0 (h b) = domainOfDependence (r (a,b)) := by
    ext p
    rfl
  have hsub : Em ⊆ domainOfDependence (r (a,b)) := by
    rw [← hDom,← him]
    exact image_mono inter_subset_right
  have hbI : b ∈ Icc a (a+l) := ⟨hab.le,hbl⟩
  have haI : a ∈ Icc a (a+l) := ⟨le_rfl,by linarith⟩
  have hbp : 0 < h b := by
    have hh := hI.strictMonoOn haI hbI hab
    linarith
  obtain ⟨V,hV,hEm⟩ := gtCtRs_chartOpen hI hab hbl hzero
    (show E ⊆ Q from inter_subset_right) ⟨U,hU,hEU⟩
  change Em = V ∩ centreTriangle 0 (h b) at hEm
  have hpast : IsPastSetIn E Q := by
    intro p hp q hq hu hv
    exact ⟨hd.2.2.2.1 p hp.1 q (hQT hq) hu hv,hq⟩
  have hpast' := (isPastSetIn_reparam_iff G hboxQ).mpr hpast
  rw [him,hDom] at hpast'
  refine ⟨by change 0 < 2*r (a,b) at hbp; linarith,hsub,
    ⟨V,hV,by rw [hEm,hDom]⟩,hpast',?_,hs,?_,?_,?_⟩
  · intro p hp
    have hpT : p ∈ domainOfDependence (r (a,b)) :=
      ⟨by rw [hp.1],by rw [hp.1]; exact hp.2.1,hp.2.2⟩
    have hpQ : p ∈ centreTriangle 0 (h b) := hDom ▸ hpT
    rw [← him] at hpQ
    obtain ⟨q,hq,he⟩ := hpQ
    have hqa : q.1 = a := hI.strictMonoOn.injOn (hboxQ hq).1 haI
      (by rw [hzero]; exact (congrArg Prod.fst he).trans hp.1)
    refine ⟨q,⟨?_,hq⟩,he⟩
    rw [show q = (a,q.2) from Prod.ext hqa rfl]
    exact hS q.2 (hboxQ hq).2
  · intro p hp
    by_cases he : p ∈ centerLine
    · exact ⟨(hc.1 p ⟨hp,he⟩).ge,⟨fun _ => he,fun _ => hc.1 p ⟨hp,he⟩⟩⟩
    · have hrp := hc.2.1 p ⟨hp,he⟩
      exact ⟨hrp.le,⟨fun hz => False.elim (hrp.ne' hz),fun hh => False.elim (he hh)⟩⟩
  · intro p hp he
    exact hc.2.2 p ⟨hp,he⟩
  · intro p hp
    have hpT : p ∈ domainOfDependence (r (a,b)) :=
      ⟨by rw [hp.1],by rw [hp.1]; exact hp.2.1,hp.2.2⟩
    have hpQ : p ∈ centreTriangle 0 (h b) := hDom ▸ hpT
    rw [← him] at hpQ
    obtain ⟨q,hq,he⟩ := hpQ
    have hqa : q.1 = a := hI.strictMonoOn.injOn (hboxQ hq).1 haI
      (by rw [hzero]; exact (congrArg Prod.fst he).trans hp.1)
    have hqE : q ∈ E := ⟨by
      rw [show q = (a,q.2) from Prod.ext hqa rfl]
      exact hS q.2 (hboxQ hq).2,hq⟩
    rw [← he]
    change rm (h q.1,h q.2) = h q.2/2 ∧
      φm (h q.1,h q.2) = coneDatum r φ a l (h q.2/2)
    rw [hr q hqE,hφ q hqE]
    refine ⟨by change r q = (2*r (a,q.2))/2; rw [show q = (a,q.2) from Prod.ext hqa rfl]; ring,?_⟩
    change φ q = coneDatum r φ a l ((2*r (a,q.2))/2)
    rw [show 2*r (a,q.2)/2 = r (a,q.2) by ring,hdatum q.2 (hboxQ hq).2]
    rw [show q = (a,q.2) from Prod.ext hqa rfl]

end CriticalCollapse.Rs264
