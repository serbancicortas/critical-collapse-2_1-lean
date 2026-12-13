module

public import CriticalCollapse.Proofs.RrChainD.BootstrapReferenceContinuation
public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set Geom Gcc258 LocRi191

/-- STRIP2-G/J source construction (GT-CONT §2.9, known part P₂).
A complete same-data first-strip development in the truncated mixed
chart supplies coverage and field identification below the seam in
the full maximal development. The proof restricts the full solution
only on its existing domain, applies mixed uniqueness there and
derives the continuation bounds from the compact truncated solution. -/
theorem strip2GJ_knownPart_fromTruncated {Λ uIn t X seam η : ℝ}
    {a : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ht : t < seam) (hX : seam ≤ X)
    (hdata : MixedData 3 Λ uIn t X η a XL Ω r φ)
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2))
    (hd : IsMaximalBackwardDevelopment d)
    (s : BackwardDevelopment 3 Λ (kM uIn t seam) (dataM uIn t seam)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2))
    (hs : kM uIn t seam ⊆ s.domain) :
    (kM uIn t X ∩ {p : ℝ × ℝ | p.2 ≤ seam}) ⊆ d.domain ∧
      ∀ p ∈ kM uIn t seam,
        d.lapse p = s.lapse p ∧ d.radius p = s.radius p ∧ d.scalar p = s.scalar p := by
  let P := kM uIn t seam
  let D := d.domain ∩ P
  have hPK : P ⊆ kM uIn t X := fun p hp =>
    ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hX⟩
  have hP : IsBPast (kM uIn t X) P :=
    ⟨hPK,fun p hp q hq hqp =>
      ⟨hq.1,hq.2.1,hq.2.2.1,hqp.2.trans hp.2.2.2⟩⟩
  obtain ⟨O,hO,hEq⟩ := d.relativeOpen
  have hD : D = O ∩ P := by
    ext p
    constructor
    · rintro ⟨hp,hpP⟩
      exact ⟨(hEq ▸ hp).1,hpP⟩
    · intro hp
      exact ⟨hEq.symm ▸ ⟨hp.1,hPK hp.2⟩,hp.2⟩
  have hUD : UniqueDiffOn ℝ D := by
    rw [hD,inter_comm]
    exact (gtContU_uniqueDiff_kM hdata.u_lt ht).inter hO
  have hA : dataM uIn t seam ⊆ dataM uIn t X := by
    intro p hp
    rcases hp with hc | ho
    · exact Or.inl hc
    · exact Or.inr ⟨ho.1,ho.2.1,ho.2.2.trans hX⟩
  have hAP : dataM uIn t seam ⊆ P := by
    intro p hp
    rcases hp with ⟨he,hu,ht'⟩ | ⟨he,hlo,hhi⟩
    · exact ⟨hu,ht',he.le,he.ge.trans (ht'.trans ht.le)⟩
    · change p.1 = t at he
      exact ⟨he.symm ▸ hdata.u_lt.le,he.le,he ▸ hlo,hhi⟩
  let e : BackwardDevelopment 3 Λ P (dataM uIn t seam)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2) :=
    { domain := D
      lapse := d.lapse
      radius := d.radius
      scalar := d.scalar
      sub := inter_subset_right
      relativeOpen := ⟨O,hO,hD⟩
      past := ⟨inter_subset_right,fun p hp q hq hqp =>
        ⟨d.past.2 p hp.1 q (hPK hq) hqp,hq⟩⟩
      contains := fun p hp => ⟨d.contains (hA hp),hAP hp⟩
      solution := Model2.isDoubleNullSolution_mono d.solution inter_subset_left hUD
      data := ⟨d.data.1.mono hA,d.data.2.1.mono hA,d.data.2.2.mono hA⟩
      positive := fun p hp => d.positive p hp.1
      centre := fun p hp => by
        have hr := (d.centre p ⟨hp.1.1,hp.2⟩)
        rw [Model2.partialV_subset inter_subset_left hUD hp.1
          (d.solution.2.2.2.1.differentiableOn (by norm_num) p hp.1.1)]
        exact hr }
  have hMatch (p : ℝ × ℝ) (hp : p ∈ D) :
      d.lapse p = s.lapse p ∧ d.radius p = s.radius p ∧ d.scalar p = s.scalar p := by
    have h := gtContU_mixed_overlap hΛ e s
    have hm : p ∈ e.domain ∩ s.domain := ⟨hp,hs hp.2⟩
    exact ⟨h.1 hm,h.2.1 hm,h.2.2 hm⟩
  obtain ⟨c,hc,M,hbounds⟩ := RrChainC.strip2B_mixedKnownBounds s
    (isCompact_kM uIn t seam) ⟨(t,t),hdata.u_lt.le,le_rfl,le_rfl,ht.le⟩
    ⟨Subset.rfl,fun _ _ _ hq _ => hq⟩ hs
  obtain ⟨_,_,_,hContinue⟩ := Rm267.gtContM hΛ hdata d hd
  have hCov : P ⊆ d.domain := by
    apply hContinue P c M (isCompact_kM uIn t seam) hP hc
    intro p hp
    have hSame := hMatch p hp.1
    rw [hSame.1,hSame.2.1]
    exact hbounds p hp.1.2
  exact ⟨fun p hp => hCov ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hp.2⟩,
    fun p hp => hMatch p ⟨hCov hp,hp⟩⟩

/-- STRIP2-G/J source construction (GT-CONT §2.9, P₂). A solution
on the original-coordinate truncated domain realizes the full
mixed data once its radius and scalar agree on the cone. The lapse
trace is forced by the outgoing Raychaudhuri equation and centre
normalization. Apply compact continuation in the larger ambient chart
to transfer coverage and identify the incoming traces. -/
theorem strip2GJ_knownPart_fromSourceFields {Λ uIn t X seam η : ℝ}
    {a : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ O R F : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ht : t < seam) (hX : seam ≤ X)
    (hdata : MixedData 3 Λ uIn t X η a XL Ω r φ)
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2))
    (hd : IsMaximalBackwardDevelopment d)
    (hSol : IsDoubleNullSolution 3 Λ (kM uIn t seam) O R F)
    (hCentre : HasCenterData (kM uIn t seam) a O R F)
    (hOut : ∀ v ∈ Icc t seam, R (t,v) = (XL v).1 ∧ F (t,v) = (XL v).2.2)
    (hSlope : ∀ v ∈ Icc t seam, 0 < partialV (kM uIn t seam) R (t,v)) :
    (kM uIn t X ∩ {p : ℝ × ℝ | p.2 ≤ seam}) ⊆ d.domain ∧
      ∀ p ∈ kM uIn t seam,
        d.lapse p = O p ∧ d.radius p = R p ∧ d.scalar p = F p := by
  let P := kM uIn t seam
  have hCone (v : ℝ) (hv : v ∈ Icc t seam) : (t,v) ∈ P :=
    ⟨hdata.u_lt.le,le_rfl,hv.1,hv.2⟩
  have hOutD (v : ℝ) (hv : v ∈ Icc t seam) : (t,v) ∈ dataM uIn t X :=
    Or.inr ⟨rfl,hv.1,hv.2.trans hX⟩
  have hLapse (v : ℝ) (hv : v ∈ Icc t seam) : O (t,v) = Real.exp (XL v).2.1 := by
    have hAt : t ∈ Icc t seam := ⟨le_rfl,ht.le⟩
    have hBase : d.lapse (t,t) = O (t,t) :=
      ((d.centre (t,t) ⟨d.contains (hOutD t hAt),rfl⟩).2.2.1).trans
        ((hCentre.2 (t,t) (hCone t hAt) rfl).2.2.2.2.1).symm
    have hRef (w : ℝ) (hw : w ∈ Icc t seam) :
        d.radius (t,w) = (XL w).1 ∧ d.scalar (t,w) = (XL w).2.2 := by
      simpa only [mixedDatum,ite_true] using
        And.intro (d.data.2.1 (hOutD w hw)) (d.data.2.2 (hOutD w hw))
    have h := strip2G_outgoingLapse_unique ht d.solution hSol
      (fun w hw => d.contains (hOutD w hw)) hCone
      (fun w hw => (hRef w hw).1.trans (hOut w hw).1.symm)
      (fun w hw => (hRef w hw).2.trans (hOut w hw).2.symm) hSlope hBase v hv
    exact h.symm.trans (by simpa only [mixedDatum,ite_true] using d.data.1 (hOutD v hv))
  have hAP (p : ℝ × ℝ) (hp : p ∈ dataM uIn t seam) : p ∈ P := by
    rcases hp with ⟨he,hu,ht'⟩ | ⟨he,hlo,hhi⟩
    · exact ⟨hu,ht',he.le,he.ge.trans (ht'.trans ht.le)⟩
    · change p.1 = t at he
      exact ⟨he.symm ▸ hdata.u_lt.le,he.le,he ▸ hlo,hhi⟩
  have hCentreFields (p : ℝ × ℝ) (hp : p ∈ P) (hpC : p ∈ centerLine) :
      R p = 0 ∧ partialV P R p = 1/2 ∧ O p = 1 ∧ F p = a p.1 := by
    have hc := hCentre.2 p hp hpC
    exact ⟨(hCentre.1 p hp).2.mpr hpC,hc.1,hc.2.2.2.2.1,hc.2.1⟩
  have hOutgoingData (p : ℝ × ℝ) (hp : p ∈ dataM uIn t seam) :
      O p = Real.exp (mixedDatum t a XL p).2.1 ∧
        R p = (mixedDatum t a XL p).1 ∧ F p = (mixedDatum t a XL p).2.2 := by
    by_cases he : p.1 = t
    · have hpP := hAP p hp
      have hv : p.2 ∈ Icc t seam := ⟨he ▸ hpP.2.2.1,hpP.2.2.2⟩
      rcases p with ⟨x,v⟩
      change x = t at he
      subst x
      simpa only [mixedDatum,ite_true] using And.intro (hLapse v hv) (hOut v hv)
    · have hc : p ∈ centerLine := by
        rcases hp with ⟨hc,_,_⟩ | h
        · exact hc
        · exact (he h.1).elim
      have hh := hCentreFields p (hAP p hp) hc
      simpa [mixedDatum,he] using And.intro hh.2.2.1 (And.intro hh.1 hh.2.2.2)
  let s : BackwardDevelopment 3 Λ P (dataM uIn t seam)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2) :=
    { domain := P
      lapse := O
      radius := R
      scalar := F
      sub := Subset.rfl
      relativeOpen := ⟨univ,isOpen_univ,(univ_inter P).symm⟩
      past := ⟨Subset.rfl, fun _ _ _ hq _ => hq⟩
      contains := hAP
      solution := hSol
      data := ⟨fun p hp => (hOutgoingData p hp).1,fun p hp => (hOutgoingData p hp).2.1,
        fun p hp => (hOutgoingData p hp).2.2⟩
      positive := fun p hp hpc => lt_of_le_of_ne (hCentre.1 p hp).1
        (fun hz => hpc ((hCentre.1 p hp).2.mp hz.symm))
      centre := fun p hp => hCentreFields p hp.1 hp.2 }
  exact strip2GJ_knownPart_fromTruncated hΛ ht hX hdata d hd s Subset.rfl

end CriticalCollapse.RrChainD
