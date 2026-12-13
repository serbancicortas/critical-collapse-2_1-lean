module

public import CriticalCollapse.Proofs.RrChainD.FirstStripSeamJets
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone
public import CriticalCollapse.Proofs.RrChainC.StripInitialCoverage
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set B0 BnChainA Geom Gcc258 LocRi191

private theorem strip2GJ_attainedMixedReference
    {Λ uIn t X X' seam : ℝ} {a : ℝ → ℝ}
    {XL XL' : ℝ → ℝ × ℝ × ℝ}
    (hu : uIn < t) (ht : t < seam) (hX : seam ≤ X) (hX' : seam ≤ X')
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2))
    (d' : BackwardDevelopment 3 Λ (kM uIn t X') (dataM uIn t X')
      centerLine a (fun p => Real.exp (mixedDatum t a XL' p).2.1)
      (fun p => (mixedDatum t a XL' p).1) (fun p => (mixedDatum t a XL' p).2.2))
    (hCover : kM uIn t seam ⊆ d.domain)
    (hTrace : ∀ v ∈ Icc t seam, (XL v).1 = (XL' v).1 ∧ (XL v).2.2 = (XL' v).2.2)
    (hSlope : 0 < partialV d.domain d.radius (t,seam)) :
    ∃ s : BackwardDevelopment 3 Λ (kM uIn t seam) (dataM uIn t seam)
      centerLine a (fun p => Real.exp (mixedDatum t a XL' p).2.1)
      (fun p => (mixedDatum t a XL' p).1) (fun p => (mixedDatum t a XL' p).2.2),
      s.domain = kM uIn t seam ∧ s.lapse = d.lapse ∧ s.radius = d.radius ∧ s.scalar = d.scalar := by
  let P := kM uIn t seam
  have hUnique := gtContU_uniqueDiff_kM hu ht
  have hDataLeft : dataM uIn t seam ⊆ dataM uIn t X := by
    rintro p (hp | hp)
    · exact Or.inl hp
    · exact Or.inr ⟨hp.1,hp.2.1,hp.2.2.trans hX⟩
  have hDataRight : dataM uIn t seam ⊆ dataM uIn t X' := by
    rintro p (hp | hp)
    · exact Or.inl hp
    · exact Or.inr ⟨hp.1,hp.2.1,hp.2.2.trans hX'⟩
  have hDataP : dataM uIn t seam ⊆ P := by
    rintro p (⟨he,hl,hr⟩ | ⟨he,hl,hr⟩)
    · exact ⟨hl,hr,he.le,he.ge.trans (hr.trans ht.le)⟩
    · change p.1 = t at he
      exact ⟨he.symm ▸ hu.le,he.le,he ▸ hl,hr⟩
  have hOut (v : ℝ) (hv : v ∈ Icc t seam) : (t,v) ∈ dataM uIn t seam :=
    Or.inr ⟨rfl,hv.1,hv.2⟩
  have hDom (v : ℝ) (hv : v ∈ Icc t seam) : (t,v) ∈ d.domain := hCover (hDataP (hOut v hv))
  have hDom' (v : ℝ) (hv : v ∈ Icc t seam) : (t,v) ∈ d'.domain :=
    d'.contains (hDataRight (hOut v hv))
  have hRadius (v : ℝ) (hv : v ∈ Icc t seam) : d.radius (t,v) = d'.radius (t,v) := by
    calc
      d.radius (t,v) = (XL v).1 := by
        simpa only [mixedDatum,ite_true] using d.data.2.1 (hDataLeft (hOut v hv))
      _ = (XL' v).1 := (hTrace v hv).1
      _ = d'.radius (t,v) := by
        simpa only [mixedDatum,ite_true] using (d'.data.2.1 (hDataRight (hOut v hv))).symm
  have hScalar (v : ℝ) (hv : v ∈ Icc t seam) : d.scalar (t,v) = d'.scalar (t,v) := by
    calc
      d.scalar (t,v) = (XL v).2.2 := by
        simpa only [mixedDatum,ite_true] using d.data.2.2 (hDataLeft (hOut v hv))
      _ = (XL' v).2.2 := (hTrace v hv).2
      _ = d'.scalar (t,v) := by
        simpa only [mixedDatum,ite_true] using (d'.data.2.2 (hDataRight (hOut v hv))).symm
  have hNonneg (v : ℝ) (hv : v ∈ Icc t seam) : 0 ≤ d.radius (t,v) := by
    by_cases h : (t,v) ∈ centerLine
    · rw [(d.centre (t,v) ⟨hDom v hv,h⟩).1]
    · exact (d.positive (t,v) (hDom v hv) h).le
  have hPos := strip2G_outgoingSlope_fromTerminal ht d.solution hDom hNonneg hSlope
  have hCorner : d'.lapse (t,t) = d.lapse (t,t) :=
    (d'.centre (t,t) ⟨hDom' t ⟨le_rfl,ht.le⟩,rfl⟩).2.2.1.trans
      (d.centre (t,t) ⟨hDom t ⟨le_rfl,ht.le⟩,rfl⟩).2.2.1.symm
  have hLapse := strip2G_outgoingLapse_unique ht d'.solution d.solution hDom' hDom
    (fun v hv => (hRadius v hv).symm) (fun v hv => (hScalar v hv).symm) hPos hCorner
  have hFields (p : ℝ × ℝ) (hp : p ∈ dataM uIn t seam) :
      d.lapse p = d'.lapse p ∧ d.radius p = d'.radius p ∧ d.scalar p = d'.scalar p := by
    rcases hp with hc | ho
    · have hdC := d.centre p ⟨d.contains (hDataLeft (Or.inl hc)),hc.1⟩
      have hdC' := d'.centre p ⟨d'.contains (hDataRight (Or.inl hc)),hc.1⟩
      exact ⟨hdC.2.2.1.trans hdC'.2.2.1.symm,hdC.1.trans hdC'.1.symm,
        hdC.2.2.2.trans hdC'.2.2.2.symm⟩
    · have huv : (t,p.2) = p := Prod.ext ho.1.symm rfl
      exact huv ▸ ⟨(hLapse p.2 ⟨ho.2.1,ho.2.2⟩).symm,
        hRadius p.2 ⟨ho.2.1,ho.2.2⟩,hScalar p.2 ⟨ho.2.1,ho.2.2⟩⟩
  let s : BackwardDevelopment 3 Λ P (dataM uIn t seam) centerLine a
      (fun p => Real.exp (mixedDatum t a XL' p).2.1)
      (fun p => (mixedDatum t a XL' p).1) (fun p => (mixedDatum t a XL' p).2.2) :=
    { domain := P
      lapse := d.lapse
      radius := d.radius
      scalar := d.scalar
      sub := Subset.rfl
      relativeOpen := ⟨univ,isOpen_univ,by simp⟩
      past := ⟨Subset.rfl,fun _ _ _ hq _ => hq⟩
      contains := hDataP
      solution := Model2.isDoubleNullSolution_mono d.solution hCover hUnique
      data := ⟨fun p hp => (hFields p hp).1.trans (d'.data.1 (hDataRight hp)),
        fun p hp => (hFields p hp).2.1.trans (d'.data.2.1 (hDataRight hp)),
        fun p hp => (hFields p hp).2.2.trans (d'.data.2.2 (hDataRight hp))⟩
      positive := fun p hp => d.positive p (hCover hp)
      centre := fun p hp => by
        rw [Model2.partialV_subset hCover hUnique hp.1
          (d.solution.2.2.2.1.differentiableOn (by norm_num) p (hCover hp.1))]
        exact d.centre p ⟨hCover hp.1,hp.2⟩ }
  exact ⟨s,rfl,rfl,rfl,rfl⟩

/-- STRIP2-G/J and RR-65-6 (Definition 6.2, GT-CONT §2.9).
An attained mixed development supplies the truncated reference for a second
maximal development. Equality of the prescribed radius and scalar on the
truncated outgoing cone suffices. The centre normalization and the outgoing
constraint give equality of the lapse data used in continuation. -/
theorem strip2GJ_matchAttainedMixedSeam
    {Λ uIn t X X' seam η : ℝ} {a : ℝ → ℝ}
    {XL XL' : ℝ → ℝ × ℝ × ℝ} {Ω' r' φ' : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hu : uIn < t) (ht : t < seam) (hX : seam ≤ X) (hX' : seam ≤ X')
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2))
    (d' : BackwardDevelopment 3 Λ (kM uIn t X') (dataM uIn t X')
      centerLine a (fun p => Real.exp (mixedDatum t a XL' p).2.1)
      (fun p => (mixedDatum t a XL' p).1) (fun p => (mixedDatum t a XL' p).2.2))
    (hData' : MixedData 3 Λ uIn t X' η a XL' Ω' r' φ')
    (hd' : IsMaximalBackwardDevelopment d')
    (hCover : kM uIn t seam ⊆ d.domain)
    (hTrace : ∀ v ∈ Icc t seam, (XL v).1 = (XL' v).1 ∧ (XL v).2.2 = (XL' v).2.2)
    (hSlope : 0 < partialV d.domain d.radius (t,seam)) :
    kM uIn t seam ⊆ d'.domain ∧
      ∀ p ∈ kM uIn t seam, d.lapse p = d'.lapse p ∧
        d.radius p = d'.radius p ∧ d.scalar p = d'.scalar p := by
  obtain ⟨s,hDom,hLapse,hRadius,hScalar⟩ :=
    strip2GJ_attainedMixedReference hu ht hX hX' d d' hCover hTrace hSlope
  obtain ⟨hCov,hEq⟩ := strip2GJ_knownPart_fromTruncated hΛ ht hX' hData' d' hd' s hDom.ge
  refine ⟨fun p hp => hCov ⟨⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hX'⟩,hp.2.2.2⟩,?_⟩
  intro p hp
  obtain ⟨hO,hR,hF⟩ := hEq p hp
  exact ⟨hLapse ▸ hO.symm,hRadius ▸ hR.symm,hScalar ▸ hF.symm⟩

/-- STRIP2-G/J and RR-65-6 (Definition 6.1 and Definition 6.2).
The negative whole-cone gauge and the BNC-01 gauge read the prescribed
radius and scalar at the same physical argument up to the epsilon seam.
Attainment of the lower seam corner gives the entire truncated domain
for each construction.
The prescribed physical radius slope supplies the sign in the mixed gauge. -/
theorem strip2GJ_matchAttainedMixedSeam_of_physicalCone
    {n : ℕ} (hn : 1 ≤ n) {Λ uIn t X X' seam b vStar V₀ slope : ℝ} {a K J : ℝ → ℝ}
    {XL XL' : ℝ → ℝ × ℝ × ℝ}
    {R P : ℝ → ℝ}
    (hΛ : Λ < 0) (hu : uIn < t) (ht : t < seam) (hX : seam ≤ X) (hX' : seam ≤ X')
    (hsb : seam ≤ b) (hb : b < 0) (hsStar : seam ≤ vStar) (hStar : vStar < 0)
    (hV₀ : 0 ≤ V₀)
    (hK : EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0Vchart n t) (b0Vchart n b)))
    (hJ : ∀ V, HasDerivAt K (J V) V ∧ 0 < J V)
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2))
    (d' : BackwardDevelopment 3 Λ (kM uIn t X') (dataM uIn t X')
      centerLine a (fun p => Real.exp (mixedDatum t a XL' p).2.1)
      (fun p => (mixedDatum t a XL' p).1) (fun p => (mixedDatum t a XL' p).2.2))
    (hCorner : (uIn,seam) ∈ d.domain) (hCorner' : (uIn,seam) ∈ d'.domain)
    (hSlope : HasDerivWithinAt R slope (Icc (b0Vchart n t) V₀) (b0Vchart n seam))
    (hSlopePos : 0 < slope)
    (hTrace : ∀ V ∈ Icc (b0Vchart n t) V₀, d.radius (t,K V) = R V ∧ d.scalar (t,K V) = P V)
    (hTrace' : ∀ V ∈ Icc (b0Vchart n t) V₀,
      d'.radius (t,bnc01CommonCoordinate n vStar V) = R V ∧
      d'.scalar (t,bnc01CommonCoordinate n vStar V) = P V) :
    kM uIn t seam ⊆ d'.domain ∧
      ∀ p ∈ kM uIn t seam, d.lapse p = d'.lapse p ∧
        d.radius p = d'.radius p ∧ d.scalar p = d'.scalar p := by
  have hCover : kM uIn t seam ⊆ d.domain := fun p hp =>
    d.past.2 (uIn,seam) hCorner p ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hX⟩ ⟨hp.1,hp.2.2.2⟩
  have hCover' : kM uIn t seam ⊆ d'.domain := fun p hp =>
    d'.past.2 (uIn,seam) hCorner' p ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hX'⟩ ⟨hp.1,hp.2.2.2⟩
  have hSeam0 := hsb.trans_lt hb
  have ht0 : t < 0 := (ht.trans_le hsb).trans hb
  have hKv (v : ℝ) (hv : v ∈ Icc t seam) : K (b0Vchart n v) = v :=
    (strip2G_wholeCone_seamChart hn (ht.trans_le hsb) hv.1
      (hv.2.trans hsb) hb hK (fun V => (hJ V).1)).1
  have hTerminal : 0 < partialV d.domain d.radius (t,seam) := by
    let V := b0Vchart n seam
    let I := Icc (b0Vchart n t) V
    have hI : b0Vchart n t < V := (b0Vchart_lt_iff hn ht0 hSeam0).2 ht
    have hV : V ∈ I := ⟨hI.le,le_rfl⟩
    have hSub : I ⊆ Icc (b0Vchart n t) V₀ := Icc_subset_Icc le_rfl
      ((b0Vchart_neg (n := n) hSeam0).le.trans hV₀)
    have hMap : MapsTo K I (Icc t seam) := by
      intro z hz
      have hz0 : z < 0 := hz.2.trans_lt (b0Vchart_neg hSeam0)
      have hz' := b0vOfV_neg (n := n) hz0
      have hzInv := b0Vchart_b0vOfV hn hz0
      have hMem : b0vOfV n z ∈ Icc t seam :=
        ⟨(b0Vchart_le_iff hn ht0 hz').1 (hzInv.symm ▸ hz.1),
          (b0Vchart_le_iff hn hz' hSeam0).1 (hzInv.symm ▸ hz.2)⟩
      have hKz : K z = b0vOfV n z := by simpa only [hzInv] using hKv (b0vOfV n z) hMem
      exact hKz.symm ▸ hMem
    have hCone (v : ℝ) (hv : v ∈ Icc t seam) : (t,v) ∈ d.domain :=
      hCover ⟨hu.le,le_rfl,hv.1,hv.2⟩
    have hD := GammaCe.trace_hasDerivWithinAt hCone
      (d.solution.2.2.2.1.differentiableOn (by norm_num) (t,seam) (hCone seam ⟨ht.le,le_rfl⟩))
    have hAt : K V = seam := hKv seam ⟨ht.le,le_rfl⟩
    have hDAt : HasDerivWithinAt (fun x => d.radius (t,x))
        (partialV d.domain d.radius (t,seam)) (Icc t seam) (K V) := by
      rw [hAt]
      exact hD
    have hDK := hDAt.comp V ((hJ V).1.hasDerivWithinAt) hMap
    have hSource := (hSlope.mono hSub).congr_of_mem
      (fun x hx => (hTrace x (hSub hx)).1) hV
    have hEq := (uniqueDiffOn_Icc hI V hV).eq_deriv _ hDK hSource
    exact pos_of_mul_pos_left (show 0 < partialV d.domain d.radius (t,seam) * J V by
      rw [hEq]
      exact hSlopePos) (hJ V).2.le
  have hData : ∀ v ∈ Icc t seam, (XL v).1 = (XL' v).1 ∧ (XL v).2.2 = (XL' v).2.2 := by
    intro v hv
    have hv0 : v < 0 := hv.2.trans_lt hSeam0
    have hV : b0Vchart n v ∈ Icc (b0Vchart n t) V₀ :=
      ⟨(b0Vchart_le_iff hn ht0 hv0).2 hv.1,(b0Vchart_neg hv0).le.trans hV₀⟩
    have hK'v : bnc01CommonCoordinate n vStar (b0Vchart n v) = v :=
      bnc01_common_centre hn hStar (hv.2.trans hsStar)
    have hD : (t,v) ∈ dataM uIn t X := Or.inr ⟨rfl,hv.1,hv.2.trans hX⟩
    have hD' : (t,v) ∈ dataM uIn t X' := Or.inr ⟨rfl,hv.1,hv.2.trans hX'⟩
    have hLeft := hTrace _ hV
    have hRight := hTrace' _ hV
    rw [hKv v hv] at hLeft
    rw [hK'v] at hRight
    have hR : d.radius (t,v) = (XL v).1 := by
      simpa only [mixedDatum,ite_true] using d.data.2.1 hD
    have hR' : d'.radius (t,v) = (XL' v).1 := by
      simpa only [mixedDatum,ite_true] using d'.data.2.1 hD'
    have hP : d.scalar (t,v) = (XL v).2.2 := by
      simpa only [mixedDatum,ite_true] using d.data.2.2 hD
    have hP' : d'.scalar (t,v) = (XL' v).2.2 := by
      simpa only [mixedDatum,ite_true] using d'.data.2.2 hD'
    exact ⟨hR.symm.trans (hLeft.1.trans (hRight.1.symm.trans hR')),
      hP.symm.trans (hLeft.2.trans (hRight.2.symm.trans hP'))⟩
  obtain ⟨s,hDom,hLapse,hRadius,hScalar⟩ :=
    strip2GJ_attainedMixedReference hu ht hX hX' d d' hCover hData hTerminal
  let e := RrChainC.strip2B_restrictMixed hu ht hX' d'
  have hEq := gtContU_mixed_overlap hΛ s e
  refine ⟨hCover',fun p hp => ?_⟩
  have hp' : p ∈ s.domain ∩ e.domain := ⟨hDom.symm ▸ hp,hCover' hp,hp⟩
  exact ⟨hLapse ▸ hEq.1 hp',hRadius ▸ hEq.2.1 hp',hScalar ▸ hEq.2.2 hp'⟩

end CriticalCollapse.RrChainD
