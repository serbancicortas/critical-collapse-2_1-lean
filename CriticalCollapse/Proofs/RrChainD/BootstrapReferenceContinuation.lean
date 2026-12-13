module

public import CriticalCollapse.Proofs.RrChainD.AmbientPastIdentification
public import CriticalCollapse.Proofs.RrChainC.StripMixedPast
public import CriticalCollapse.Proofs.RrChainC.StripMixedInitial
public import CriticalCollapse.Proofs.Rm267.RootM

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Geom LocRi191 Gcc258

/-- STRIP2-G/J source construction (Definition 6.2, STRIP2-CLOSE
§§2.10,4.6). A positive closed bootstrap reference with the prescribed
outgoing radius/scalar values, the known incoming values, the physical
edge derivative signs and one corner lapse normalization forces the
maximal mixed development to cover that rectangle. Agreement on the
covered part is proved first; compact reference bounds then discharge
the landed mixed continuation criterion. No radius or lapse bound on
the unknown part, or full-rectangle coverage, is an input. This lemma
is in the global mixed chart; its source chart realization remains a
separate obligation. -/
theorem strip2GJ_mixedCoverage_fromReference {Λ uIn t X eta seam top : ℝ}
    {a : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ωd rd φd Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hseam : t < seam) (hwidth : seam < top) (htop : top ≤ X)
    (hdata : MixedData 3 Λ uIn t X eta a XL Ωd rd φd)
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
        (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2))
    (hmax : IsMaximalBackwardDevelopment d)
    (hKnown : kM uIn t X ∩ {p : ℝ × ℝ | p.2 ≤ seam} ⊆ d.domain)
    (hRef : IsDoubleNullSolution 3 Λ (Icc uIn t ×ˢ Icc seam top) Ω r φ)
    (hrPos : ∀ p ∈ Icc uIn t ×ˢ Icc seam top, 0 < r p)
    (hOut : ∀ V ∈ Icc seam top, r (t,V) = (XL V).1 ∧ φ (t,V) = (XL V).2.2)
    (hIn : ∀ u ∈ Icc uIn t, r (u,seam) = d.radius (u,seam) ∧
      φ (u,seam) = d.scalar (u,seam))
    (hrV : ∀ V ∈ Icc seam top, 0 < partialV (Icc uIn t ×ˢ Icc seam top) r (t,V))
    (hrU : ∀ u ∈ Icc uIn t, partialU (Icc uIn t ×ˢ Icc seam top) r (u,seam) < 0)
    (hΩ : Ω (t,seam) = Real.exp (XL seam).2.1) :
    (Icc uIn t ×ˢ Icc seam top) ⊆ d.domain ∧
      IsDoubleNullSolution 3 Λ (Icc uIn t ×ˢ Icc seam top) d.lapse d.radius d.scalar ∧
      ∀ p ∈ Icc uIn t ×ˢ Icc seam top,
        d.lapse p = Ω p ∧ d.radius p = r p ∧ d.scalar p = φ p := by
  let K := kM uIn t X
  let P0 := K ∩ {p : ℝ × ℝ | p.2 ≤ seam}
  let P := K ∩ {p : ℝ × ℝ | p.2 ≤ top}
  let R := Icc uIn t ×ˢ Icc seam top
  have hRK : R ⊆ K := fun p hp =>
    ⟨hp.1.1,hp.1.2,hp.1.2.trans (hseam.le.trans hp.2.1),hp.2.2.trans htop⟩
  have outData (V : ℝ) (hV : V ∈ Icc seam top) : (t,V) ∈ dataM uIn t X :=
    Or.inr ⟨rfl,hseam.le.trans hV.1,hV.2.trans htop⟩
  have outQ (V : ℝ) (hV : V ∈ Icc seam top) : (t,V) ∈ d.domain :=
    d.contains (outData V hV)
  have inQ (u : ℝ) (hu : u ∈ Icc uIn t) : (u,seam) ∈ d.domain :=
    hKnown ⟨⟨hu.1,hu.2,hu.2.trans hseam.le,hwidth.le.trans htop⟩,
      (by change seam ≤ seam; exact le_rfl)⟩
  have outValues (V : ℝ) (hV : V ∈ Icc seam top) :
      d.lapse (t,V) = Real.exp (XL V).2.1 ∧
      d.radius (t,V) = (XL V).1 ∧ d.scalar (t,V) = (XL V).2.2 := by
    simpa only [mixedDatum,ite_true] using
      And.intro (d.data.1 (outData V hV))
        (And.intro (d.data.2.1 (outData V hV)) (d.data.2.2 (outData V hV)))
  have hPast : ∀ p ∈ d.domain ∩ R, Icc p.1 t ×ˢ Icc seam p.2 ⊆ d.domain := by
    intro p hp q hq
    have hqK : q ∈ K :=
      ⟨hp.2.1.1.trans hq.1.1,hq.1.2,
        hq.1.2.trans (hseam.le.trans hq.2.1),hq.2.2.trans (hp.2.2.2.trans htop)⟩
    exact d.past.2 p hp.1 q hqK ⟨hq.1.1,hq.2.2⟩
  have hPositive (p : ℝ × ℝ) (hp : p ∈ d.domain ∩ R) : 0 < d.radius p := by
    apply d.positive p hp.1
    change p.1 ≠ p.2
    linarith only [hp.2.1.2,hp.2.2.1,hseam]
  have hEq : ∀ p ∈ d.domain ∩ R,
      Ω p = d.lapse p ∧ r p = d.radius p ∧ φ p = d.scalar p :=
    strip2G_coveredRectangle_sourceIdentification hdata.u_lt hwidth hRef d.solution
      Subset.rfl outQ inQ hPast
      (fun p hp => ⟨hrPos p hp.2,hPositive p hp⟩)
      (fun V hV => ⟨(hOut V hV).1.trans (outValues V hV).2.1.symm,
        (hOut V hV).2.trans (outValues V hV).2.2.symm⟩)
      hIn hrV hrU (hΩ.trans (outValues seam ⟨le_rfl,hwidth.le⟩).1.symm)
  obtain ⟨hP0c,hP0,hPc,hP,_,_⟩ := RrChainC.strip2B_mixedPastGeometry
    (uIn := uIn) hseam.le hwidth htop
  have hP0ne : P0.Nonempty :=
    ⟨(t,t),⟨⟨hdata.u_lt.le,le_rfl,le_rfl,hseam.le.trans (hwidth.le.trans htop)⟩,hseam.le⟩⟩
  obtain ⟨c0,hc0,M0,h0⟩ := RrChainC.strip2B_mixedKnownBounds d hP0c hP0ne hP0 hKnown
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hRne : R.Nonempty := ⟨(t,seam),⟨⟨hdata.u_lt.le,le_rfl⟩,⟨le_rfl,hwidth.le⟩⟩⟩
  obtain ⟨q,hq,hmin⟩ := hRc.exists_isMinOn hRne hRef.2.2.2.1.continuousOn
  obtain ⟨M1,hM1⟩ := hRc.bddAbove_image hRef.2.2.1.continuousOn
  let r0 := r q
  have hr0 : 0 < r0 := hrPos q hq
  let c1 := r0/max 1 (X-uIn)
  have hc1 : 0 < c1 := div_pos hr0 (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨_,_,_,Hcont⟩ := Rm267.gtContM hΛ hdata d hmax
  have hPD : P ⊆ d.domain := by
    apply Hcont P (min c0 c1) (max M0 M1) hPc hP (lt_min hc0 hc1)
    intro p hp
    have hgap : 0 ≤ p.2-p.1 := sub_nonneg.mpr hp.1.2.1.2.2.1
    by_cases hlow : p.2 ≤ seam
    · have hp0 : p ∈ P0 := ⟨hp.1.2.1,hlow⟩
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hgap).trans (h0 p hp0).1,
        (h0 p hp0).2.trans (le_max_left _ _)⟩
    · have hpR : p ∈ R := ⟨⟨hp.1.2.1.1,hp.1.2.1.2.1⟩,⟨(lt_of_not_ge hlow).le,hp.1.2.2⟩⟩
      have heq := hEq p ⟨hp.1.1,hpR⟩
      have hRad := (RrChainC.strip2B_mixedRadiusLower hr0 (hRK hpR) (hmin hpR)).2
      exact ⟨by rw [← heq.2.1]; exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hgap).trans hRad,
        by rw [← heq.1]; exact (hM1 ⟨p,hpR,rfl⟩).trans (le_max_right _ _)⟩
  have hRD : R ⊆ d.domain := fun p hp => hPD ⟨hRK hp,hp.2.2⟩
  exact ⟨hRD,Model2.isDoubleNullSolution_mono d.solution hRD hRef.2.1,
    fun p hp => let heq := hEq p ⟨hRD hp,hp⟩
      ⟨heq.1.symm,heq.2.1.symm,heq.2.2.symm⟩⟩

end CriticalCollapse.RrChainD
