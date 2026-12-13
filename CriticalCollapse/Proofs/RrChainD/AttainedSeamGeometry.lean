module

public import CriticalCollapse.Proofs.RrChainD.AttainedPhysicalStrip
public import CriticalCollapse.Proofs.RrChainD.MixedChartTransfer
public import CriticalCollapse.Proofs.RrChainD.GIncomingTrace
public import CriticalCollapse.Proofs.Prio10.MixedRadiusSign

@[expose] public section
namespace CriticalCollapse.RrChainD

open Set B0 BnChainA DoubleNull GammaCe Geom Gcc258 LocRi191 Rrx294

/-- Definition 6.2 and STRIP2-CLOSE §4.2. Two covered mixed charts
with prescribed outgoing data induce the same physical second strip.
The radius signs needed for identification follow from the
normalized centre, the wave equation and the actual terminal data. -/
theorem strip2_prescribedPhysicalAgreement
    {n : ℕ} (hn : 1 ≤ n) {Λ uIn t eps X X' v b vStar V₀ slope : ℝ}
    {a K J R P : ℝ → ℝ} {XL XL' : ℝ → ℝ × ℝ × ℝ}
    (hΛ : Λ < 0) (hu : uIn < t) (ht : t < v)
    (hvb : v ≤ b) (hb : b < 0) (hStar : vStar ∈ Ioo v 0) (hV₀ : 0 ≤ V₀)
    (hK : EqOn K (inverseOutgoingChart n) (Icc (b0Vchart n t) (b0Vchart n b)))
    (hJ : ∀ V, HasDerivAt K (J V) V ∧ 0 < J V)
    (hChart : IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0Vchart n t) V₀))
      (Icc (b0Vchart n t) V₀) (Icc t X))
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2))
    (d' : BackwardDevelopment 3 Λ (kM uIn t X') (dataM uIn t X')
      centerLine a (fun p => Real.exp (mixedDatum t a XL' p).2.1)
      (fun p => (mixedDatum t a XL' p).1) (fun p => (mixedDatum t a XL' p).2.2))
    {D : NonCollapsingInteriorData t eps Λ}
    (E : NonCollapsingExteriorData D v (b0Vchart n v) V₀)
    (hSlope : HasDerivWithinAt R slope (Icc (b0Vchart n t) V₀) (b0Vchart n v))
    (hSlopePos : 0 < slope)
    (hTrace : ∀ V ∈ Icc (b0Vchart n t) V₀, d.radius (t,K V) = R V ∧ d.scalar (t,K V) = P V)
    (hTrace' : ∀ V ∈ Icc (b0Vchart n t) V₀,
      d'.radius (t,bnc01CommonCoordinate n vStar V) = R V ∧
      d'.scalar (t,bnc01CommonCoordinate n vStar V) = P V) :
    let V := b0Vchart n v
    let S := strip2 uIn t V
    let H := bnc01CommonCoordinate n vStar
    let F := fun p : ℝ × ℝ => (p.1,K p.2)
    let F' := fun p : ℝ × ℝ => (p.1,H p.2)
    S ⊆ F ⁻¹' d.domain →
    S ⊆ F' ⁻¹' d'.domain →
    S ⊆ E.domainEps →
    (∀ p ∈ S, E.OmegaEpsSq p = d'.lapse (F' p)*derivWithin H (Icc V 0) p.2 ∧
      E.radiusEps p = d'.radius (F' p) ∧ E.phiEps p = d'.scalar (F' p)) →
    ∀ p ∈ S, d.lapse (F p)*derivWithin K (Icc V 0) p.2 = E.OmegaEpsSq p ∧
      d.radius (F p) = E.radiusEps p ∧ d.scalar (F p) = E.phiEps p := by
  intro V S H F F' hCover hCover' hEps hPhysical
  have hv := hvb.trans_lt hb
  have hV : V < 0 := b0Vchart_neg (n := n) hv
  have hL : b0Vchart n t < V := (b0Vchart_lt_iff hn (ht.trans hv) hv).2 ht
  have hKV : K V = v :=
    (strip2G_wholeCone_seamChart hn (ht.trans_le hvb) ht.le hvb hb hK (fun z => (hJ z).1)).1
  have hHV : H V = v := bnc01_common_centre hn hStar.2 hStar.1.le
  have hSub : Icc V 0 ⊆ Icc (b0Vchart n t) V₀ := Icc_subset_Icc hL.le hV₀
  have hC := hChart.contDiffOn.mono hSub
  have hKDiff := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc V (0 : ℝ)).Nontrivial from ⟨V,⟨le_rfl,hV.le⟩,0,⟨hV.le,le_rfl⟩,hV.ne⟩)
    hC (by norm_num)
    (fun V' hV' => by
      rw [(hJ V').1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hV V' hV')]
      exact (hJ V').2)
  rw [hC.continuousOn.image_Icc_of_monotoneOn hV.le
    (hChart.strictMonoOn.monotoneOn.mono hSub)] at hKDiff
  have hKMap : IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc V 0))
      (Icc V 0) (Icc (K V) (K 0)) := hKDiff
  have hHMap : IsIncrDiffeoOn 4 H (Function.invFunOn H (Icc V 0))
      (Icc V 0) (Icc (H V) (H 0)) := (bnc01_common_compact_charts hn hStar.2 hV).1
  have hRect {Q : Set (ℝ × ℝ)} {f fi : ℝ → ℝ}
      (he : IsIncrDiffeoOn 4 f fi (Icc V 0) (Icc (f V) (f 0)))
      (hs : S ⊆ (fun p : ℝ × ℝ => (p.1,f p.2)) ⁻¹' Q) :
      Icc uIn t ×ˢ Icc (f V) (f 0) ⊆ Q := by
    intro p hp
    have hm : (p.1,fi p.2) ∈ S := ⟨hp.1.1,hp.1.2,he.mapsTo_inv hp.2⟩
    have h := hs hm
    change (p.1,f (fi p.2)) ∈ Q at h
    rwa [he.rightInvOn hp.2] at h
  have hSol := strip2G_physicalSolution_fromMixed hu hV hKMap d.solution
    (hRect hKMap hCover)
  have hSol' := strip2G_physicalSolution_fromMixed hu hV hHMap d'.solution
    (hRect hHMap hCover')
  have hCorner : (uIn,v) ∈ d.domain := by
    have h := hCover (show (uIn,V) ∈ S from ⟨le_rfl,hu.le,le_rfl,hV.le⟩)
    simpa only [F,mem_preimage,hKV] using h
  have hCorner' : (uIn,v) ∈ d'.domain := by
    have h := hCover' (show (uIn,V) ∈ S from ⟨le_rfl,hu.le,le_rfl,hV.le⟩)
    simpa only [F',mem_preimage,hHV] using h
  have hPos : ∀ p ∈ S, 0 < d.radius (F p) ∧ 0 < d'.radius (F' p) := by
    intro p hp
    refine ⟨d.positive _ (hCover hp) ?_,d'.positive _ (hCover' hp) ?_⟩
    · have h := hKMap.strictMonoOn.monotoneOn ⟨le_rfl,hV.le⟩ hp.2.2 hp.2.2.1
      rw [hKV] at h
      exact (hp.2.1.trans_lt (ht.trans_le h)).ne
    · have h := hHMap.strictMonoOn.monotoneOn ⟨le_rfl,hV.le⟩ hp.2.2 hp.2.2.1
      rw [hHV] at h
      exact (hp.2.1.trans_lt (ht.trans_le h)).ne
  have hTop (x : ℝ) (hx : x ∈ Icc V 0) :
      0 < partialV S (d'.radius ∘ F') (t,x) := by
    have hx' : x ∈ Icc V V₀ := ⟨hx.1,hx.2.trans hV₀⟩
    have hMem (z : ℝ) (hz : z ∈ Icc V 0) : (t,z) ∈ S := ⟨hu.le,le_rfl,hz⟩
    have hE := trace_hasDerivWithinAt
      (fun z hz => hEps (hMem z hz))
      (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ (hEps (hMem x hx)))
    have hP := trace_hasDerivWithinAt hMem
      (hSol'.2.2.2.1.differentiableOn (by norm_num) _ (hMem x hx))
    have hEq := (uniqueDiffOn_Icc hV x hx).eq_deriv _ hP
      (hE.congr_of_mem (fun z hz => (hPhysical (t,z) (hMem z hz)).2.1.symm) hx)
    change partialV S (d'.radius ∘ F') (t,x) = _ at hEq
    rw [hEq,E.dRadius_eq hx']
    exact E.dRadius_pos x hx'
  have hSeam (u : ℝ) (hus : u ∈ Icc uIn t) : partialU S (d'.radius ∘ F') (u,V) < 0 := by
    have hS (s : ℝ) (hs : s ∈ Icc uIn t) : (s,V) ∈ S := ⟨hs.1,hs.2,le_rfl,hV.le⟩
    have hD (s : ℝ) (hs : s ∈ Icc uIn t) : (s,v) ∈ d'.domain := by
      simpa only [F',mem_preimage,hHV] using hCover' (hS s hs)
    have hEq := strip2G_horizontalTracePartialU (uniqueDiffOn_Icc hu) hus hS hD
      (hSol'.2.2.2.1.differentiableOn (by norm_num) _ (hS u hus))
      (d'.solution.2.2.2.1.differentiableOn (by norm_num) _ (hD u hus))
      (fun s _ => by
        change d'.radius (s,H V) = d'.radius (s,v)
        rw [hHV])
    change partialU S (d'.radius ∘ F') (u,V) = _ at hEq
    rw [hEq]
    have hSign := Prio10.bd_mixed_past_radiusU_le_neg_half hΛ.le hu
      (ht.trans_le (d'.sub hCorner').2.2.2) d' _ (hD u hus)
    linarith
  have hEq := strip2_coincides_of_attainedPhysicalCone hn hΛ hu ht
    (d.sub hCorner).2.2.2 (d'.sub hCorner').2.2.2 hvb hb hStar.1.le hStar.2 hV₀
    hK hJ d d' hCorner hCorner' hSlope hSlopePos hTrace hTrace'
    hSol hSol' hPos hTop hSeam
  intro p hp
  obtain ⟨hΩ,hr,hφ⟩ := hEq p hp
  obtain ⟨hΩ',hr',hφ'⟩ := hPhysical p hp
  exact ⟨hΩ.trans hΩ'.symm,hr.trans hr'.symm,hφ.trans hφ'.symm⟩

/-- Definition 6.1. The BNC outgoing chart preserves the full
prescribed terminal radius and scalar, also below the matching seam. -/
theorem strip2_bncPrescribedTrace {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn t vStar V₀ : ℝ} (ht : t ≤ vStar) (hStar : vStar < 0) (hV₀ : 0 ≤ V₀)
    (a O R P : ℝ → ℝ) :
    let H := bnc01CommonCoordinate n vStar
    let X := H V₀
    let F := Function.invFunOn H (Icc (b0VGamma n t) V₀)
    let XL := fun x => (R (F x),Real.log (derivWithin F (Icc t X) x*O (F x)),P (F x))
    ∀ (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2)),
      ∀ V ∈ Icc (b0VGamma n t) V₀, d.radius (t,H V) = R V ∧ d.scalar (t,H V) = P V := by
  intro H X F XL d V hV
  have hL : b0VGamma n t < V₀ := (b0Vchart_neg (n := n) (ht.trans_lt hStar)).trans_le hV₀
  have hChart : IsIncrDiffeoOn 4 H F (Icc (b0VGamma n t) V₀)
      (Icc (H (b0VGamma n t)) X) := (bnc01_common_compact_charts hn hStar hL).1
  have hStart : H (b0VGamma n t) = t := bnc01_common_centre hn hStar ht
  have hImage := hChart.mapsTo hV
  rw [hStart] at hImage
  have hData : (t,H V) ∈ dataM uIn t X := Or.inr ⟨rfl,hImage⟩
  have hr := d.data.2.1 hData
  have hp := d.data.2.2 hData
  simpa only [mixedDatum,ite_true,XL,hChart.leftInvOn hV] using And.intro hr hp

end CriticalCollapse.RrChainD
