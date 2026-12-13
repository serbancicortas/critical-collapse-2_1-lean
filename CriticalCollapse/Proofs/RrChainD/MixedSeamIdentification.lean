module

public import CriticalCollapse.Proofs.RrChainD.StripSourceUniqueness
public import CriticalCollapse.Proofs.RrChainD.FirstStripSeamJets

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Geom Gcc258 LocRi191 Rrx294

/-- STRIP2-G and RR-65-6, identification on the physical strip at the
Definition 6.1 interface. Agreement of the two outgoing maps on the
negative interval determines their Jacobian at the seam. Agreement of
the mixed fields on that seam then supplies the incoming physical
data and the corner lapse. The outgoing radius and scalar traces
determine the rest of the outgoing lapse by the constraint. -/
theorem strip2G_coincides_of_commonMixedSeam
    {uIn t VLeft VEnd seam Λ J J' : ℝ}
    {K K' : ℝ → ℝ} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hu : uIn < t) (hVLeft : VLeft < VEnd) (hVEnd : VEnd < 0)
    (hK : HasDerivAt K J VEnd) (hK' : HasDerivAt K' J' VEnd)
    (hCharts : EqOn K K' (Icc VLeft VEnd)) (hSeam : K VEnd = seam)
    (hMixed : ∀ u ∈ Icc uIn t,
      Ω (u,seam) = Ω' (u,seam) ∧
      r (u,seam) = r' (u,seam) ∧ φ (u,seam) = φ' (u,seam)) :
    let D := strip2 uIn t VEnd
    let S := Icc VEnd (0 : ℝ)
    let F := fun p : ℝ × ℝ => (p.1,K p.2)
    let F' := fun p : ℝ × ℝ => (p.1,K' p.2)
    let lapse := fun p : ℝ × ℝ => Ω (F p) * derivWithin K S p.2
    let lapse' := fun p : ℝ × ℝ => Ω' (F' p) * derivWithin K' S p.2
    IsDoubleNullSolution 3 Λ D lapse (r ∘ F) (φ ∘ F) →
    IsDoubleNullSolution 3 Λ D lapse' (r' ∘ F') (φ' ∘ F') →
    (∀ p ∈ D, 0 < r (F p) ∧ 0 < r' (F' p)) →
    (∀ V ∈ S, r (F (t,V)) = r' (F' (t,V)) ∧ φ (F (t,V)) = φ' (F' (t,V))) →
    (∀ V ∈ S, 0 < partialV D (r' ∘ F') (t,V)) →
    (∀ u ∈ Icc uIn t, partialU D (r' ∘ F') (u,VEnd) < 0) →
    ∀ p ∈ D, lapse p = lapse' p ∧ r (F p) = r' (F' p) ∧ φ (F p) = φ' (F' p) := by
  dsimp only
  intro hSol hSol' hPos hOut hrV hrU
  have hLeft : VEnd ∈ Icc VLeft VEnd := ⟨hVLeft.le,le_rfl⟩
  have hRight : VEnd ∈ Icc VEnd (0 : ℝ) := ⟨le_rfl,hVEnd.le⟩
  have hSeam' : K' VEnd = seam := (hCharts hLeft).symm.trans hSeam
  have hJ : J = J' := by
    calc
      J = derivWithin K (Icc VLeft VEnd) VEnd :=
        (hK.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hVLeft _ hLeft)).symm
      _ = derivWithin K' (Icc VLeft VEnd) VEnd := derivWithin_congr hCharts (hCharts hLeft)
      _ = J' := hK'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hVLeft _ hLeft)
  refine strip2G_closedStrip_sourceUniqueness hu hVEnd hSol hSol'
    hPos hOut (fun u h => ?_) hrV hrU ?_
  · simpa only [Function.comp_apply,hSeam,hSeam'] using (hMixed u h).2
  · rw [hSeam,hSeam',
      hK.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hVEnd _ hRight),
      hK'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hVEnd _ hRight),
      hJ,(hMixed t ⟨hu.le,le_rfl⟩).1]


/-- STRIP2-G/J and RR-65-6 (Definition 6.2 and GT-CONT §2.9).
Two maximal mixed developments realizing the same negative radius and
scalar traces agree on the entire common truncated domain. Their upper
outgoing endpoints may differ. The reference solution propagates the
outgoing slope sign and determines the lapse data by the constraint. -/
theorem strip2GJ_commonNegativeMixedFields
    {Λ uIn t X X' seam η η' : ℝ} {a : ℝ → ℝ}
    {XL XL' : ℝ → ℝ × ℝ × ℝ}
    {Ω r φ Ω' r' φ' O R F : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ht : t < seam) (hX : seam ≤ X) (hX' : seam ≤ X')
    (hData : MixedData 3 Λ uIn t X η a XL Ω r φ)
    (hData' : MixedData 3 Λ uIn t X' η' a XL' Ω' r' φ')
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2))
    (d' : BackwardDevelopment 3 Λ (kM uIn t X') (dataM uIn t X')
      centerLine a (fun p => Real.exp (mixedDatum t a XL' p).2.1)
      (fun p => (mixedDatum t a XL' p).1) (fun p => (mixedDatum t a XL' p).2.2))
    (hd : IsMaximalBackwardDevelopment d) (hd' : IsMaximalBackwardDevelopment d')
    (hSol : IsDoubleNullSolution 3 Λ (kM uIn t seam) O R F)
    (hCenter : HasCenterData (kM uIn t seam) a O R F)
    (hOut : ∀ v ∈ Icc t seam, R (t,v) = (XL v).1 ∧ F (t,v) = (XL v).2.2)
    (hOut' : ∀ v ∈ Icc t seam, R (t,v) = (XL' v).1 ∧ F (t,v) = (XL' v).2.2)
    (hSlope : 0 < partialV (kM uIn t seam) R (t,seam)) :
    kM uIn t seam ⊆ d.domain ∩ d'.domain ∧
      ∀ p ∈ kM uIn t seam, d.lapse p = d'.lapse p ∧
        d.radius p = d'.radius p ∧ d.scalar p = d'.scalar p := by
  have hCone (v : ℝ) (hv : v ∈ Icc t seam) : (t,v) ∈ kM uIn t seam :=
    ⟨hData.u_lt.le,le_rfl,hv.1,hv.2⟩
  have hPos := strip2G_outgoingSlope_fromTerminal ht hSol hCone
    (fun v hv => (hCenter.1 (t,v) (hCone v hv)).1) hSlope
  obtain ⟨hCover,hMatch⟩ :=
    strip2GJ_knownPart_fromSourceFields hΛ ht hX hData d hd hSol hCenter hOut hPos
  obtain ⟨hCover',hMatch'⟩ :=
    strip2GJ_knownPart_fromSourceFields hΛ ht hX' hData' d' hd' hSol hCenter hOut' hPos
  refine ⟨fun p hp => ⟨?_,?_⟩,?_⟩
  · exact hCover ⟨⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hX⟩,hp.2.2.2⟩
  · exact hCover' ⟨⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hX'⟩,hp.2.2.2⟩
  · intro p hp
    obtain ⟨hO,hR,hF⟩ := hMatch p hp
    obtain ⟨hO',hR',hF'⟩ := hMatch' p hp
    exact ⟨hO.trans hO'.symm,hR.trans hR'.symm,hF.trans hF'.symm⟩

end CriticalCollapse.RrChainD
