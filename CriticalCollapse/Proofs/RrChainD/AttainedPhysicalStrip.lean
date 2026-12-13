module

public import CriticalCollapse.Proofs.RrChainD.AttainedMixedSeam
public import CriticalCollapse.Proofs.RrChainD.MixedSeamIdentification
public import CriticalCollapse.Proofs.RrChainD.SharedRenormalizedChart

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set B0 BnChainA Geom Gcc258 LocRi191 Rrx294

/-- Definition 6.2 identification for the STRIP2-G/J and RR-65-6
assembly. Two attained mixed developments with the same prescribed
physical outgoing radius and scalar give the same closed physical
second-strip solution. Their common centre normalization determines
the incoming seam data and lapse corner. -/
theorem strip2_coincides_of_attainedPhysicalCone
    {n : ℕ} (hn : 1 ≤ n) {Λ uIn t X X' seam b vStar V₀ slope : ℝ}
    {a K J R P : ℝ → ℝ} {XL XL' : ℝ → ℝ × ℝ × ℝ}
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
    let VEnd := b0Vchart n seam
    let D := strip2 uIn t VEnd
    let S := Icc VEnd (0 : ℝ)
    let K' := bnc01CommonCoordinate n vStar
    let F := fun p : ℝ × ℝ => (p.1,K p.2)
    let F' := fun p : ℝ × ℝ => (p.1,K' p.2)
    let lapse := fun p : ℝ × ℝ => d.lapse (F p) * derivWithin K S p.2
    let lapse' := fun p : ℝ × ℝ => d'.lapse (F' p) * derivWithin K' S p.2
    IsDoubleNullSolution 3 Λ D lapse (d.radius ∘ F) (d.scalar ∘ F) →
    IsDoubleNullSolution 3 Λ D lapse' (d'.radius ∘ F') (d'.scalar ∘ F') →
    (∀ p ∈ D, 0 < d.radius (F p) ∧ 0 < d'.radius (F' p)) →
    (∀ V ∈ S, 0 < partialV D (d'.radius ∘ F') (t,V)) →
    (∀ u ∈ Icc uIn t, partialU D (d'.radius ∘ F') (u,VEnd) < 0) →
    ∀ p ∈ D, lapse p = lapse' p ∧ d.radius (F p) = d'.radius (F' p) ∧
      d.scalar (F p) = d'.scalar (F' p) := by
  dsimp only
  intro hSol hSol' hPos hrV hrU
  have hSeamNeg := hsb.trans_lt hb
  have htNeg := ht.trans hSeamNeg
  have hVlt := (b0Vchart_lt_iff hn htNeg hSeamNeg).2 ht
  have hVEnd := b0Vchart_neg (n := n) hSeamNeg
  have hKSeam := (strip2G_wholeCone_seamChart hn (ht.trans_le hsb) ht.le hsb
    hb hK (fun V => (hJ V).1)).1
  have hCharts := strip2_commonCharts_agreeToNegativeSeam hn hsb hb hsStar hStar hK
  have hJ' := (bnc01_common_negative_derivative hn hStar hVEnd).1
  have hMixed := (strip2GJ_matchAttainedMixedSeam_of_physicalCone hn hΛ hu ht hX hX'
    hsb hb hsStar hStar hV₀ hK hJ d d' hCorner hCorner' hSlope hSlopePos hTrace hTrace').2
  refine strip2G_coincides_of_commonMixedSeam hu hVlt hVEnd (hJ _).1 hJ' hCharts hKSeam
    (fun u hu' => hMixed (u,seam) ⟨hu'.1,hu'.2,hu'.2.trans ht.le,le_rfl⟩)
    hSol hSol' hPos ?_ hrV hrU
  intro V hV
  have hVmem : V ∈ Icc (b0Vchart n t) V₀ :=
    ⟨hVlt.le.trans hV.1,hV.2.trans hV₀⟩
  exact ⟨(hTrace V hVmem).1.trans (hTrace' V hVmem).1.symm,
    (hTrace V hVmem).2.trans (hTrace' V hVmem).2.symm⟩

end CriticalCollapse.RrChainD
