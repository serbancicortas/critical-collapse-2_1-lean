module

public import CriticalCollapse.Proofs.NonColl.SourceConeCorner

@[expose] public section
namespace CriticalCollapse.NonColl
open Set Filter CentreExt Loc4 Loc4b LocRi191
open scoped Topology ContDiff

/-- Graph node P:non-collapsing-data-definition#local-existence-near-corner
(arXiv v1 L.2442, GT-CONT-C): the complete source cone, including any
exterior portion, has a C3 solution on a relative neighbourhood of ALL
centre and cone data. The source characteristic tuple is C3/C4,
satisfies Ray v and has positive radius off its vertex, and agrees with
the Definition 6.1 interior prescription near that vertex. Its corner
solution and all compatibility inputs are constructed internally using
landed BN-07; no named predecessor hypothesis remains. -/
theorem nonCollapsingDataDefinition_sourceNeighbourhood
    {a t b Λ c ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hat : a < t) (htb : t < b) (hb : b < 0) (hΛ : Λ < 0)
    (hc : c ≠ 0) (hε : 0 < ε) (hε2 : ε < 2)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a b) Ω r φ)
    (hcs : HasCenterData (centreTriangle a b) (phiCenterLog c) Ω r φ)
    (hw : ContDiffOn ℝ 3 w (Icc t b))
    (hwp : ∀ v ∈ Icc t b, 0 < w v) (hw0 : w t = 1)
    (hODE : ∀ v ∈ Icc t b,
      HasDerivWithinAt (fun s => Real.log ((w s)^2))
        ((derivWithin (derivWithin (fun s => r (t,s)) (Icc t b)) (Icc t b) v +
          r (t,v)*((1-ε)*derivWithin (fun s => φ (t,s)) (Icc t b) v)^2) /
            derivWithin (fun s => r (t,s)) (Icc t b) v) (Icc t b) v)
    {X₂ : ℝ} {XL : ℝ → ℝ × ℝ × ℝ} (hbX : b ≤ X₂)
    (hXL : ContDiffOn ℝ 3 XL (Icc t X₂))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc t X₂))
    (hRay : ∀ v ∈ Icc t X₂, GtCore148.edgeRay (Icc t X₂) XL v = 0)
    (hrpos : ∀ v ∈ Ioc t X₂, 0 < (XL v).1)
    (hInterior : ∀ v ∈ Icc t b, XL v =
      (r (t,v),Real.log ((w v)^2),(1-ε)*φ (t,v))) :
    ∃ (N : Set (ℝ × ℝ)) (W R F : ℝ × ℝ → ℝ),
      IsBackwardSolution c ε Λ t N W R F
        (fun v => Real.exp (XL v).2.1) (fun v => (XL v).1) (fun v => (XL v).2.2) ∧
      ∀ p ∈ Geom.dataM a t X₂, N ∈ nhdsWithin p (Geom.kM a t X₂) := by
  obtain ⟨vertex,hsource⟩ := nonCollapsingDataDefinition_sourceConeCorner
    hat htb hb hΛ hc hε hε2 hs hcs hw hwp hw0 hODE
    hbX hrXL hInterior
  exact nonCollapsingDataDefinition_localExistence_of_inputs
    hΛ hat (htb.trans hb) (htb.trans_le hbX) hXL hrXL hRay vertex hrpos hsource

end CriticalCollapse.NonColl
