module

public import CriticalCollapse.Proofs.RrChainC.StripConeOverlap
public import CriticalCollapse.Proofs.RrChainC.StripCommonOutgoing

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 BnChainA DoubleNull GammaCe Gcc258 Geom LocRi191

/-- STRIP2-B (STRIP2-CLOSE §2.10 and Definition 6.1). The same
physical radius, lapse and scalar prescription gives the original
negative trace needed by the first strip and the closed exterior
trace used by the second-strip bootstrap. -/
theorem strip2B_physicalDatum {n : ℕ} (hn : 1 ≤ n)
    {Λ t eps v vStar V0 : ℝ} (htv : t < v) (hv : v ≤ vStar)
    (hStar : vStar < 0) (hV0 : 0 ≤ V0)
    (I : NonCollapsingInteriorData t eps Λ)
    (E : NonCollapsingExteriorData I (inverseOutgoingChart n (b0Vchart n v))
      (b0Vchart n v) V0)
    (hR : ∀ w ∈ Ico (b0Vchart n v) 0, E.radius (t,w) = I.radius (t,inverseOutgoingChart n w))
    (hP : ∀ w ∈ Ico (b0Vchart n v) 0, E.phi (t,w) = I.phi (t,inverseOutgoingChart n w))
    (hG : ∀ w ∈ Ico (b0Vchart n v) 0, E.OmegaSq (t,w) =
      outgoingJacobian n w * I.OmegaSq (t,inverseOutgoingChart n w)) :
    ∃ R P G : ℝ → ℝ,
      (∀ w ∈ Ico (b0VGamma n t) 0,
        R w = I.radiusEps (t,inverseOutgoingChart n w) ∧
        P w = I.phiEps (t,inverseOutgoingChart n w) ∧
        G w = outgoingJacobian n w * I.OmegaEpsSq (t,inverseOutgoingChart n w)) ∧
      (∀ w ∈ Icc (b0Vchart n v) V0,
        R w = E.radiusEps (t,w) ∧ P w = E.phiEps (t,w) ∧ G w = E.OmegaEpsSq (t,w)) ∧
      let H := bnc01CommonCoordinate n vStar
      let F := Function.invFunOn H (Icc (b0VGamma n t) V0)
      let X := H V0
      let XL := fun x => (R (F x), Real.log (derivWithin F (Icc t X) x * G (F x)), P (F x))
      ∀ {uIn : ℝ} {a : ℝ → ℝ}
        (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
          (fun p => Real.exp (mixedDatum t a XL p).2.1)
          (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2)),
      ∀ w ∈ Icc (b0Vchart n v) 0,
        d.lapse (t,H w) * derivWithin H (Icc (b0Vchart n v) 0) w = E.OmegaEpsSq (t,w) ∧
        d.radius (t,H w) = E.radiusEps (t,w) ∧ d.scalar (t,H w) = E.phiEps (t,w) := by
  let V := b0Vchart n v
  let R := fun w => if V ≤ w then E.radiusEps (t,w) else I.radiusEps (t,inverseOutgoingChart n w)
  let P := fun w => if V ≤ w then E.phiEps (t,w) else I.phiEps (t,inverseOutgoingChart n w)
  let G := fun w => if V ≤ w then E.OmegaEpsSq (t,w) else
    outgoingJacobian n w * I.OmegaEpsSq (t,inverseOutgoingChart n w)
  have hExterior (w : ℝ) (hw : w ∈ Icc V V0) :
      R w = E.radiusEps (t,w) ∧ P w = E.phiEps (t,w) ∧ G w = E.OmegaEpsSq (t,w) := by
    simp only [R,P,G,ite_eq_left hw.1,and_self]
  have hPositive (w : ℝ) (hw : w ∈ Icc V 0) : 0 < G w := by
    have hw' : w ∈ Icc V V0 := ⟨hw.1,hw.2.trans hV0⟩
    rw [(hExterior w hw').2.2]
    exact E.solutionEps.2.2.2.2.2.1 _ (E.coneEps _ hw')
  refine ⟨R,P,G,?_,hExterior,?_⟩
  · intro w hw
    by_cases h : V ≤ w
    · simpa only [R,P,G,ite_eq_left h] using
        strip2B_prescribedConeOverlap hn hV0 E hR hP hG w ⟨h,hw.2⟩
    · simp only [R,P,G,ite_eq_right h,and_self]
  · intro H F X XL uIn a d w hw
    obtain ⟨hΩ₀,hr₀,hφ₀⟩ :=
      strip2B_commonOutgoingTrace hn htv hv hStar hV0 a G R P hPositive d w hw
    obtain ⟨hr,hφ,hΩ⟩ := hExterior w ⟨hw.1,hw.2.trans hV0⟩
    exact ⟨hΩ₀.trans hΩ,hr₀.trans hr,hφ₀.trans hφ⟩

end CriticalCollapse.RrChainC
