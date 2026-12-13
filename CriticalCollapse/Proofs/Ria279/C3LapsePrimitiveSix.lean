module

public import CriticalCollapse.Proofs.Loc4b.AvgR
public import CriticalCollapse.Proofs.LocRi191.Quotients

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull Loc4b

/-- Graph node RIB-C3LAPSE, differentiating 2.2.1 (RI-GAPS-B L347–351):
the incoming source primitive is C1 within a compact convex domain
closed under incoming interpolation. This calculus lemma uses only
within-domain C1 regularity of the integrand, including at Gamma. -/
theorem ribC3lapse_primitive_C1_6 {D : Set (ℝ × ℝ)} {Q : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hcomp : IsCompact D) (hconv : Convex ℝ D)
    (hstar : ∀ p ∈ D, ∀ t ∈ Icc (0:ℝ) 1, (p.2-(p.2-p.1)*t,p.2) ∈ D)
    (hQ : ContDiffOn ℝ 1 Q D) :
    ContDiffOn ℝ 1 (fun p => ∫ s in p.1..p.2, Q (s,p.2)) D := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ-ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hLL (q : ℝ × ℝ) : L (L q) = q := by
    rcases q with ⟨a,b⟩
    change (b-(b-a),b) = (a,b)
    exact Prod.ext (by ring) rfl
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse L L hLL hLL
  have he (q : ℝ × ℝ) : e q = (q.2-q.1,q.2) := rfl
  have hes (q : ℝ × ℝ) : e.symm q = (q.2-q.1,q.2) := rfl
  let E := e ⁻¹' D
  have hEc : IsCompact E := e.toHomeomorph.isCompact_preimage.2 hcomp
  have hEv : Convex ℝ E := hconv.linear_preimage e.toLinearEquiv.toLinearMap
  have hEu : UniqueDiffOn ℝ E := e.uniqueDiffOn_preimage_iff.2 hD
  have hEs : RhoStar E := by
    intro q hq t ht
    change e (scaleRho t q) ∈ D
    have hh := hstar (e q) hq t ht
    rw [he] at hh
    have heq : e (scaleRho t q) = (q.2-(q.2-(q.2-q.1))*t,q.2) := by
      rw [he]
      dsimp only [scaleRho]
      ext <;> ring
    rw [heq]
    exact hh
  let g := fun q => Q (e q)
  have hg : ContDiffOn ℝ 1 g E := hQ.comp e.contDiff.contDiffOn (fun _ hq => hq)
  have hAvg := contDiffOn_avgI hEc hEv hEs hEu 1 0 hg
  have hp : ContDiffOn ℝ 1 (fun q => q.1*avgI 0 g q) E := contDiffOn_fst.mul hAvg
  have hpull : ContDiffOn ℝ 1 (fun p => (e.symm p).1*avgI 0 g (e.symm p)) D :=
    hp.comp e.symm.contDiff.contDiffOn (by intro p hpD; change e (e.symm p) ∈ D; simpa only [e.apply_symm_apply] using hpD)
  apply hpull.congr
  intro p _hpD
  have hi := intervalIntegral.smul_integral_comp_add_mul
    (f := fun y => Q (y,p.2)) (a := (0:ℝ)) (b := (1:ℝ)) (p.1-p.2) p.2
  simp only [mul_zero,add_zero,mul_one,smul_eq_mul] at hi
  rw [show p.2+(p.1-p.2) = p.1 by ring] at hi
  have hearg : (fun t => Q (p.2+(p.1-p.2)*t,p.2)) =
      (fun t => g (scaleRho t (e.symm p))) := by
    funext t
    dsimp only [g]
    rw [he,hes]
    dsimp only [scaleRho]
    congr 1
    ext <;> ring
  rw [hearg] at hi
  have hs : (∫ y in p.2..p.1, Q (y,p.2)) = -(∫ y in p.1..p.2, Q (y,p.2)) :=
    intervalIntegral.integral_symm _ _
  rw [hs,hes] at hi
  rw [hes]
  dsimp only [avgI]
  simp only [pow_zero,one_mul]
  nlinarith only [hi]

end CriticalCollapse.Ria279
