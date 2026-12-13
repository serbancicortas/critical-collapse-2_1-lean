module

public import CriticalCollapse.Proofs.RrChainA.InverseCoordinate
public import CriticalCollapse.Proofs.Rrx294.JacobianCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull

/-- Graph node RR-P, P7 (P63-65-RERUNS L161–170): inverse-power
Jacobian calculus gives the second and third coordinate derivatives on a
closed interval, with the logarithmic jets themselves taken within that
image interval. The source regularity is only C2 within its own interval. -/
theorem rrP_inversePowerJets {inv g : ℝ → ℝ} {S : Set ℝ} {a b A s : ℝ}
    (hab : a < b) (hA : 0 < A) (hmap : MapsTo inv (Icc a b) S)
    (hgp : ∀ V ∈ S, 0 < g V) (hS : UniqueDiffOn ℝ S)
    (hg : ContDiffOn ℝ 2 (fun V => Real.log (g V)) S)
    (hi : ∀ x ∈ Icc a b,
      HasDerivWithinAt inv ((A/g (inv x))^(-s)) (Icc a b) x) :
    let I := Icc a b
    let ell := fun x => Real.log (g (inv x))
    ∀ x ∈ I,
      derivWithin (derivWithin inv I) I x =
        s*derivWithin inv I x*derivWithin ell I x ∧
      derivWithin (derivWithin (derivWithin inv I) I) I x =
        s*derivWithin inv I x*
          (s*(derivWithin ell I x)^2 + derivWithin (derivWithin ell I) I x) := by
  intro I ell
  let J : ℝ → ℝ := fun x => (A/g (inv x))^(-s)
  let q := derivWithin (fun V => Real.log (g V)) S
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hdi : DifferentiableOn ℝ inv I := fun x hx => (hi x hx).differentiableWithinAt
  have hJ : EqOn (derivWithin inv I) J I :=
    fun x hx => (hi x hx).derivWithin (hI x hx)
  have hell (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt ell (q (inv x)*J x) I x :=
    ((hg.differentiableOn (by norm_num) _ (hmap hx)).hasDerivWithinAt).comp x (hi x hx) hmap
  have heq : EqOn (derivWithin ell I) (fun x => q (inv x)*J x) I :=
    fun x hx => (hell x hx).derivWithin (hI x hx)
  have hexp (x : ℝ) (hx : x ∈ I) :
      J x = Real.exp (s*(ell x-Real.log A)) := by
    dsimp [J,ell]
    rw [Real.rpow_def_of_pos (div_pos hA (hgp _ (hmap hx))),
      Real.log_div hA.ne' (hgp _ (hmap hx)).ne']
    congr 1
    ring
  have hJd (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt J (s*J x*derivWithin ell I x) I x := by
    have hh := (((hell x hx).sub_const (Real.log A)).const_mul s).exp
    have hfun : ∀ y ∈ I, J y = Real.exp (s*(ell y-Real.log A)) := hexp
    have hhc := hh.congr_of_mem hfun hx
    convert hhc using 1
    simp only [heq hx,hexp x hx]
    ring
  have hJD : DifferentiableOn ℝ J I := fun x hx => (hJd x hx).differentiableWithinAt
  have hqD : DifferentiableOn ℝ q S :=
    (hg.derivWithin hS (m := 1) (by norm_num)).differentiableOn (by norm_num)
  have hell1D : DifferentiableOn ℝ (derivWithin ell I) I :=
    ((hqD.comp hdi hmap).mul hJD).congr heq
  have hsecond (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt (derivWithin inv I)
        (s*J x*derivWithin ell I x) I x :=
    (hJd x hx).congr_of_mem hJ hx
  have hsecondeq : EqOn (derivWithin (derivWithin inv I) I)
      (fun x => s*J x*derivWithin ell I x) I :=
    fun x hx => (hsecond x hx).derivWithin (hI x hx)
  intro x hx
  constructor
  · rw [hsecondeq hx,hJ hx]
  · have hthird := (((hJd x hx).const_mul s).mul
      ((hell1D x hx).hasDerivWithinAt)).congr_of_mem hsecondeq hx
    rw [hthird.derivWithin (hI x hx),hJ hx]
    ring

/-- Graph node RR-P, P7 (P63-65-RERUNS L161–170): the actual
background quotient lapse has C2 logarithmic trace on the closed source
interval, derived from the C3/C4 source fields and their frozen derivatives. -/
theorem rrP_actualLogGammaRegularity {u eps Λ vC VC V0 : ℝ}
    {D : GammaCe.NonCollapsingInteriorData u eps Λ}
    (E : GammaCe.NonCollapsingExteriorData D vC VC V0) (hV0 : 0 ≤ V0) :
    ContDiffOn ℝ 2 (fun V => Real.log (E.OmegaSq (u,V)/
      partialV E.domain E.radius (u,V))) (Icc VC 0) := by
  have hcone : MapsTo (fun V : ℝ => (u,V)) (Icc VC 0) E.domain :=
    fun V hV => E.cone V ⟨hV.1,hV.2.trans hV0⟩
  have hpath : ContDiffOn ℝ 2 (fun V : ℝ => (u,V)) (Icc VC 0) := by fun_prop
  have hr : ContDiffOn ℝ 2 (partialV E.domain E.radius) E.domain :=
    contDiffOn_partialV (E.solution.2.2.2.1.of_le (by norm_num)) E.solution.2.1
  have hg : ContDiffOn ℝ 2 (fun V => E.OmegaSq (u,V)/
      partialV E.domain E.radius (u,V)) (Icc VC 0) :=
    ((E.solution.2.2.1.of_le (by norm_num)).comp hpath hcone).div
      (hr.comp hpath hcone) (fun V hV => (E.dRadius_pos V ⟨hV.1,hV.2.trans hV0⟩).ne')
  exact hg.log (fun V hV => (div_pos (E.solution.2.2.2.2.2.1 _ (hcone hV))
    (E.dRadius_pos V ⟨hV.1,hV.2.trans hV0⟩)).ne')

/-- Graph node RR-P, P7 (P63-65-RERUNS L161–170): exact second
and third derivatives of the actual inverse integral chart. All source and
image endpoints are included and no independent inverse regularity premise
or formula-defined replacement chart is introduced. -/
theorem rrP_actualInverseJets {eps c Λ vC VC V0 : ℝ}
    (D : GammaCe.NonCollapsingInteriorData (Elem.uEps eps) eps Λ)
    (E : GammaCe.NonCollapsingExteriorData D vC VC V0)
    (heps : 0 < eps) (hVC : VC < 0) (hV0 : 0 ≤ V0) :
    let T := |Elem.uEps eps|
    let g := fun V => E.OmegaSq (Elem.uEps eps,V) /
      partialV E.domain E.radius (Elem.uEps eps,V)
    let w := Rrx294.tildeV eps (c^2) T g
    let inv := inverseV w VC
    let I := Icc (w VC) 0
    let ell := fun x => Real.log (g (inv x))
    ∀ x ∈ I,
      derivWithin (derivWithin inv I) I x =
        eps*(2-eps)*derivWithin inv I x*derivWithin ell I x ∧
      derivWithin (derivWithin (derivWithin inv I) I) I x =
        eps*(2-eps)*derivWithin inv I x*
          (eps*(2-eps)*(derivWithin ell I x)^2 +
            derivWithin (derivWithin ell I) I x) := by
  intro T g w inv I ell
  have H := rrP_actualInverseCoordinate (c := c) D E heps hVC hV0
  have hgp (V : ℝ) (hV : V ∈ Icc VC 0) : 0 < g V :=
    div_pos (E.solution.2.2.2.2.2.1 _ (E.cone V ⟨hV.1,hV.2.trans hV0⟩))
      (E.dRadius_pos V ⟨hV.1,hV.2.trans hV0⟩)
  exact rrP_inversePowerJets H.2.1
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg heps).ne) _))
    H.2.2.2.1 hgp (uniqueDiffOn_Icc hVC) (rrP_actualLogGammaRegularity E hV0)
    (fun x hx => (H.2.2.2.2.2.2.2 x hx).1)

end CriticalCollapse.RrChainA
