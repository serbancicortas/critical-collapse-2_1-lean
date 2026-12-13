module

public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

set_option autoImplicit false

/-- The seven group-(i) representatives extend continuously to the
whole power strip when the correction has a continuous first jet. -/
theorem rr64b2Seam_groupOneContinuous {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {H : ℝ → ℝ} {a b Λ : ℝ}
    (hab : a < b) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hproj : MapsTo Prod.snd D (Icc a b))
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ) :
    let L := fun p => Real.log (Ω p)
    let g := fun p : ℝ × ℝ => Real.exp (-H p.2)
    let j := fun p : ℝ × ℝ => derivWithin H (Icc a b) p.2
    let Q := fun f p => g p^2*(partialV D (partialV D f) p-j p*partialV D f p)
    ContinuousOn (Q r) D ∧
    ContinuousOn (fun p => Real.sqrt (r p)*Q φ p) D ∧
    ContinuousOn (Q (partialU D φ)) D ∧
    ContinuousOn (fun p => g p*partialV D (partialU D L) p) D ∧
    ContinuousOn (fun p => g p*partialV D (partialU D (partialU D r)) p) D ∧
    ContinuousOn (Q (partialU D r)) D ∧
    ContinuousOn (Q (partialU D L)) D := by
  intro L g j Q
  have hD := hsol.2.1
  have hg : ContinuousOn g D :=
    Real.continuous_exp.comp_continuousOn (hH.continuousOn.comp continuous_snd.continuousOn hproj).neg
  have hj : ContinuousOn j D :=
    (hH.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).comp
      continuous_snd.continuousOn hproj
  have hL : ContDiffOn ℝ 3 L D :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hR : ContDiffOn ℝ 3 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hP := hsol.2.2.2.2.1
  have hQ {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) : ContinuousOn (Q f) D := by
    have hv : ContDiffOn ℝ 1 (partialV D f) D := contDiffOn_partialV hf hD
    have hvv : ContDiffOn ℝ 0 (partialV D (partialV D f)) D := contDiffOn_partialV hv hD
    exact (hg.pow 2).mul (hvv.continuousOn.sub (hj.mul hv.continuousOn))
  have hmixed {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
      ContinuousOn (fun p => g p*partialV D f p) D := by
    have hv : ContDiffOn ℝ 0 (partialV D f) D := contDiffOn_partialV hf hD
    exact hg.mul hv.continuousOn
  have hpU : ContDiffOn ℝ 2 (partialU D φ) D := contDiffOn_partialU hP hD
  have hrU : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_partialU hR hD
  have hLU : ContDiffOn ℝ 2 (partialU D L) D := contDiffOn_partialU hL hD
  have hrUU : ContDiffOn ℝ 1 (partialU D (partialU D r)) D := contDiffOn_partialU hrU hD
  exact ⟨hQ (hR.of_le (by norm_num)), hR.continuousOn.sqrt.mul (hQ (hP.of_le (by norm_num))),
    hQ hpU, hmixed (hLU.of_le (by norm_num)), hmixed hrUU, hQ hrU, hQ hLU⟩

end CriticalCollapse.Cond
