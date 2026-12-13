module

public import CriticalCollapse.Proofs.Rrx294.ApproximateScalarWithin
public import CriticalCollapse.Proofs.Rrx294.StripBootstrap

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Rrx294 DoubleNull

/-- (§2.4): the four terms in the scalar-error source G,
with the source approximation r_a=|u|/2 and actual within-strip partials. -/
noncomputable def stripScalarSource (D : Set (ℝ × ℝ))
    (r φ φa : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(partialU D r p/(2*r p) + (2*|p.1|)⁻¹) * partialV D (φ-φa) p
    - partialV D r p/(2*r p) * partialU D (φ-φa) p
    - (partialU D r p/(2*r p) + (2*|p.1|)⁻¹) * partialV D φa p
    - partialV D r p/(2*r p) * partialU D φa p

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.2–2.4): C2 regularity
of the actual scalar on the closed strip supplies both approximate data
traces, their approximation and the scalar error. -/
theorem strip2B_scalarRegularity {uIn uEnd VEnd : ℝ} {φ : ℝ × ℝ → ℝ}
    (huIn : uIn ≤ uEnd) (huEnd : uEnd < 0) (hVEnd : VEnd ≤ 0)
    (hφ : ContDiffOn ℝ 2 φ (strip2 uIn uEnd VEnd)) :
    ContDiffOn ℝ 2 (stripPhiA uEnd VEnd φ) (strip2 uIn uEnd VEnd) ∧
    ContDiffOn ℝ 2 (stripPsi uEnd VEnd φ) (strip2 uIn uEnd VEnd) := by
  have hU : ContDiffOn ℝ 2 (fun u => φ (u,VEnd)) (Icc uIn uEnd) :=
    hφ.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun u hu => ⟨hu.1,hu.2,le_rfl,hVEnd⟩)
  have hV : ContDiffOn ℝ 2 (fun V => φ (uEnd,V)) (Icc VEnd 0) :=
    hφ.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun V hV => ⟨huIn,le_rfl,hV.1,hV.2⟩)
  have ha := approximateSolutionStrip_scalarRegularity huEnd hU hV
  exact ⟨ha,hφ.sub ha⟩

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.4): the scalar error
of the actual solution satisfies psi_uV=psi_V/(2|u|)+G, derived
from the frozen wave equation and the literal source approximation.
No error equation or transport estimate is assumed. -/
theorem strip2B_scalarErrorEquation {uIn uEnd VEnd Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (huIn : uIn < uEnd) (huEnd : uEnd < 0)
    (hVEnd : VEnd < 0)
    (hsol : IsDoubleNullSolution 2 Λ (strip2 uIn uEnd VEnd) Ω r φ)
    (hr : ∀ p ∈ strip2 uIn uEnd VEnd, 0 < r p) :
    ∀ p ∈ strip2 uIn uEnd VEnd,
      partialU (strip2 uIn uEnd VEnd)
        (partialV (strip2 uIn uEnd VEnd) (stripPsi uEnd VEnd φ)) p =
      partialV (strip2 uIn uEnd VEnd) (stripPsi uEnd VEnd φ) p / (2*|p.1|) +
        stripScalarSource (strip2 uIn uEnd VEnd) r φ (stripPhiA uEnd VEnd φ) p := by
  let D := strip2 uIn uEnd VEnd
  let φa := stripPhiA uEnd VEnd φ
  have hφ : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1
  have ha : ContDiffOn ℝ 2 φa D :=
    (strip2B_scalarRegularity huIn.le huEnd hVEnd.le hφ).1
  have hD : UniqueDiffOn ℝ D := hsol.2.1
  have hU : ContDiffOn ℝ 2 (fun u => φ (u,VEnd)) (Icc uIn uEnd) :=
    hφ.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun u hu => ⟨hu.1,hu.2,le_rfl,hVEnd.le⟩)
  have hV : ContDiffOn ℝ 2 (fun V => φ (uEnd,V)) (Icc VEnd 0) :=
    hφ.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun V hV => ⟨huIn.le,le_rfl,hV.1,hV.2⟩)
  have hsubV : EqOn (partialV D (φ-φa)) (partialV D φ - partialV D φa) D := by
    intro p hp
    exact partialV_sub (hD p hp)
      ((hφ p hp).differentiableWithinAt (by norm_num))
      ((ha p hp).differentiableWithinAt (by norm_num))
  have hφV : ContDiffOn ℝ 1 (partialV D φ) D := contDiffOn_partialV hφ hD
  have haV : ContDiffOn ℝ 1 (partialV D φa) D := contDiffOn_partialV ha hD
  intro p hp
  have hsubUV : partialU D (partialV D (φ-φa)) p =
      partialU D (partialV D φ) p - partialU D (partialV D φa) p := by
    rw [partialU_congr hsubV hp]
    exact partialU_sub (hD p hp)
      ((hφV p hp).differentiableWithinAt (by norm_num))
      ((haV p hp).differentiableWithinAt (by norm_num))
  have hsubU : partialU D (φ-φa) p = partialU D φ p - partialU D φa p :=
    partialU_sub (hD p hp) ((hφ p hp).differentiableWithinAt (by norm_num))
      ((ha p hp).differentiableWithinAt (by norm_num))
  have hwave := (hsol.2.2.2.2.2.2 p hp).1
  have hawave := approximateSolutionStrip_scalarWave huIn huEnd hVEnd hU hV p hp
  have hrp : r p ≠ 0 := (hr p hp).ne'
  have hup : |p.1| ≠ 0 := (abs_pos.mpr (hp.2.1.trans_lt huEnd).ne).ne'
  change partialU D (partialV D (φ-φa)) p =
    partialV D (φ-φa) p/(2*|p.1|) + stripScalarSource D r φ φa p
  rw [hsubUV]
  unfold stripScalarSource
  rw [hsubU,hsubV hp]
  change 2*partialU D (partialV D φa) p =
    |p.1|⁻¹*partialV D φa p at hawave
  change 2*r p*partialU D (partialV D φ) p =
    -(partialU D r p*partialV D φ p) - partialV D r p*partialU D φ p at hwave
  simp only [Pi.sub_apply]
  field_simp [hrp,hup] at hawave ⊢
  linear_combination |p.1| *hwave - r p*hawave

end CriticalCollapse.RrChainC
