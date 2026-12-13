module

public import CriticalCollapse.Proofs.Bpx292.Bar
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set

/-- The source epsilon-five,. -/
noncomputable def bgEpsilon (L a0 : ℝ) : ℝ :=
  min 1 (Real.log 2 / (32000000 * L * a0))

/-- The source outgoing width,. The corner
continuity width vGamma is chosen before this minimum. -/
noncomputable def bgWidth (L a0 u0 v1 vGamma : ℝ) : ℝ :=
  min 1 (min v1 (min (|u0| / 2000) (min (1 / (40000 * L * a0 * |u0|)) vGamma)))

/-- The background region P,. For nonnegative
outgoing coordinate the square root is the source power vbar^(1/2). -/
noncomputable def backgroundRegion (u0 v0 eps5 : ℝ) (s : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Ico u0 0 ∧ q.2 ∈ Icc 0 v0 ∧ Real.sqrt q.2 * s q.1 ≤ eps5}

/-- The source relative radius increment delta,. -/
noncomputable def bgDelta (r : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  r q / r (q.1, 0) - 1

/-- The source normalized mass increment eta,. -/
noncomputable def bgEta (L : ℝ) (m r : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (m q - m (q.1, 0)) / (L * r q ^ 2)

/-- Graph node BP-BG#initial-values-delta, constant choice
: the source epsilon is positive. -/
theorem bgEpsilon_pos {L a0 : ℝ} (hL : 0 < L) (ha0 : 0 < a0) :
    0 < bgEpsilon L a0 := by
  unfold bgEpsilon
  exact lt_min zero_lt_one (div_pos (Real.log_pos (by norm_num)) (by positivity))

/-- Graph node BP-BG#initial-values-delta, constant choice
: all five width restrictions hold. -/
theorem bgWidth_bounds {L a0 u0 v1 vGamma : ℝ}
    (hL : 0 < L) (ha0 : 0 < a0) (hu0 : u0 < 0) (hv1 : 0 < v1) (hvGamma : 0 < vGamma) :
    0 < bgWidth L a0 u0 v1 vGamma ∧
    bgWidth L a0 u0 v1 vGamma ≤ 1 ∧
    bgWidth L a0 u0 v1 vGamma ≤ v1 ∧
    bgWidth L a0 u0 v1 vGamma ≤ |u0| / 2000 ∧
    bgWidth L a0 u0 v1 vGamma ≤ 1 / (40000 * L * a0 * |u0|) ∧
    bgWidth L a0 u0 v1 vGamma ≤ vGamma := by
  have hu : 0 < |u0| := abs_pos.mpr hu0.ne
  unfold bgWidth
  refine ⟨by positivity, min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))

/-- The source P for the actual background in the common bar gauge,
. All constants use only the zero member. -/
noncomputable def barBackgroundRegion (Λ R vStar vGamma : ℝ) (D₀ : Set (ℝ × ℝ))
    (Ω0 r0 : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  backgroundRegion (-vStar)
    (bgWidth (-Λ) (Bpx292.barO r0 vStar Ω0 (-vStar, 0)) (-vStar) (2 * R - vStar) vGamma)
    (bgEpsilon (-Λ) (Bpx292.barO r0 vStar Ω0 (-vStar, 0)))
    (Bpx292.barS Λ r0 vStar D₀ Ω0 r0)

end CriticalCollapse.BpChainA
