module

public import CriticalCollapse.Proofs.BnChainE.FamilyStability

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- Graph node BND-THMp, compact source geometry
. Strict nondegeneracy of
each polygon and continuity of its top endpoint give common positive
left and corner widths on the fixed compact parameter interval.
The widths are chosen before every approximating sequence, and may
be required to lie below any previously fixed source threshold. -/
theorem bndThmp_compact_widths
    {εa εb uIn M : ℝ} {X : ℝ → ℝ}
    (hεa : 0 < εa) (hab : εa ≤ εb) (hM : 0 < M)
    (hX : ContinuousOn X (Icc εa εb))
    (hgeometry : ∀ ε ∈ Icc εa εb, uIn < Elem.uEps ε ∧ Elem.uEps ε < X ε) :
    ∃ d > 0, ∃ η > 0, d < M ∧ η < M ∧
      ∀ ε ∈ Icc εa εb,
        uIn ≤ Elem.uEps ε-max d η ∧ Elem.uEps ε+η ≤ X ε := by
  have hu : ContinuousOn Elem.uEps (Icc εa εb) :=
    Elem.bn01_continuousOn.mono (fun ε hε => hεa.trans_le hε.1)
  have hgap : ContinuousOn (fun ε => min (Elem.uEps ε-uIn) (X ε-Elem.uEps ε))
      (Icc εa εb) := (hu.sub continuousOn_const).inf (hX.sub hu)
  obtain ⟨εm,hεm,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hab) hgap
  let m := min (Elem.uEps εm-uIn) (X εm-Elem.uEps εm)
  have hm : 0 < m := lt_min (sub_pos.mpr (hgeometry εm hεm).1)
    (sub_pos.mpr (hgeometry εm hεm).2)
  let w := min m M/2
  have hw : 0 < w := by dsimp [w]; exact half_pos (lt_min hm hM)
  have hwm : w ≤ m := by dsimp [w]; linarith [min_le_left m M]
  have hwM : w < M := by dsimp [w]; linarith [min_le_right m M]
  refine ⟨w,hw,w,hw,hwM,hwM,?_⟩
  intro ε hε
  have hlow := hmin hε
  change m ≤ min (Elem.uEps ε-uIn) (X ε-Elem.uEps ε) at hlow
  have hl := (hwm.trans hlow).trans (min_le_left _ _)
  have hr := (hwm.trans hlow).trans (min_le_right _ _)
  simp only [max_self]
  exact ⟨by linarith,by linarith⟩

/-- Graph node BND-THMp, the source compact parameter interval
( C-5).
The endpoints depend only on epsilon0 and the explicit epsilon1,
and epsilon0 is strictly interior. -/
theorem bndThmp_parameter_interval {ε₀ ε₁ : ℝ}
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) ε₁) :
    Icc (ε₀/2) ((ε₀+ε₁)/2) ⊆ Ioo (0 : ℝ) ε₁ ∧
      ε₀/2 < ε₀ ∧ ε₀ < (ε₀+ε₁)/2 := by
  refine ⟨?_,by linarith [hε₀.1],by linarith [hε₀.2]⟩
  intro ε hε
  exact ⟨by linarith [hε.1,hε₀.1],by linarith [hε.2,hε₀.2]⟩

end CriticalCollapse.BnChainE
