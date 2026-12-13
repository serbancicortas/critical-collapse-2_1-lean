module

public import CriticalCollapse.Proofs.Upg277.SingularAC
public import CriticalCollapse.Proofs.Upg277.ForwardFourth

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory CextO
open scoped ENNReal

/-- Graph nodes H4-GLUE and H4-AREA, fourth-jet measurability
: a fourth jet equal to the derivative of the
third jet off zero is measurable on the actual interval, including
arbitrary values at its finitely many exceptional points. -/
theorem h4Glue_fourth_aestronglyMeasurable {a b : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo a b, x ≠ 0 → HasDerivAt g (g' x) x) :
    AEStronglyMeasurable g' (volume.restrict (Icc a b)) := by
  apply (aestronglyMeasurable_deriv g (volume.restrict (Icc a b))).congr
  have hne (c : ℝ) : ∀ᵐ x ∂(volume.restrict (Icc a b)), x ≠ c :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [ae_restrict_mem measurableSet_Icc,hne a,hne b,hne 0] with x hx hxa hxb hx0
  exact (hd x ⟨lt_of_le_of_ne hx.1 hxa.symm,lt_of_le_of_ne hx.2 hxb⟩ hx0).deriv

/-- Graph nodes H4-GLUE and H4-AREA, actual cone Sobolev ingredients
: the matched C3 scalar and the source one-sided
fourth bound give absolute continuity of its third within-cone jet and
L2 integrability of its fourth jet across zero. Measurability is derived.
The one-sided bounds remain unlanded predecessor outputs, not root
hypotheses of H4-AREA or C3-D1. -/
theorem h4Glue_cone_ac_L2_of_fourth_inputs {n : ℕ} {V0 ε : ℝ} {φbg : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hV0 : 0 < V0)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hd : ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      HasDerivWithinAt
        (iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
        (iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t)
        (forwardConeInterval n V0 ε) t)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤
        C*(1+|t|^(forwardHolderExponent n-1))) :
    AbsolutelyContinuousOnInterval
      (iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
      (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) V0 ∧
    MemLp (iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
      2 (volume.restrict (forwardConeInterval n V0 ε)) := by
  let a := -|Elem.uEps ε|^(1/(2*(n:ℝ)))
  let I := forwardConeInterval n V0 ε
  let g := iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) I
  let g' := iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) I
  have ha : a < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg hε).ne) _)
  have hI : I=Icc a V0 := rfl
  have hab : a < V0 := ha.trans hV0
  have hg : ContinuousOn g (Icc a V0) :=
    hφ.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hab)
  have hd' : ∀ x ∈ Ioo a V0, x ≠ 0 → HasDerivAt g (g' x) x := by
    intro x hx hx0
    exact (hd x ⟨hx.1.le,hx.2.le⟩ hx0).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  obtain ⟨C,hC,hb⟩ := hbound
  have hmajor : ∀ x ∈ Icc a V0, x ≠ 0 → |g' x| ≤ (2*C)*(1+|x|^(-(9/23:ℝ))) := by
    intro x hx hx0
    have hh := hb x hx hx0
    by_cases hn : n=4
    · have he : forwardHolderExponent n-1 = -(9/23:ℝ) := by simp [forwardHolderExponent,hn]; norm_num
      rw [he] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have he : forwardHolderExponent n-1 = 0 := by simp [forwardHolderExponent,hn]
      rw [he,Real.rpow_zero] at hh
      have hp : 0 ≤ |x|^(-(9/23:ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
      dsimp only [g']
      nlinarith
  exact h4Glue_ac_and_L2_of_fourth_bound ha hV0 (by positivity) hg hd'
    (h4Glue_fourth_aestronglyMeasurable hd') hmajor

end CriticalCollapse.Upg277
