module

public import CriticalCollapse.Proofs.Upg277.WeakPasting

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory intervalIntegral CextO
open scoped ENNReal

/-- Graph nodes H4-GLUE#ac-pasting and H4-AREA, actual cone weak
fourth jet: the matched C3 physical cone and
its one-sided fourth bound yield AC and the weak-derivative identity
on the whole cone. For n=4 the fourth jet lies in every Lp with
0<p<23/9; for n>=5 it lies in L-infinity. Source matching and one-sided
bounds are retained as predecessor inputs, with no measurability premise. -/
theorem h4Glue_cone_weak_Lp_of_fourth_inputs {n : ℕ} {V0 ε : ℝ} {φbg : ℝ × ℝ → ℝ}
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
    let a := -|Elem.uEps ε|^(1/(2*(n:ℝ)))
    let I := forwardConeInterval n V0 ε
    let g := iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) I
    let g' := iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) I
    AbsolutelyContinuousOnInterval g a V0 ∧
    (∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ I → ψ a=0 → ψ V0=0 →
      (∫ x in a..V0, g x*derivWithin ψ I x) = -(∫ x in a..V0, g' x*ψ x)) ∧
    (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemLp g' (ENNReal.ofReal p) (volume.restrict I)) ∧
    (n≠4 → MemLp g' ⊤ (volume.restrict I)) := by
  dsimp only
  let a := -|Elem.uEps ε|^(1/(2*(n:ℝ)))
  let I := forwardConeInterval n V0 ε
  let g := iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) I
  let g' := iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) I
  have ha : a < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg hε).ne) _)
  have hg : ContinuousOn g (Icc a V0) :=
    hφ.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc (ha.trans hV0))
  have hd' : ∀ x ∈ Ioo a V0, x ≠ 0 → HasDerivAt g (g' x) x := by
    intro x hx hx0
    exact (hd x ⟨hx.1.le,hx.2.le⟩ hx0).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  obtain ⟨C,hC,hb⟩ := hbound
  by_cases hn : n=4
  · have he : forwardHolderExponent n-1 = -(9/23:ℝ) := by simp [forwardHolderExponent,hn]; norm_num
    have hmajor : ∀ x ∈ Icc a V0, x ≠ 0 → |g' x| ≤ C*(1+|x|^(-(9/23:ℝ))) := by
      intro x hx hx0
      simpa only [he] using hb x hx hx0
    obtain ⟨hac,hweak,hLp⟩ := h4Glue_acPasting_n4 ha hV0 hC hg hd' hmajor
    exact ⟨hac,hweak,fun _ => hLp,fun hne => False.elim (hne hn)⟩
  · have he : forwardHolderExponent n-1=0 := by simp [forwardHolderExponent,hn]
    have hmajor : ∀ x ∈ Icc a V0, x ≠ 0 → |g' x| ≤ 2*C := by
      intro x hx hx0
      have hh := hb x hx hx0
      rw [he,Real.rpow_zero] at hh
      linarith
    obtain ⟨hac,hweak,hLp⟩ := h4Glue_acPasting_bounded ha hV0 (by positivity) hg hd' hmajor
    exact ⟨hac,hweak,fun heq => False.elim (hn heq),fun _ => hLp⟩

end CriticalCollapse.Upg277
