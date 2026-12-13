module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

@[expose] public section
namespace CriticalCollapse.Prio9
open Set MeasureTheory

/-- Graph node BN-07, datum preparation: every finite-order classical datum on a nondegenerate closed
interval has a globally Ck representative with exactly the same values.
The proof extends the top derivative continuously and integrates back;
global differentiability of the original representative is not assumed. -/
theorem bn07_finiteDatumExtension {b c : ℝ} (hbc : b < c) (n : ℕ)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ n a (Icc b c)) :
    ∃ A : ℝ → ℝ, ContDiff ℝ n A ∧ EqOn A a (Icc b c) := by
  induction n generalizing a with
  | zero =>
    let A := fun t => a (max b (min c t))
    have hm : MapsTo (fun t => max b (min c t)) univ (Icc b c) := by
      intro t _
      exact ⟨le_max_left _ _,max_le hbc.le (min_le_left _ _)⟩
    have hc : Continuous A := ha.continuousOn.comp_continuous (by fun_prop)
      (fun t => hm (mem_univ t))
    refine ⟨A,contDiff_zero.mpr hc,?_⟩
    intro t ht
    simp only [A,min_eq_right ht.2,max_eq_right ht.1]
  | succ n ih =>
    have hs : UniqueDiffOn ℝ (Icc b c) := uniqueDiffOn_Icc hbc
    have hd : ContDiffOn ℝ n (derivWithin a (Icc b c)) (Icc b c) :=
      (contDiffOn_succ_iff_derivWithin hs).mp (by simpa using ha) |>.2.2
    obtain ⟨g,hg,eqg⟩ := ih hd
    let A := fun t => a b + ∫ s in b..t, g s
    have dA (t : ℝ) : HasDerivAt A (g t) t := by
      exact (intervalIntegral.integral_hasDerivAt_right
        (hg.continuous.intervalIntegrable b t)
        (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt).const_add (a b)
    have hA : ContDiff ℝ (n+1 : ℕ) A := by
      apply (contDiff_succ_iff_deriv (n := (n : ℕ))).mpr
      refine ⟨fun t => (dA t).differentiableAt,by simp,?_⟩
      have he : deriv A=g := funext (fun t => (dA t).deriv)
      rwa [he]
    refine ⟨A,hA,?_⟩
    intro t ht
    have hsub : Icc b t ⊆ Icc b c := Icc_subset_Icc le_rfl ht.2
    have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (ha.continuousOn.mono hsub) (f' := g) (fun x hx => ?_)
      (hg.continuous.intervalIntegrable b t)
    · dsimp [A]
      rw [hh]
      ring
    · have hxi : x ∈ Ioo b c := ⟨hx.1,hx.2.trans_le ht.2⟩
      have hdx := ha.differentiableOn (by norm_num) x (Ioo_subset_Icc_self hxi)
      rw [eqg (Ioo_subset_Icc_self hxi)]
      exact (hdx.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hxi.1 hxi.2)).hasDerivWithinAt

end CriticalCollapse.Prio9
