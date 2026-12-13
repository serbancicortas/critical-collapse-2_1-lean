module

public import CriticalCollapse.Proofs.B0x287.GlueDerivative

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0x287

/-- Graph node B0-SOL#glue-across-C,
pasting step: matching multilinear jets on the common edge gives classical
regularity on the union. The separation assumptions say that each source
side is relatively closed in their union, as for the two sides of C. -/
theorem glue_contDiffOn_union {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D1 D2 : Set E} (hD1 : UniqueDiffOn ℝ D1) (hD2 : UniqueDiffOn ℝ D2)
    (hsep1 : ∀ x ∈ D1, x ∉ D2 → x ∉ closure D2)
    (hsep2 : ∀ x ∈ D2, x ∉ D1 → x ∉ closure D1) (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F},
      ContDiffOn ℝ k f D1 → ContDiffOn ℝ k f D2 →
      (∀ x ∈ D1, x ∈ D2 → ∀ j ≤ k,
        iteratedFDerivWithin ℝ j f D1 x = iteratedFDerivWithin ℝ j f D2 x) →
      ContDiffOn ℝ k f (D1 ∪ D2) := by
  have hU : UniqueDiffOn ℝ (D1 ∪ D2) := by
    intro x hx
    rcases hx with hx | hx
    · exact (hD1 x hx).mono subset_union_left
    · exact (hD2 x hx).mono subset_union_right
  induction k with
  | zero =>
    intro F _ _ f hf1 hf2 _
    simp only [CharP.cast_eq_zero, contDiffOn_zero] at hf1 hf2 ⊢
    intro x hx
    rcases hx with hx | hx
    · refine (hf1 x hx).union ?_
      by_cases hx2 : x ∈ D2
      · exact hf2 x hx2
      · exact continuousWithinAt_of_notMem_closure (hsep1 x hx hx2)
    · refine ContinuousWithinAt.union ?_ (hf2 x hx)
      by_cases hx1 : x ∈ D1
      · exact hf1 x hx1
      · exact continuousWithinAt_of_notMem_closure (hsep2 x hx hx1)
  | succ k ih =>
    intro F _ _ f hf1 hf2 hjets
    have hdiff1 := hf1.differentiableOn (by simp)
    have hdiff2 := hf2.differentiableOn (by simp)
    have he : ∀ x ∈ D1, x ∈ D2 → fderivWithin ℝ f D1 x = fderivWithin ℝ f D2 x := by
      intro x hx1 hx2
      apply ContinuousLinearMap.ext
      intro v
      have hh := congrArg (fun M => M (fun _ => v)) (hjets x hx1 hx2 1 (by omega))
      simpa only [iteratedFDerivWithin_one_apply (hD1 x hx1),
        iteratedFDerivWithin_one_apply (hD2 x hx2)] using hh
    have hd1 : ∀ x ∈ D1, HasFDerivWithinAt f (fderivWithin ℝ f D1 x) (D1 ∪ D2) x := by
      intro x hx1
      refine (hdiff1 x hx1).hasFDerivWithinAt.union ?_
      by_cases hx2 : x ∈ D2
      · rw [he x hx1 hx2]
        exact (hdiff2 x hx2).hasFDerivWithinAt
      · exact HasFDerivWithinAt.of_notMem_closure (hsep1 x hx1 hx2)
    have hd2 : ∀ x ∈ D2, HasFDerivWithinAt f (fderivWithin ℝ f D2 x) (D1 ∪ D2) x := by
      intro x hx2
      refine HasFDerivWithinAt.union ?_ (hdiff2 x hx2).hasFDerivWithinAt
      by_cases hx1 : x ∈ D1
      · rw [← he x hx1 hx2]
        exact (hdiff1 x hx1).hasFDerivWithinAt
      · exact HasFDerivWithinAt.of_notMem_closure (hsep2 x hx2 hx1)
    have hfd1 : EqOn (fderivWithin ℝ f (D1 ∪ D2)) (fderivWithin ℝ f D1) D1 :=
      fun x hx => (hd1 x hx).fderivWithin (hU x (Or.inl hx))
    have hfd2 : EqOn (fderivWithin ℝ f (D1 ∪ D2)) (fderivWithin ℝ f D2) D2 :=
      fun x hx => (hd2 x hx).fderivWithin (hU x (Or.inr hx))
    have hdf : DifferentiableOn ℝ f (D1 ∪ D2) := by
      intro x hx
      rcases hx with hx | hx
      · exact (hd1 x hx).differentiableWithinAt
      · exact (hd2 x hx).differentiableWithinAt
    have hc1 : ContDiffOn ℝ k (fderivWithin ℝ f D1) D1 :=
      hf1.fderivWithin hD1 (by norm_cast)
    have hc2 : ContDiffOn ℝ k (fderivWithin ℝ f D2) D2 :=
      hf2.fderivWithin hD2 (by norm_cast)
    have hdc : ContDiffOn ℝ k (fderivWithin ℝ f (D1 ∪ D2)) (D1 ∪ D2) := by
      apply ih (hc1.congr hfd1) (hc2.congr hfd2)
      intro x hx1 hx2 j hj
      rw [iteratedFDerivWithin_congr hfd1 hx1 j, iteratedFDerivWithin_congr hfd2 hx2 j]
      exact glue_fderivJets hD1 hD2 hx1 hx2 (hjets x hx1 hx2) j hj
    have hh : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f (D1 ∪ D2) :=
      (contDiffOn_succ_iff_fderivWithin hU).2 ⟨hdf, by simp, hdc⟩
    exact_mod_cast hh

end CriticalCollapse.B0ChainA
