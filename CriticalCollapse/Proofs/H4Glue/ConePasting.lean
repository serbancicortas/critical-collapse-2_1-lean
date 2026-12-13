module

public import CriticalCollapse.Proofs.H4Glue.Pasting

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory Filter Topology CextO
open scoped ENNReal

/-- Graph node H4-GLUE (H4-CHECK L247–262): the actual scalar
cone trace has the full gluing conclusion. Matching C3, interior C4,
and the recovered exterior C4 supply continuity, one-sided C1 and the
fourth-jet derivative identities internally. Only the two named
predecessor pointwise bounds are left as estimate inputs. All jets are
taken within the indicated closed intervals, including both endpoints. -/
theorem h4Glue_cone_of_inputs {n : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hB0JET : ContDiffOn ℝ 3 f (Icc a b))
    (hB0IN41 : ContDiffOn ℝ 4 f (Ico a 0))
    (hH4EXT_regular : ContDiffOn ℝ 4 f (Icc 0 b))
    (hH4RII : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ico a 0,
      |iteratedDerivWithin 4 f (Icc a 0) x| ≤ C*(1+|x|^(forwardHolderExponent n-1)))
    (hH4EXT : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioc 0 b,
      |iteratedDerivWithin 4 f (Icc 0 b) x| ≤ C) :
    let g := iteratedDerivWithin 3 f (Icc a b)
    let g4 := iteratedDerivWithin 4 f (Icc a b)
    ContinuousOn g (Icc a b) ∧
    ContDiffOn ℝ 1 g (Ico a 0) ∧ ContDiffOn ℝ 1 g (Icc 0 b) ∧
    AbsolutelyContinuousOnInterval g a b ∧
    MemLp g4 2 (volume.restrict (Icc a b)) ∧
    (n≠4 → MemLp g4 ⊤ (volume.restrict (Icc a b))) ∧
    (∃ K : ℝ, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |g x-g y| ≤ K*|x-y|^forwardHolderExponent n) ∧
    (∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ (Icc a b) → ψ a=0 → ψ b=0 →
      (∫ x in a..b, g x*derivWithin ψ (Icc a b) x) = -(∫ x in a..b, g4 x*ψ x)) := by
  have hab : a < b := ha.trans hb
  have hJ : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hnset {x : ℝ} (hx : x < 0) : Ico a 0 =ᶠ[𝓝 x] Icc a b := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    apply propext
    exact ⟨fun h => ⟨h.1,hy.le.trans hb.le⟩,fun h => ⟨h.1,hy⟩⟩
  have hpset {x : ℝ} (hx : 0 < x) : Icc 0 b =ᶠ[𝓝 x] Icc a b := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    apply propext
    exact ⟨fun h => ⟨ha.le.trans h.1,h.2⟩,fun h => ⟨hy.le,h.2⟩⟩
  have hjet {J K : Set ℝ} {x : ℝ} (he : J =ᶠ[𝓝 x] K) (j : ℕ) :
      iteratedDerivWithin j f J x = iteratedDerivWithin j f K x :=
    congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ) ℝ => M (fun _ => 1))
      (iteratedFDerivWithin_congr_set (𝕜 := ℝ) he j)
  have hneg : ContDiffOn ℝ 1 (iteratedDerivWithin 3 f (Icc a b)) (Ico a 0) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
      (uniqueDiffOn_Ico a 0)).1 hB0IN41).2.congr
      (fun x hx => (hjet (hnset hx.2) 3).symm)
  have hpos : ContDiffOn ℝ 1 (iteratedDerivWithin 3 f (Icc a b)) (Icc 0 b) := by
    have he : EqOn (iteratedDerivWithin 3 f (Icc a b))
        (iteratedDerivWithin 3 f (Icc 0 b)) (Icc 0 b) := by
      intro x hx
      exact (congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ℝ) ℝ => M (fun _ => 1))
        (iteratedFDerivWithin_subset
          (show Icc (0:ℝ) b ⊆ Icc a b from fun y hy => ⟨ha.le.trans hy.1,hy.2⟩)
          (uniqueDiffOn_Icc hb) hJ hB0JET hx)).symm
    exact ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
      (uniqueDiffOn_Icc hb)).1 hH4EXT_regular).2.congr he
  have hd : ∀ x ∈ Icc a b, x ≠ 0 →
      HasDerivWithinAt (iteratedDerivWithin 3 f (Icc a b))
        (iteratedDerivWithin 4 f (Icc a b) x) (Icc a b) x := by
    intro x hx hx0
    have hf4 : ContDiffWithinAt ℝ 4 f (Icc a b) x := by
      by_cases hxneg : x < 0
      · exact (hB0IN41 x ⟨hx.1,hxneg⟩).congr_set (hnset hxneg)
      · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hxneg) (Ne.symm hx0)
        exact (hH4EXT_regular x ⟨hxpos.le,hx.2⟩).congr_set (hpset hxpos)
    have hdiff := hf4.differentiableWithinAt_iteratedDerivWithin
      (by norm_num : (3:WithTop ℕ∞) < 4) (by simpa only [insert_eq_of_mem hx] using hJ)
    simpa only [iteratedDerivWithin_succ] using hdiff.hasDerivWithinAt
  apply h4Glue_of_inputs ha hb
    (hB0JET.continuousOn_iteratedDerivWithin (by norm_num) hJ) hneg hpos hd
  · obtain ⟨C,hC,h⟩ := hH4RII
    refine ⟨C,hC,?_⟩
    intro x hx
    have he : Icc a 0 =ᶠ[𝓝 x] Icc a b := by
      filter_upwards [Iio_mem_nhds hx.2] with y hy
      apply propext
      exact ⟨fun h => ⟨h.1,hy.le.trans hb.le⟩,fun h => ⟨h.1,hy.le⟩⟩
    rw [← hjet he 4]
    exact h x hx
  · obtain ⟨C,hC,h⟩ := hH4EXT
    refine ⟨C,hC,?_⟩
    intro x hx
    rw [← hjet (hpset hx.1) 4]
    exact h x hx

end CriticalCollapse.H4Glue
