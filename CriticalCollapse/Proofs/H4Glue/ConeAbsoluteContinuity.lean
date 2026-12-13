module

public import CriticalCollapse.Proofs.H4Glue.ConeDerivative
public import CriticalCollapse.Proofs.H4Glue.Pasting

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory Filter Topology CextO
open scoped ENNReal

/-- Graph node H4-GLUE#ac-pasting (H4-CHECK L253–260): absolute
continuity, the weak fourth derivative, sharp finite Lp and the bounded
branch follow for the actual scalar cone jets. One-sided C4 and matching
C3 derive the derivative identities; no extra compatibility hypothesis
is assumed. Fourth jets on the two closed source intervals transfer to
the full interval by locality away from zero. -/
theorem h4Glue_acPasting_cone_of_inputs {n : ℕ} {a b : ℝ} {f : ℝ → ℝ}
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
    AbsolutelyContinuousOnInterval g a b ∧
    (∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ (Icc a b) → ψ a=0 → ψ b=0 →
      (∫ x in a..b, g x*derivWithin ψ (Icc a b) x) = -(∫ x in a..b, g4 x*ψ x)) ∧
    MemLp g4 2 (volume.restrict (Icc a b)) ∧
    (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 →
      MemLp g4 (ENNReal.ofReal p) (volume.restrict (Icc a b))) ∧
    (n≠4 → MemLp g4 ⊤ (volume.restrict (Icc a b))) := by
  have hjet {J K : Set ℝ} {x : ℝ} (he : J =ᶠ[𝓝 x] K) :
      iteratedDerivWithin 4 f J x = iteratedDerivWithin 4 f K x :=
    congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => ℝ) ℝ => M (fun _ => 1))
      (iteratedFDerivWithin_congr_set (𝕜 := ℝ) he 4)
  apply h4Glue_acPasting_of_inputs ha hb
    (hB0JET.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc (ha.trans hb)))
    (h4Glue_fourth_derivative ha hb hB0IN41 hH4EXT_regular)
  · obtain ⟨C,hC,h⟩ := hH4RII
    refine ⟨C,hC,?_⟩
    intro x hx
    have he : Icc a 0 =ᶠ[𝓝 x] Icc a b := by
      filter_upwards [Iio_mem_nhds hx.2] with y hy
      apply propext
      exact ⟨fun h => ⟨h.1,hy.le.trans hb.le⟩,fun h => ⟨h.1,hy.le⟩⟩
    rw [← hjet he]
    exact h x hx
  · obtain ⟨C,hC,h⟩ := hH4EXT
    refine ⟨C,hC,?_⟩
    intro x hx
    have he : Icc 0 b =ᶠ[𝓝 x] Icc a b := by
      filter_upwards [Ioi_mem_nhds hx.1] with y hy
      apply propext
      exact ⟨fun h => ⟨ha.le.trans h.1,h.2⟩,fun h => ⟨hy.le,h.2⟩⟩
    rw [← hjet he]
    exact h x hx

end CriticalCollapse.H4Glue
