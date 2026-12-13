module

public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph node COV-CUTm (vii) (COVERING L.292): BN-05's C4 radius,
C3 scalar and positive within-interval derivative give the increasing
bijection and C3 area datum. The margin makes the outer radial endpoint
an interior point of the perturbed cone image. No regularity of an inverse
is assumed. -/
theorem covCutm_parametrization_of_inputs {a Vsharp rIn mu : ℝ} {re scalar : ℝ → ℝ}
    (ha : a < Vsharp) (hrIn : 0 < rIn) (hmu : 0 < mu)
    (hBN05 : ContDiffOn ℝ 4 re (Icc a Vsharp) ∧
      ContDiffOn ℝ 3 scalar (Icc a Vsharp) ∧
      ∀ V ∈ Icc a Vsharp, 0 < derivWithin re (Icc a Vsharp) V)
    (hCentre : re a = 0) (hmargin : rIn + mu ≤ re Vsharp) :
    ContDiffOn ℝ 4 re (Icc a Vsharp) ∧ StrictMonoOn re (Icc a Vsharp) ∧
    BijOn re (Icc a Vsharp) (Icc 0 (re Vsharp)) ∧
    Icc 0 (rIn + mu) ⊆ Icc 0 (re Vsharp) ∧
    ContDiffOn ℝ 4 (Function.invFunOn re (Icc a Vsharp)) (Icc 0 (re Vsharp)) ∧
    ContDiffOn ℝ 3 (fun rho => scalar (Function.invFunOn re (Icc a Vsharp) rho)) (Icc 0 rIn) ∧
    rIn ∈ interior (Icc 0 (re Vsharp)) := by
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc ⟨a, ⟨le_rfl, ha.le⟩, Vsharp, ⟨ha.le, le_rfl⟩, ha.ne⟩
    hBN05.1 (by norm_num) hBN05.2.2
  have himage : re '' Icc a Vsharp = Icc 0 (re Vsharp) := by
    rw [hBN05.1.continuousOn.image_Icc_of_monotoneOn ha.le hd.strictMonoOn.monotoneOn, hCentre]
  have hinv : ContDiffOn ℝ 4 (Function.invFunOn re (Icc a Vsharp)) (Icc 0 (re Vsharp)) := by
    rw [← himage]
    exact hd.contDiffOn_inv
  have hsub : Icc 0 rIn ⊆ re '' Icc a Vsharp := by
    rw [himage]
    exact Icc_subset_Icc le_rfl (by linarith)
  refine ⟨hBN05.1, hd.strictMonoOn, ?_, Icc_subset_Icc le_rfl hmargin, hinv, ?_, ?_⟩
  · rw [← himage]
    exact ⟨hd.mapsTo, hd.strictMonoOn.injOn, surjOn_image _ _⟩
  · exact hBN05.2.1.comp ((hd.contDiffOn_inv.of_le (by norm_num)).mono hsub)
      (fun rho hrho => hd.mapsTo_inv (hsub hrho))
  · rw [interior_Icc]
    exact ⟨hrIn, by linarith⟩

end CriticalCollapse.CovRootB
