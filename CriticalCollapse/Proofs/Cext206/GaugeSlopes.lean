module

public import CriticalCollapse.Proofs.Cext206.GaugeGeometry

@[expose] public section
namespace CriticalCollapse.Cext206.Gauge3
open Set DoubleNull

/-- Graph node CTX-GC, qualitative finite-gauge helper: compactness of the actual gauge interval provides
positive two-sided slope constants. This helper asserts no uniformity
in the gauge; quantitative persistence uses the source K bounds instead. -/
theorem ctxGc_compact_slopes {G Gi : ℝ → ℝ} {a b : ℝ} {I' : Set ℝ}
    (hG : IsIncrDiffeoOn 3 G Gi (Icc a b) I') :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc a b,
      c ≤ derivWithin G (Icc a b) x ∧ derivWithin G (Icc a b) x ≤ c⁻¹ := by
  let f := derivWithin G (Icc a b)
  have hf : ContinuousOn f (Icc a b) := (hG.contDiffOn_derivWithin).continuousOn
  have hp : ∀ x ∈ Icc a b, 0 < f x := fun x hx => hG.derivWithin_pos (by norm_num) hx
  have hc : ContinuousOn (fun x => f x+(f x)⁻¹) (Icc a b) :=
    hf.add (hf.inv₀ (fun x hx => (hp x hx).ne'))
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc
  let A := max 1 B
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨A⁻¹,inv_pos.mpr hA,?_⟩
  intro x hx
  have hb : f x+(f x)⁻¹ ≤ A := (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  have hfi : 0 < (f x)⁻¹ := inv_pos.mpr (hp x hx)
  have h1 : f x ≤ A := by linarith
  have h2 : (f x)⁻¹ ≤ A := by linarith [hp x hx]
  exact ⟨(inv_le_comm₀ hA (hp x hx)).mpr h2,by simpa only [inv_inv] using h1⟩

end CriticalCollapse.Cext206.Gauge3
