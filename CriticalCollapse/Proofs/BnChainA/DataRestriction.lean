module

public import CriticalCollapse.Proofs.BnChainA.EdgeDataLimit

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology

/-- Graph node BNC09-Rp-LOC#limit-c3, common-width restriction
: the prescribed Ck norm decreases
when the closed cone interval is restricted to the already chosen
smaller common width. Frozen one-sided derivatives agree at endpoints. -/
theorem bnc09RpLoc_ckNorm_restrict {η H : ℝ} (hη : 0 < η) (hηH : η ≤ H)
    {k : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc 0 H)) :
    YClass.ckNorm k η f ≤ YClass.ckNorm k H f := by
  have hsub : Icc (0:ℝ) η ⊆ Icc 0 H := fun x hx => ⟨hx.1,hx.2.trans hηH⟩
  apply YClass.ckNorm_le YClass.ckNorm_nonneg
  intro j hj x hx
  change |iteratedFDerivWithin ℝ j f (Icc 0 η) x (fun _ => (1:ℝ))| ≤ _
  rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hη)
    (uniqueDiffOn_Icc (hη.trans_le hηH)) (hf.of_le (by exact_mod_cast hj)) hx]
  exact YClass.abs_le_ckNorm hf hj (hsub hx)

/-- Graph node BNC09-Rp-LOC#limit-c3, restriction of the actual
step-1 data convergence to eta3.
The smaller width is fixed before the approximation sequence. -/
theorem bnc09RpLoc_ckNorm_restrict_limit {η H : ℝ} (hη : 0 < η) (hηH : η ≤ H)
    {k : ℕ} {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) (Icc 0 H))
    (hf : ContDiffOn ℝ k f (Icc 0 H))
    (hl : Tendsto (fun n => YClass.ckNorm k H (fn n-f)) atTop (𝓝 0)) :
    Tendsto (fun n => YClass.ckNorm k η (fn n-f)) atTop (𝓝 0) := by
  exact squeeze_zero (fun _ => YClass.ckNorm_nonneg)
    (fun n => bnc09RpLoc_ckNorm_restrict hη hηH ((hfn n).sub hf)) hl

end CriticalCollapse.BnChainA
