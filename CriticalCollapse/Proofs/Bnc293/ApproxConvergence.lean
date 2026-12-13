module

public import CriticalCollapse.Proofs.Bnc293.ApproxProduct

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Finset Filter Topology

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the cutoff error tends to zero in the full C^k norm when exactly the jets
through order k vanish. The cutoff scales may be any positive sequence
tending to zero; no extra datum regularity is used. -/
theorem bnc09RpLoc_cutoff_product_tendsto {H : ℝ} (hH : 0 < H) {k : ℕ}
    {χ f : ℝ → ℝ} (hχ : ContDiff ℝ k χ) (htail : ∀ x ≥ (2 : ℝ), χ x = 0)
    (hf : ContDiffOn ℝ k f (Icc 0 H))
    (hz : ∀ i ≤ k, iteratedDerivWithin i f (Icc 0 H) 0 = 0)
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρlim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n => YClass.ckNorm k H (fun x => χ (x/ρ n)*f x)) atTop (𝓝 0) := by
  obtain ⟨K,hK,hχK⟩ := bnc09RpLoc_cutoff_jet_bound hχ
  let A : ℝ := K*(4 : ℝ)^k
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply Metric.tendsto_nhds.mpr
  intro e he
  let e' : ℝ := e/(A+1)
  have he' : 0 < e' := by dsimp [e']; positivity
  obtain ⟨δ,hδ,hδH,hsmall⟩ := bnc09RpLoc_small_zero_jets hH hf hz he'
  have hrange : ∀ᶠ n in atTop, ρ n < min (δ/2) 1 :=
    hρlim.eventually (eventually_lt_nhds (lt_min (by positivity) (by norm_num)))
  filter_upwards [hrange] with n hn
  have hδρ : 2*ρ n ≤ δ := by have := hn.trans_le (min_le_left _ _); linarith
  have hbound := bnc09RpLoc_cutoff_product_bound hH (hρ n)
    ((hn.trans_le (min_le_right _ _)).le) (hδρ.trans hδH) hK he'.le hχ htail hχK hf
    (fun x hx j hj => hsmall x ⟨hx.1,hx.2.trans hδρ⟩ j hj)
  have hsmallA : K*e'*(4 : ℝ)^k < e := by
    calc
      K*e'*(4 : ℝ)^k = A*e' := by dsimp [A]; ring
      _ < e := by
        dsimp only [e']
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < A+1)]
        nlinarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg YClass.ckNorm_nonneg]
  exact hbound.trans_lt hsmallA

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the source C^k norm is unchanged by a sign. -/
theorem bnc09RpLoc_ckNorm_neg (k : ℕ) (H : ℝ) (f : ℝ → ℝ) :
    YClass.ckNorm k H (fun x => -f x) = YClass.ckNorm k H f := by
  unfold YClass.ckNorm YClass.ckSet
  simp only [iteratedDerivWithin_fun_neg,abs_neg]

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the actual cutoff datum converges in C^k to the prescribed cone datum under
the exact order-k jet agreement. This applies at k=3 for phi and k=4 for r. -/
theorem bnc09RpLoc_cutoff_data_tendsto {H : ℝ} (hH : 0 < H) {k : ℕ}
    {χ f s : ℝ → ℝ} (hχ : ContDiff ℝ k χ) (htail : ∀ x ≥ (2 : ℝ), χ x = 0)
    (hf : ContDiffOn ℝ k f (Icc 0 H)) (hs : ContDiffOn ℝ k s (Icc 0 H))
    (hjets : ∀ i ≤ k, iteratedDerivWithin i f (Icc 0 H) 0 =
      iteratedDerivWithin i s (Icc 0 H) 0)
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρlim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n => YClass.ckNorm k H
      (fun x => coneCutoffApprox χ (ρ n) f s x-f x)) atTop (𝓝 0) := by
  have hz : ∀ i ≤ k, iteratedDerivWithin i (fun x => f x-s x) (Icc 0 H) 0 = 0 := by
    intro i hi
    change iteratedDerivWithin i (f-s) (Icc 0 H) 0 = 0
    rw [iteratedDerivWithin_sub (show (0 : ℝ) ∈ Icc 0 H from ⟨le_rfl,hH.le⟩)
      (uniqueDiffOn_Icc hH) ((hf.of_le (by exact_mod_cast hi)) _ ⟨le_rfl,hH.le⟩)
      ((hs.of_le (by exact_mod_cast hi)) _ ⟨le_rfl,hH.le⟩),hjets i hi,sub_self]
  have ht := bnc09RpLoc_cutoff_product_tendsto hH hχ htail (hf.sub hs) hz hρ hρlim
  have he (n : ℕ) : (fun x => coneCutoffApprox χ (ρ n) f s x-f x) =
      (fun x => -(χ (x/ρ n)*(f x-s x))) := by
    funext x
    unfold coneCutoffApprox
    ring
  simpa only [he, bnc09RpLoc_ckNorm_neg] using ht

end CriticalCollapse.Bnc293
