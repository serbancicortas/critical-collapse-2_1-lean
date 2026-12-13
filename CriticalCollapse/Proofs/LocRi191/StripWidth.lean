module

public import CriticalCollapse.Proofs.GtChain176.ThinStrip

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set Goursat GtCore148 Gt10Fix169

/-- Graph node GT-23#stepping-bootstrap:
the four tangential C¹ edge controls bound the exact data norm used by GT-11. -/
theorem gt23_dataNorm_upper {u₀ u₁ v₀ v₁ C : ℝ} {XB XL : ℝ → ℝ × ℝ × ℝ}
    (hB : ∀ u ∈ uIcc u₀ u₁, ‖XB u‖ ≤ C)
    (hBd : ∀ u ∈ uIcc u₀ u₁, ‖derivWithin XB (uIcc u₀ u₁) u‖ ≤ C)
    (hL : ∀ v ∈ uIcc v₀ v₁, ‖XL v‖ ≤ C)
    (hLd : ∀ v ∈ uIcc v₀ v₁, ‖derivWithin XL (uIcc v₀ v₁) v‖ ≤ C) :
    gt10DataNorm u₀ u₁ v₀ v₁ XB XL ≤ C := by
  apply csSup_le
  · exact ⟨‖XB u₀‖,Or.inl (Or.inl (Or.inl ⟨u₀,left_mem_uIcc,rfl⟩))⟩
  · intro x hx
    rcases hx with ((hx | hx) | hx) | hx
    · obtain ⟨u,hu,rfl⟩ := hx; exact hB u hu
    · obtain ⟨u,hu,rfl⟩ := hx; exact hBd u hu
    · obtain ⟨v,hv,rfl⟩ := hx; exact hL v hv
    · obtain ⟨v,hv,rfl⟩ := hx; exact hLd v hv

/-- Graph node GT-23#stepping-bootstrap:
a positive common strip width is chosen from the numerical C¹ control C,
the long-side bound L, |Lambda| and the radius gap, before k and the data.
Every source-admissible edge pair with these bounds has the GT-11 solution
on any short strip of this width. -/
theorem gt23_uniform_goursat_width (Λ r₀ L C : ℝ) (hr₀ : 0 < r₀)
    (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ h > 0, ∀ (k : ℕ), 2 ≤ k → ∀ (u₀ u₁ v₀ v₁ : ℝ) (XB XL : ℝ → ℝ × ℝ × ℝ),
      u₀ ≠ u₁ → v₀ ≠ v₁ → XB u₀ = XL v₀ →
      (∀ v ∈ uIcc v₀ v₁, r₀ ≤ (XL v).1) →
      ContDiffOn ℝ k XB (uIcc u₀ u₁) → ContDiffOn ℝ k XL (uIcc v₀ v₁) →
      ContDiffOn ℝ (k+1:ℕ) (fun u => (XB u).1) (uIcc u₀ u₁) →
      ContDiffOn ℝ (k+1:ℕ) (fun v => (XL v).1) (uIcc v₀ v₁) →
      (∀ u ∈ uIcc u₀ u₁, edgeRay (uIcc u₀ u₁) XB u = 0) →
      (∀ v ∈ uIcc v₀ v₁, edgeRay (uIcc v₀ v₁) XL v = 0) →
      |v₁-v₀| ≤ L → gt10DataNorm u₀ u₁ v₀ v₁ XB XL ≤ C → |u₁-u₀| ≤ h →
      ∃ Y : ℝ × ℝ → ℝ × ℝ × ℝ,
        IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
          (fun p => Real.exp (Y p).2.1) (fun p => (Y p).1) (fun p => (Y p).2.2) ∧
        (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀/2 ≤ (Y p).1) ∧
        (∀ v ∈ uIcc v₀ v₁, Y (u₀,v) = XL v) ∧
        (∀ u ∈ uIcc u₀ u₁, Y (u,v₀) = XB u) := by
  let h := aStarGT10 |Λ| (r₀/2) L C
  have hh : 0 < h := aStarGT10_pos (abs_nonneg Λ) (by linarith) hL hC
  refine ⟨h,hh,?_⟩
  intro k hk u₀ u₁ v₀ v₁ XB XL hu hv hcorner hrdata hXB hXL hrB hrL hRayB hRayL hlong hnorm hshort
  have hn := (gt10DataNorm_facts hu hv hk hXB hXL).1
  have hmono : h ≤ aStarGT10 |Λ| (r₀/2) |v₁-v₀| (gt10DataNorm u₀ u₁ v₀ v₁ XB XL) :=
    aStarGT10_mono le_rfl (abs_nonneg Λ) le_rfl (by linarith) hlong (abs_nonneg _) hnorm hn
  obtain ⟨a,ha,heq,-,hget⟩ := GtChain176.gt11 hu hv (show 0 < r₀/2 by linarith) hcorner
    (fun v hv => by have hh := hrdata v hv; linarith) k hk hXB hXL hrB hrL hRayB hRayL
  have hwidth : |u₁-u₀| ≤ a := by rw [heq]; exact hshort.trans hmono
  obtain ⟨Y,hY,hpos,hYL,hYB,-⟩ := hget hwidth
  exact ⟨Y,hY,hpos,hYL,hYB⟩

end CriticalCollapse.LocRi191
