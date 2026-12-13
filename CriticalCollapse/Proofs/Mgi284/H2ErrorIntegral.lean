module

public import CriticalCollapse.Proofs.Mgi284.WeightedCalculus

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L487–516: the integrated
sum of the four continuous error densities is at most the sum of their absolute
integrals. Integrability on the physical generator truncation is proved. -/
theorem mgH2_error_integral_le {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩)
    {f1 f2 f3 f4 : ℝ × ℝ → ℝ}
    (hc1 : ContinuousOn f1 (bondiImage D r a)) (hc2 : ContinuousOn f2 (bondiImage D r a))
    (hc3 : ContinuousOn f3 (bondiImage D r a)) (hc4 : ContinuousOn f4 (bondiImage D r a)) :
    let I := fun f : ℝ × ℝ → ℝ => ∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, f (s,y)
    I (fun q => f1 q + f2 q + f3 q + f4 q) ≤ |I f1| + |I f2| + |I f3| + |I f4| := by
  dsimp only
  have h12 := mgH1Imp_weighted_bulk_linear hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (ρ := 0) (by norm_num) hc1 hc2 1 1
  have h123 := mgH1Imp_weighted_bulk_linear hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (ρ := 0) (by norm_num) (hc1.add hc2) hc3 1 1
  have h1234 := mgH1Imp_weighted_bulk_linear hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (ρ := 0) (by norm_num) ((hc1.add hc2).add hc3) hc4 1 1
  simp only [neg_zero,Real.rpow_zero,one_mul] at h12 h123 h1234
  simp only [Pi.add_apply] at h123 h1234
  rw [h1234,h123,h12]
  exact add_le_add (add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _)) (le_abs_self _)

end CriticalCollapse.Mgi284
