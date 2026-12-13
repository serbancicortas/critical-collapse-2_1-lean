module

public import CriticalCollapse.Proofs.Mgi284.H2Bulk

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L509–516: absolute integrated
error is bounded by its absolute-density bulk on the actual truncation. -/
theorem mgH2_iterated_abs {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (bondiImage D r a)) :
    |∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, F (s,y)| ≤
    ∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, |F (s,y)| := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hs01 := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
    ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hi := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hF (fun _ _ _ => rfl)
  have hai := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hF.abs (fun _ _ _ => rfl)
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  have hh := intervalIntegral.integral_mono_on hs01 hi.norm hai (fun s hs => ?_)
  swap
  · obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    simpa only [Real.norm_eq_abs] using
      (intervalIntegral.abs_integral_le_integral_abs (μ := volume) (hR.1 t ht).2.1 (f := fun y => F (uB D r t,y)))
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hs01
    (f := fun s => ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, F (s,y))
  exact habs.trans (by simpa only [Real.norm_eq_abs] using hh)

end CriticalCollapse.Mgi284
