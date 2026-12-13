module

public import CriticalCollapse.Proofs.Mgi284.H2Bulk
public import CriticalCollapse.Proofs.Mgi284.H2BulkCross

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L511: the weighted mixed bulk
bound from its radial energy bound; the source power bulk is discharged. -/
theorem mgH2_bulk_cross_energy_of_inputs {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) (hρ : 0 ≤ ρ)
    {f : ℝ × ℝ → ℝ} {L E : ℝ} (hf : ContinuousOn f (bondiImage D r a))
    (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hbulk : (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y * f (s,y) ^ 2) ≤
        L * r (u₀,a) * E ^ 2) :
    (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (1 + ρ) * |f (s,y)|) ≤
      Real.sqrt L * r (u₀,a) ^ (2 + ρ) * E := by
  let rs := r (u₀,a)
  have hrs : 0 < rs := hr₁.1.trans_le hr₁.2
  have hs := mgH2_bulk_cross_squared hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v hρ hf
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hs01 := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
    ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  have hB : 0 ≤ ∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y * f (s,y) ^ 2 := by
    apply intervalIntegral.integral_nonneg hs01
    intro s hs
    obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    exact intervalIntegral.integral_nonneg (hR.1 t ht).2.1 (fun y hy => mul_nonneg hy.1 (sq_nonneg _))
  have hh := hs.trans (mul_le_mul
    (mgH2_bulk_power_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v hρ) hbulk hB (by positivity))
  have hp : rs ^ (3 + 2 * ρ) * rs = (rs ^ (2 + ρ)) ^ 2 := by
    rw [← Real.rpow_add_one' hrs.le (by linarith),← Real.rpow_natCast (rs ^ (2 + ρ)) 2,
      ← Real.rpow_mul hrs.le]
    congr 1
    norm_num only [Nat.cast_ofNat]
    ring
  have hZ : 0 ≤ Real.sqrt L * rs ^ (2 + ρ) * E := by positivity
  have hZsq : (Real.sqrt L * rs ^ (2 + ρ) * E) ^ 2 = rs ^ (3 + 2 * ρ) * (L * rs * E ^ 2) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hL,← hp]
    ring
  rw [← hZsq] at hh
  nlinarith only [hh,hZ]

end CriticalCollapse.Mgi284
