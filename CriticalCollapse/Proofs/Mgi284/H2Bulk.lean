module

public import CriticalCollapse.Proofs.Mgi284.H2SliceEnergy

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, first bulk bound:
the actual source slice sup-energy controls the r-weighted ∂r w bulk by
2 r* E², using the Bondi time-width estimate. -/
theorem mgH2_bulk_wr_model {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let s1 := uB D r u₁
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let K := mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)
    let E2 := mgH2SupEnergySq U w gb s0 rad K
    (∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁, y * partialV U w (s,y) ^ 2) ≤
      2 * r (u₀,a) * E2 := by
  dsimp only
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let rad := fun s label => generatorRadius hd hDp hv hu s label
  let K := mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)
  let E2 := mgH2SupEnergySq U w gb s0 rad K
  have hE := mgH2_slice_le_supEnergy_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hmono := uB_strictMono hd hDp hΛ ha.le
  have hs01 : s0 ≤ s1 := hmono.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hwr := (Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv).2.1
  have hFc := continuousOn_snd.mul (hwr.pow 2)
  have hi := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hFc (fun _ _ _ => rfl)
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  have hh := intervalIntegral.integral_mono_on hs01 hi (intervalIntegrable_const (c := E2)) (fun s hs => ?_)
  swap
  · have hr : 0 ≤ rad s r₁ := by
      obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
      exact (hR.1 t ht).2.1
    exact hE.2 s hs _ ⟨hr,le_rfl⟩
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  have hw : s1 - s0 ≤ 2 * r (u₀,a) := by
    have hlast := hmono.monotoneOn ⟨hu.1.trans h01,h1a.le⟩ ⟨ha.le,le_rfl⟩ h1a.le
    have hwidth := mgDomain_timeWidth hd hΛ hDp hu
    dsimp only [s0,s1] at *
    linarith only [hlast,hwidth]
  exact hh.trans (mul_le_mul_of_nonneg_right hw hE.1)

/-- Graph node `MG-H2#coeff-kappa`, third bulk bound:
the source radial-power bulk is at most r*^(3+2ρ). -/
theorem mgH2_bulk_power_model {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) (hρ : 0 ≤ ρ) :
    (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (1 + 2 * ρ)) ≤
      r (u₀,a) ^ (3 + 2 * ρ) := by
  let rs := r (u₀,a)
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let rad := fun s => generatorRadius hd hDp hv hu s r₁
  let C := rs ^ (2 + 2 * ρ) / (2 + 2 * ρ)
  have hrs : 0 < rs := hr₁.1.trans_le hr₁.2
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hmono := uB_strictMono hd hDp hΛ ha.le
  have hs01 : s0 ≤ s1 := hmono.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  have hc : ContinuousOn (fun q : ℝ × ℝ => q.2 ^ (1 + 2 * ρ)) (bondiImage D r a) :=
    continuousOn_snd.rpow_const (fun _ _ => Or.inr (by linarith))
  have hi := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hc (fun _ _ _ => rfl)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hh := intervalIntegral.integral_mono_on hs01 hi (intervalIntegrable_const (c := C)) (fun s hs => ?_)
  swap
  · obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have hr0 := (hR.1 t ht).2.1
    have hrle : rad (uB D r t) ≤ rs := ((hR.1 t ht).2.2.1).trans hr₁.2
    rw [integral_rpow (Or.inl (show (-1 : ℝ) < 1 + 2 * ρ by linarith))]
    have he : (1 + 2 * ρ : ℝ) + 1 = 2 + 2 * ρ := by ring
    rw [he,Real.zero_rpow (by linarith : (2 + 2 * ρ : ℝ) ≠ 0),sub_zero]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hr0 hrle (by linarith)) (by linarith)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  have hw : s1 - s0 ≤ 2 * rs := by
    have hlast := hmono.monotoneOn ⟨hu.1.trans h01,h1a.le⟩ ⟨ha.le,le_rfl⟩ h1a.le
    have hwidth := mgDomain_timeWidth hd hΛ hDp hu
    dsimp only [s0,s1,rs] at *
    linarith only [hlast,hwidth]
  have hb := hh.trans (mul_le_mul_of_nonneg_right hw hC)
  have hp : rs ^ (3 + 2 * ρ) = rs * rs ^ (2 + 2 * ρ) := by
    rw [show (3 + 2 * ρ : ℝ) = 1 + (2 + 2 * ρ) by ring,Real.rpow_add hrs,Real.rpow_one]
  rw [hp]
  refine hb.trans ?_
  dsimp only [C]
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : (0 : ℝ) < 2 + 2 * ρ)]
  nlinarith only [mul_nonneg hρ (mul_nonneg hrs.le (Real.rpow_nonneg hrs.le (2 + 2 * ρ)))]

end CriticalCollapse.Mgi284
