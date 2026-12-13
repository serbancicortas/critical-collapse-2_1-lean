module

public import CriticalCollapse.Proofs.Mgi284.H2EnergyInequality
public import CriticalCollapse.Proofs.Mgi284.H2MonotonicModel
public import CriticalCollapse.Proofs.Mgi284.H2AbsorptionModel
public import CriticalCollapse.Proofs.Mgi284.H2ZeroLabel

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2`, MASS-GAP L518–523: apply the energy identity on
every smaller truncation, use actual energy monotonicity, and absorb the complete
kappa sum. The sharp bound and 1.0001 comparison use the fixed initial I0. -/
theorem mgH2_energy_absorbed_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) (hA : 0 < A) (hAt : 0 < At)
    (himp : ∀ q ∈ bondiDomain D r u₀ a,
      |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * bondiX D r φ a q| ≤ (A + At) / 30 ∧
        (A + At) / 30 ≤ A + At)
    (hibulk : IntegrableOn (fun q : ℝ × ℝ => q.2 ^ (-(1 / 100 : ℝ)) *
      (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
        bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) (bondiDomain D r u₀ a) volume)
    (hebulk : sSup ((fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r t,y) ^ 2) '' Ico u₀ a) +
      (∫ q in bondiDomain D r u₀ a, q.2 ^ (-(1 / 100 : ℝ)) *
        (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
          bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) ≤ (A ^ 2 + At ^ 2) / 50)
    (hS1 : r (u₀,a) ≤ (1 - Elem.dataMass Λ R φd ρ₀) ^ 3 / (2000 * (1 + |Λ|)))
    (hS2 : (|Λ| / (1 - Elem.dataMass Λ R φd ρ₀) * (A + At + 1) ^ 2 /
      Real.sqrt (1 / 100 : ℝ)) * r (u₀,a) ≤ 1 / 2000)
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let s1 := uB D r u₁
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let E2 := mgH2SupEnergySq U w gb s0 rad
      (mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a))
    let I0 := ∫ y in (0 : ℝ)..r (u₀,a), y * partialV U w (s0,y) ^ 2
    E2 ≤ (1 - (21 / 1000000 : ℝ))⁻¹ * I0 ∧
      (1 - (21 / 1000000 : ℝ))⁻¹ * I0 ≤ (10001 / 10000 : ℝ) * I0 := by
  dsimp only
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let rad := fun s label => generatorRadius hd hDp hv hu s label
  let E2 := mgH2SupEnergySq U w gb s0 rad
    (mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a))
  let I0 := ∫ y in (0 : ℝ)..r (u₀,a), y * partialV U w (s0,y) ^ 2
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hI0 : 0 ≤ I0 := intervalIntegral.integral_nonneg (hr₁.1.le.trans hr₁.2)
    (fun y hy => mul_nonneg hy.1 (sq_nonneg _))
  have hEn := (mgH2_slice_le_supEnergy_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v).1
  have htrunc : ∀ p ∈ mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a),
      mgH2TruncationEnergy U w gb s0 rad p.1 p.2 ≤ I0 + (21 / 1000000 : ℝ) * E2 := by
    rintro ⟨s,label⟩ ⟨⟨hs,hl⟩,hend⟩
    change s ≤ generatorEndTime D r u₀ a label at hend
    rcases eq_or_lt_of_le hl.1 with hz | hpos
    · have hz' : label = 0 := hz.symm
      subst label
      have he := mgH2_zero_label_energy hΛ hd hDp hv hu hs.1 hend
      rw [he]
      exact add_nonneg hI0 (mul_nonneg (by norm_num) hEn)
    · obtain ⟨t,ht,hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
      have hta : t < a := ht.2.trans_lt h1a
      have hrlabel : label ∈ Ioc 0 (r (u₀,a)) := ⟨hpos,hl.2.trans hr₁.2⟩
      have hV := generatorV_spec hd hDp hv hu ⟨hrlabel.1.le,hrlabel.2⟩
      have htv : t ≤ generatorV hd hDp hv hu label ⟨hrlabel.1.le,hrlabel.2⟩ := by
        apply (hm'.le_iff_le ⟨hu.1.trans ht.1,hta.le⟩ ⟨hu.1.trans hV.1.1,hV.1.2⟩).mp
        rw [hts]
        simpa only [generatorEndTime,← generatorV_eq_sliceInverse hd hDp hv hu ⟨hrlabel.1.le,hrlabel.2⟩] using hend
      have hchild := mgH2_energy_inequality_of_inputs hΛ hd hf hρ₀ hm hDp hv ha2 hu hA hAt
        himp hibulk hebulk hS1 hS2 hrlabel ht.1 hta htv
      have hmono := mgH2_supEnergy_mono_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v ht.1 ht.2 hl
      have hscaled := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 21 / 1000000)
      have hbound := hchild.trans (add_le_add le_rfl hscaled)
      simpa only [hts] using hbound
  exact (mgH2Absorption_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v htrunc).2

end CriticalCollapse.Mgi284
