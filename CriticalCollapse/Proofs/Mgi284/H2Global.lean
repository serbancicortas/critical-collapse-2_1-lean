module

public import CriticalCollapse.Proofs.Mgi284.H2EnergyAbsorbed
public import CriticalCollapse.Proofs.Mgi284.H2Sharp

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2`, MASS-GAP L463–530 and WCC2 L1236: the whole-cone
supremum of the combined slice-plus-generator-flux energy satisfies H2a;
Hardy and the sharp second-derivative bound give H2b and H2c in source order. -/
theorem mgH2_global_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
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
 :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let K := ⋃ t ∈ Ico u₀ a, mgH2TruncationFamily s0 (uB D r t)
      (r (u₀,a)) (generatorEndTime D r u₀ a)
    let E2 := mgH2SupEnergySq U w gb s0 rad K
    let I0 := ∫ y in (0 : ℝ)..r (u₀,a), y * partialV U w (s0,y) ^ 2
    let H := fun t => ∫ y in (0 : ℝ)..r (t,a), (w (uB D r t,y) - gb (uB D r t,y) * X (uB D r t,y)) ^ 2 / y
    let S2 := fun t => ∫ y in (0 : ℝ)..r (t,a), y * partialV U X (uB D r t,y) ^ 2
    E2 ≤ (10001 / 10000 : ℝ) * I0 ∧
      sSup (H '' Ico u₀ a) ≤ E2 ∧ sSup (S2 '' Ico u₀ a) ≤ 10 * I0 + 1 := by
  dsimp only
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let s0 := uB D r u₀
  let rs := r (u₀,a)
  let rad := fun s label => generatorRadius hd hDp hv hu s label
  let K := ⋃ t ∈ Ico u₀ a, mgH2TruncationFamily s0 (uB D r t)
    rs (generatorEndTime D r u₀ a)
  let E2 := mgH2SupEnergySq U w gb s0 rad K
  let I0 := ∫ y in (0 : ℝ)..rs, y * partialV U w (s0,y) ^ 2
  let C := (1 - (21 / 1000000 : ℝ))⁻¹ * I0
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hrs : 0 < rs := by
    have hz : r (u₀,u₀) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl,hu.2.le⟩)).2.mpr rfl
    simpa only [hz] using (radius_slice_strictMono hd hDp hv hu ⟨le_rfl,hu.2.le⟩ ⟨hu.2.le,le_rfl⟩ hu.2)
  have hrstar : rs ∈ Ioc 0 (r (u₀,a)) := ⟨hrs,le_rfl⟩
  have hout : ∀ t ∈ Ico u₀ a, t ≤ generatorV hd hDp hv hu rs ⟨hrstar.1.le,hrstar.2⟩ := by
    intro t ht; rw [generatorV_outer hd hDp hv hu]; exact ht.2.le
  have hlocal : ∀ t ∈ Ico u₀ a,
      mgH2SupEnergySq U w gb s0 rad
        (mgH2TruncationFamily s0 (uB D r t) rs (generatorEndTime D r u₀ a)) ≤ C := by
    intro t ht
    exact (mgH2_energy_absorbed_of_inputs hΛ hd hf hρ₀ hm hDp hv ha2 hu hA hAt
      himp hibulk hebulk hS1 hS2 hrstar ht.1 ht.2 (hout t ht)).1
  have hpoint : ∀ p ∈ K, mgH2TruncationEnergy U w gb s0 rad p.1 p.2 ≤ C := by
    intro p hp
    obtain ⟨t,ht,hmem⟩ := mem_iUnion₂.mp hp
    exact (le_csSup (mgH2_supEnergy_finite_model hΛ hd hρ₀ hm hDp hv ha2 hu hrstar ht.1 ht.2 (hout t ht))
      ⟨p,hmem,rfl⟩).trans (hlocal t ht)
  have hbdd : BddAbove ((fun p : ℝ × ℝ => mgH2TruncationEnergy U w gb s0 rad p.1 p.2) '' K) :=
    ⟨C,by rintro _ ⟨p,hp,rfl⟩; exact hpoint p hp⟩
  have hend : generatorEndTime D r u₀ a rs = uB D r a := by
    dsimp only [generatorEndTime]
    rw [← generatorV_eq_sliceInverse hd hDp hv hu ⟨hrstar.1.le,hrstar.2⟩,
      generatorV_outer hd hDp hv hu]
  have hpfull : ∀ t ∈ Ico u₀ a, (uB D r t,rs) ∈ K := by
    intro t ht
    apply mem_iUnion₂.mpr
    refine ⟨t,ht,⟨⟨⟨?_,le_rfl⟩,⟨hrs.le,le_rfl⟩⟩,?_⟩⟩
    · exact hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans ht.1,ht.2.le⟩ ht.1
    change uB D r t ≤ generatorEndTime D r u₀ a rs
    rw [hend]
    exact hm'.monotoneOn ⟨hu.1.trans ht.1,ht.2.le⟩ ⟨ha.le,le_rfl⟩ ht.2.le
  have hne : ((fun p : ℝ × ℝ => mgH2TruncationEnergy U w gb s0 rad p.1 p.2) '' K).Nonempty :=
    ⟨_,(s0,rs),hpfull u₀ ⟨le_rfl,hu.2⟩,rfl⟩
  have hglobal : E2 ≤ C := csSup_le hne (by rintro _ ⟨p,hp,rfl⟩; exact hpoint p hp)
  have hslice : ∀ t ∈ Ico u₀ a,
      (∫ y in (0 : ℝ)..r (t,a), y * partialV U w (uB D r t,y) ^ 2) ≤ E2 := by
    intro t ht
    have hval : mgH2TruncationEnergy U w gb s0 rad (uB D r t) rs ≤ E2 :=
      le_csSup hbdd ⟨(uB D r t,rs),hpfull t ht,rfl⟩
    have hs := hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans ht.1,ht.2.le⟩ ht.1
    have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hrstar ht.1 ht.2 (hout t ht)
    have hflux : 0 ≤ ∫ s in s0..(uB D r t), 2 * rad s rs * nullDerivative U gb w (s,rad s rs) ^ 2 := by
      apply intervalIntegral.integral_nonneg hs
      intro s hs
      obtain ⟨t',ht',rfl⟩ := uB_exists_time hd hΛ hDp hv hu ht.1 ht.2 hs
      exact mul_nonneg (mul_nonneg (by norm_num) (hR.1 t' ht').2.1) (sq_nonneg _)
    dsimp only [mgH2TruncationEnergy] at hval
    have houter : rad (uB D r t) rs = r (t,a) :=
      generatorRadius_outer' hΛ hd hDp hv hu ht.1 ht.2 ⟨ht.1,le_rfl⟩
    rw [houter] at hval
    linarith only [hval,hflux]
  have hI0 : 0 ≤ I0 := intervalIntegral.integral_nonneg hrs.le
    (fun y hy => mul_nonneg hy.1 (sq_nonneg _))
  have hEn : 0 ≤ E2 := hI0.trans (hslice u₀ ⟨le_rfl,hu.2⟩)
  have hsharp : C ≤ (10001 / 10000 : ℝ) * I0 := mul_le_mul_of_nonneg_right (by norm_num) hI0
  have hE : (Real.sqrt E2) ^ 2 = E2 := Real.sq_sqrt hEn
  have hbc := mgH2_h2bc_of_inputs hΛ hd hρ₀ hm ha ha2 hDp hv hu rfl hS1 rfl
    (Real.sqrt_nonneg E2) (by simpa only [hE] using hglobal.trans hsharp)
    (by simpa only [hE] using hslice)
  rw [hE] at hbc
  exact ⟨hglobal.trans hsharp,hbc.1,hbc.2.1.trans hbc.2.2.1⟩

end CriticalCollapse.Mgi284
