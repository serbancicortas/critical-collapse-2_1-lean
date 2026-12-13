module

public import CriticalCollapse.Proofs.Mgi284.H2FiniteModel

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa` and
`MG-H2#absorption` (L518–519): the actual finite source sup-energy is
nonnegative and bounds every radial sub-slice of its physical truncation. -/
theorem mgH2_slice_le_supEnergy_model {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
    0 ≤ E2 ∧ ∀ s ∈ Icc s0 s1, ∀ b ∈ Icc 0 (rad s r₁),
      (∫ y in (0 : ℝ)..b, y * partialV U w (s,y) ^ 2) ≤ E2 := by
  dsimp only
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let rad := fun s label => generatorRadius hd hDp hv hu s label
  let K := mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)
  let E2 := mgH2SupEnergySq U w gb s0 rad K
  have hbdd := mgH2_supEnergy_finite_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hmono := uB_strictMono hd hDp hΛ ha.le
  have hs01 : s0 ≤ s1 := hmono.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hV := generatorV_spec hd hDp hv hu ⟨hr₁.1.le,hr₁.2⟩
  have hend : s1 ≤ generatorEndTime D r u₀ a r₁ := by
    unfold generatorEndTime
    rw [← generatorV_eq_sliceInverse hd hDp hv hu ⟨hr₁.1.le,hr₁.2⟩]
    exact hmono.monotoneOn ⟨hu.1.trans h01,h1a.le⟩ ⟨hu.1.trans hV.1.1,hV.1.2⟩ h1v
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  have hrad : ∀ s ∈ Icc s0 s1, 0 ≤ rad s r₁ := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    exact (hR.1 t ht).2.1
  have hfull : ∀ s ∈ Icc s0 s1,
      (∫ y in (0 : ℝ)..rad s r₁, y * partialV U w (s,y) ^ 2) ≤ E2 := by
    intro s hs
    have hp : (s,r₁) ∈ K := ⟨⟨hs,hr₁.1.le,le_rfl⟩,hs.2.trans hend⟩
    have he : mgH2TruncationEnergy U w gb s0 rad s r₁ ≤ E2 := le_csSup hbdd ⟨(s,r₁),hp,rfl⟩
    have hf : 0 ≤ ∫ z in s0..s, 2 * rad z r₁ * nullDerivative U gb w (z,rad z r₁) ^ 2 :=
      intervalIntegral.integral_nonneg hs.1 (fun z hz =>
        mul_nonneg (mul_nonneg (by norm_num) (hrad z ⟨hz.1,hz.2.trans hs.2⟩)) (sq_nonneg _))
    unfold mgH2TruncationEnergy at he
    linarith only [he,hf]
  have hEn : 0 ≤ E2 := (intervalIntegral.integral_nonneg (hrad s0 ⟨le_rfl,hs01⟩)
    (fun y hy => mul_nonneg hy.1 (sq_nonneg _))).trans (hfull s0 ⟨le_rfl,hs01⟩)
  refine ⟨hEn,fun s hs b hb => ?_⟩
  obtain ⟨t,ht,hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
  have htI : t ∈ Ico u₀ a := ⟨ht.1,ht.2.trans_lt h1a⟩
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 (rad s r₁)) U := by
    intro y hy
    have hrle : rad s r₁ ≤ r (t,a) := by rw [← hts]; exact (hR.1 t ht).2.2.2
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hu htI ⟨hy.1,hy.2.trans hrle⟩
    exact ⟨(t,v),hp,by simpa only [hts] using he⟩
  have hwr := (Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv).2.1
  have hi : IntervalIntegrable (fun y => y * partialV U w (s,y) ^ 2) volume 0 (rad s r₁) :=
    (continuousOn_id.mul ((hwr.comp (continuousOn_const.prodMk continuousOn_id) hsec).pow 2)).intervalIntegrable_of_Icc (hrad s hs)
  have hh := intervalIntegral.integral_mono_interval (a := 0) (b := b) le_rfl hb.1 hb.2
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => mul_nonneg hy.1.le (sq_nonneg (partialV U w (s,y))))) hi
  exact hh.trans (hfull s hs)

end CriticalCollapse.Mgi284
