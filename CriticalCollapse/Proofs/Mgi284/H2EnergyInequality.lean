module

public import CriticalCollapse.Proofs.Mgi284.H2CoeffKappa
public import CriticalCollapse.Proofs.Mgi284.H2ErrorIntegral

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2`, MASS-GAP L518–523: the landed combined energy
identity and the complete kappa sum give the actual slice-plus-flux inequality
on every truncation, with the fixed full initial energy I0. -/
theorem mgH2_energy_inequality_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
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
    mgH2TruncationEnergy U w gb s0 rad s1 r₁ ≤
      (∫ y in (0 : ℝ)..r (u₀,a), y * partialV U w (s0,y) ^ 2) + (21 / 1000000 : ℝ) * E2 := by
  dsimp only
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let nw := nullDerivative U gb w
  let rad := fun s label => generatorRadius hd hDp hv hu s label
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let e1 := fun q : ℝ × ℝ => q.2 * partialU U gb q * partialV U X q * (2 * nw q + partialV U w q)
  let e2 := fun q : ℝ × ℝ => (1 / 2 : ℝ) * q.2 * partialV U gb q * partialV U w q ^ 2
  let e3 := fun q : ℝ × ℝ => (gb q - 1) * nw q * partialV U w q
  let e4 := fun q : ℝ × ℝ => X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q) * (2 * nw q + partialV U w q)
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hh := Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hXc := (Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  have hTc : ContinuousOn (fun q => 2 * nw q + partialV U w q) U :=
    (continuousOn_const.mul hh.2.2.1).add hh.2.1
  have hc1 : ContinuousOn e1 U := ((continuousOn_snd.mul hh.2.2.2.2.1).mul hh.2.2.2.1).mul hTc
  have hc2 : ContinuousOn e2 U := ((continuousOn_const.mul continuousOn_snd).mul hh.2.2.2.2.2.1).mul (hh.2.1.pow 2)
  have hc3 : ContinuousOn e3 U := (((Mgh2292.fullBondi_gb_C2 hΛ hd ha hDp hv).continuousOn.sub
    continuousOn_const).mul hh.2.2.1).mul hh.2.1
  have hc4 : ContinuousOn e4 U := (hXc.mul (hh.2.2.2.2.1.add
    (continuousOn_snd.mul hh.2.2.2.2.2.2.1))).mul hTc
  have hlin := mgH2_error_integral_le hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v hc1 hc2 hc3 hc4
  have hsum := (mgH2CoeffKappa_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hA hAt himp hibulk hebulk hS1 hS2 hr₁ h01 h1a h1v).2.2.2.2
  have hEn := (mgH2_slice_le_supEnergy_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v).1
  have herrors := hlin.trans (hsum.1.trans hsum.2)
  rw [Real.sq_sqrt hEn] at herrors
  have hid := ((Mgh2292.mgH2EnergyIdentity_dev hΛ hd hf ha hDp hv).2.2.2 hu hr₁ h01 h1a h1v).1
  dsimp only at hid
  have hz : r (u₀,u₀) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl,hu.2.le⟩)).2.mpr rfl
  have hstart : generatorRadius hd hDp hv hu (uB D r u₀) r₁ = r₁ := by
    rw [generatorRadius_eq hd hΛ hDp hv hu ⟨le_rfl,hu.2⟩
      (show r₁ ∈ Icc (r (u₀,u₀)) (r (u₀,a)) by simpa only [hz] using ⟨hr₁.1.le,hr₁.2⟩),
      (sliceInverse_spec hd hDp hv hu ⟨hr₁.1.le,hr₁.2⟩).2]
  rw [hstart] at hid
  change mgH2TruncationEnergy U w gb s0 rad s1 r₁ = _ at hid
  rw [hid]
  refine add_le_add ?_ herrors
  have hsec : MapsTo (fun y : ℝ => (uB D r u₀,y)) (Icc 0 (r (u₀,a))) U := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hu ⟨le_rfl,hu.2⟩ hy
    exact ⟨(u₀,v),hp,he⟩
  have hi : IntervalIntegrable (fun y => y * partialV U w (s0,y) ^ 2) volume 0 (r (u₀,a)) :=
    (continuousOn_id.mul ((hh.2.1.comp (continuousOn_const.prodMk continuousOn_id) hsec).pow 2)).intervalIntegrable_of_Icc
    (hr₁.1.le.trans hr₁.2)
  exact intervalIntegral.integral_mono_interval le_rfl hr₁.1.le hr₁.2
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => mul_nonneg hy.1.le (sq_nonneg _))) hi

end CriticalCollapse.Mgi284
