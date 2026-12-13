module

public import CriticalCollapse.Proofs.Mgi284.WeightedGenerator
public import CriticalCollapse.Proofs.Mgi284.WeightedFubini

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H1-IMP#weighted-energy`:
the integrated weighted transport identity on every source generator truncation.
The source P, cross, and quartic densities are written using their continuous
unweighted extensions; the factor r⁻ρ is retained throughout. -/
theorem mgH1Imp_weighted_transport {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hmass : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let X := bondiX D r φ a
    let gam := bondiGam D Ω r a
    let ps := bondiPsi D r φ a
    let R₁ := fun s => generatorRadius hd hDp hv hu s r₁
    let S := fun u => ∫ y in (0 : ℝ)..R₁ (uB D r u), y ^ (-ρ) * partialV U ps (uB D r u,y) ^ 2
    let Pext := fun q : ℝ × ℝ => gb q * (3 / 2 * X q + q.2 * partialV U X q) ^ 2
    let Text := fun q : ℝ × ℝ => 9 / 8 * gb q * X q ^ 2 + 3 / 4 * gb q * q.2 * X q * partialV U X q
    let Rext := fun q : ℝ × ℝ => 3 / 2 * partialV U gb q * partialV U ps q ^ 2 +
      |Λ| * gam q * q.2 ^ 4 * X q ^ 3 * (3 / 2 * X q + q.2 * partialV U X q)
    S u₁ - S u₀ = ∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₁ s,
      y ^ (-ρ) * (-(1 - ρ / 2) * Pext (s,y) + Text (s,y) + Rext (s,y)) := by
  dsimp only
  let U := bondiImage D r a
  let gb := bondiGamBar D r a
  let X := bondiX D r φ a
  let gam := bondiGam D Ω r a
  let ps := bondiPsi D r φ a
  let R₁ := fun s => generatorRadius hd hDp hv hu s r₁
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let jet := fun q : ℝ × ℝ => q.2 ^ (-ρ) * partialV U ps q ^ 2
  let Pext := fun q : ℝ × ℝ => gb q * (3 / 2 * X q + q.2 * partialV U X q) ^ 2
  let Text := fun q : ℝ × ℝ => 9 / 8 * gb q * X q ^ 2 + 3 / 4 * gb q * q.2 * X q * partialV U X q
  let Rext := fun q : ℝ × ℝ => 3 / 2 * partialV U gb q * partialV U ps q ^ 2 +
    |Λ| * gam q * q.2 ^ 4 * X q ^ 3 * (3 / 2 * X q + q.2 * partialV U X q)
  let Hext := fun q => -(1 - ρ / 2) * Pext q + Text q + Rext q
  rcases eq_or_lt_of_le h01 with rfl | h01lt
  · simp only [intervalIntegral.integral_same,sub_self]
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hgeo := fullBondi_geometric_regularity hΛ hd ha hDp hv
  have hgc : ContinuousOn gb U := hgeo.1.continuousOn
  have hgamc : ContinuousOn gam U := hgeo.2.1.continuousOn
  have hgrc : ContinuousOn (partialV U gb) U := hgeo.2.2
  have hXc : ContinuousOn X U := fun q hq =>
    (bondiX_differentiableWithinAt hΛ hd ha hDp hv hq).continuousWithinAt
  have hXrc : ContinuousOn (partialV U X) U := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hpsrc : ContinuousOn (partialV U ps) U := bondiPsi_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hjetc : ContinuousOn jet U := mgH1Imp_weightedJet_continuousOn hΛ hd ha hDp hv hρ1
  have hPc : ContinuousOn Pext U := hgc.mul
    (((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).pow 2)
  have hTc : ContinuousOn Text U := ((continuousOn_const.mul hgc).mul (hXc.pow 2)).add
    ((((continuousOn_const.mul hgc).mul continuousOn_snd).mul hXc).mul hXrc)
  have hRc : ContinuousOn Rext U :=
    ((continuousOn_const.mul hgrc).mul (hpsrc.pow 2)).add
      (((((continuousOn_const.mul hgamc).mul (continuousOn_snd.pow 4)).mul (hXc.pow 3)).mul
        ((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc))))
  have hHc : ContinuousOn Hext U := ((continuousOn_const.mul hPc).add hTc).add hRc
  obtain ⟨hi_H,hdVol_H⟩ := mgH1Imp_weighted_fubini hΛ hρ₀ hmass hd hDp hv ha2 hu hr₁ h01 h1a h1v hρ1 hHc
  -- Boundary terms as functions of `r₀ ∈ [0, r₁]`
  set rcut := r (u₀, u₁)
  have hrcut0 : 0 ≤ rcut :=
    slice_radius_nonneg hd hΛ hDp hv hu ⟨le_rfl, hu.2.le⟩ hu.2 ⟨h01, h1a.le⟩
  have hrcut1 : rcut ≤ r₁ := by
    have hv₁ := generatorV_spec hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩
    rw [← hv₁.2]
    exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨h01, h1a.le⟩ hv₁.1 h1v
  set bfun : ℝ → ℝ := fun r₀ => min (generatorEndTime D r u₀ a r₀) s1
  set fBdry1 : ℝ → ℝ := fun r₀ =>
    jet (bfun r₀, generatorRadius hd hDp hv hu (bfun r₀) r₀) *
      volumeForm hd hDp hv hu (bfun r₀) r₀
  set fBdry0 : ℝ → ℝ := fun r₀ =>
    jet (s0, generatorRadius hd hDp hv hu s0 r₀) *
      volumeForm hd hDp hv hu s0 r₀
  -- Integrability and value of `fBdry1`
  have hfBdry1_zero : ∀ r₀ ∈ Icc 0 rcut, fBdry1 r₀ = 0 := by
    intro r₀ hr₀
    have hz := (arrival_contribution_zero hΛ hd hDp hv hu hr₁ h01 h1a h1v hr₀).2
    dsimp only [fBdry1,jet]
    rw [mul_assoc,hz,mul_zero]
  have hfBdry1_cont : ContinuousOn (fun r₀ => jet (s1, generatorRadius hd hDp hv hu s1 r₀) *
      volumeForm hd hDp hv hu s1 r₀) (Icc rcut r₁) := by
    have hsub : Icc rcut r₁ ⊆ Icc rcut (r (u₀, a)) := Icc_subset_Icc_right hr₁.2
    have hsec : MapsTo (fun r₀ => (s1, generatorRadius hd hDp hv hu s1 r₀)) (Icc rcut r₁) U := by
      intro r₀ hr₀
      have hV := sliceInverse_spec hd hDp hv hu ⟨hrcut0.trans hr₀.1, hr₀.2.trans hr₁.2⟩
      have hu1V : u₁ ≤ sliceInverse r u₀ a r₀ := le_sliceInverse hd hΛ hDp hv hu ⟨h01, h1a⟩ (hsub hr₀)
      dsimp only [s1]
      rw [generatorRadius_eq hd hΛ hDp hv hu ⟨h01, h1a⟩ (hsub hr₀)]
      exact ⟨(u₁, sliceInverse r u₀ a r₀),
        mem_deltaP_iff.mpr ⟨hu.1.trans h01, hu1V, hV.1.2, h1a⟩, rfl⟩
    exact ((hjetc.comp (continuousOn_const.prodMk
        ((generatorRadius_continuousOn hd hΛ hDp hv hu ⟨h01, h1a⟩).mono hsub)) hsec)).mul
      ((volumeForm_continuousOn hd hΛ hDp hv hu ⟨h01, h1a⟩).mono hsub)
  have hfBdry1_eq : ∀ r₀ ∈ Icc rcut r₁,
      fBdry1 r₀ = jet (s1, generatorRadius hd hDp hv hu s1 r₀) *
        volumeForm hd hDp hv hu s1 r₀ := by
    intro r₀ hr₀
    have hle : s1 ≤ generatorEndTime D r u₀ a r₀ :=
      (endTime_le_iff hd hΛ hDp hv hu ⟨h01, h1a⟩ ⟨hrcut0.trans hr₀.1, hr₀.2.trans hr₁.2⟩).2 hr₀.1
    dsimp only [fBdry1, bfun]
    rw [min_eq_right hle]
  have hi_bdry1_a : IntervalIntegrable fBdry1 volume 0 rcut :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr
      (fun r₀ hr₀ => by rw [uIoc_of_le hrcut0] at hr₀; exact (hfBdry1_zero r₀ ⟨hr₀.1.le, hr₀.2⟩).symm)
  have hi_bdry1_b : IntervalIntegrable fBdry1 volume rcut r₁ :=
    (hfBdry1_cont.intervalIntegrable_of_Icc hrcut1).congr
      (fun r₀ hr₀ => by rw [uIoc_of_le hrcut1] at hr₀; exact (hfBdry1_eq r₀ ⟨hr₀.1.le, hr₀.2⟩).symm)
  have hi_bdry1 : IntervalIntegrable fBdry1 volume 0 r₁ := hi_bdry1_a.trans hi_bdry1_b
  have hint_bdry1 : (∫ r₀ in (0 : ℝ)..r₁, fBdry1 r₀) =
      ∫ y in (0 : ℝ)..R₁ s1, jet (s1, y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_bdry1_a hi_bdry1_b]
    have hzero_int : (∫ r₀ in (0 : ℝ)..rcut, fBdry1 r₀) = 0 := by
      trans (∫ _ in (0 : ℝ)..rcut, (0 : ℝ))
      · exact intervalIntegral.integral_congr (fun r₀ hr₀ => by
          rw [uIcc_of_le hrcut0] at hr₀; exact hfBdry1_zero r₀ hr₀)
      · exact intervalIntegral.integral_zero
    have htail_int : (∫ r₀ in rcut..r₁, fBdry1 r₀) =
        ∫ r₀ in rcut..r₁, jet (s1, generatorRadius hd hDp hv hu s1 r₀) *
          volumeForm hd hDp hv hu s1 r₀ :=
      intervalIntegral.integral_congr (fun r₀ hr₀ => by
        rw [uIcc_of_le hrcut1] at hr₀; exact hfBdry1_eq r₀ hr₀)
    have hcov : (∫ r₀ in rcut..r₁, jet (s1, generatorRadius hd hDp hv hu s1 r₀) *
        volumeForm hd hDp hv hu s1 r₀) =
        ∫ y in (0 : ℝ)..R₁ s1, jet (s1, y) := by
      exact (mgH1Imp_slice_change hΛ hd hDp hv hu ⟨h01,h1a⟩ hrcut1 hr₁.2
        (fun y => jet (s1,y))).1
    rw [hzero_int, zero_add, htail_int, hcov]
  -- Integrability and value of `fBdry0`
  have hfBdry0_eq : ∀ r₀ ∈ Icc 0 r₁, fBdry0 r₀ = jet (s0, r₀) := by
    intro r₀ hr₀
    have hr₀' : r₀ ∈ Icc 0 (r (u₀, a)) := ⟨hr₀.1, hr₀.2.trans hr₁.2⟩
    have hz0 : r (u₀, u₀) = 0 :=
      (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl, hu.2.le⟩)).2.mpr rfl
    have hV := sliceInverse_spec hd hDp hv hu hr₀'
    dsimp only [fBdry0,jet]
    rw [generatorRadius_chi hd hΛ hDp hv hu hr₀' (generatorTimes_start hd hDp hv hu hr₀'),
      chi_start hd hΛ hDp hv hu hr₀',
      volumeForm_eq hd hΛ hDp hv hu ⟨le_rfl, hu.2⟩ (by rw [hz0]; exact hr₀'),
      div_self (hv _ (mem_deltaP_iff.mpr ⟨hu.1, hV.1.1, hV.1.2, hu.2⟩)).ne', mul_one]
  have hfBdry0_sec : MapsTo (fun r₀ => (s0, r₀)) (Icc 0 r₁) U := by
    intro r₀ hr₀
    obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨le_rfl, hu.2⟩ ⟨hr₀.1, hr₀.2.trans hr₁.2⟩
    exact ⟨(u₀, v), hp, he⟩
  have hi_bdry0 : IntervalIntegrable fBdry0 volume 0 r₁ :=
    ((hjetc.comp (continuousOn_const.prodMk continuousOn_id) hfBdry0_sec)).intervalIntegrable_of_Icc
      hr₁.1.le |>.congr (fun r₀ hr₀ => by
        rw [uIoc_of_le hr₁.1.le] at hr₀; exact (hfBdry0_eq r₀ ⟨hr₀.1.le, hr₀.2⟩).symm)
  have hint_bdry0 : (∫ r₀ in (0 : ℝ)..r₁, fBdry0 r₀) =
      ∫ y in (0 : ℝ)..R₁ s0, jet (s0, y) := by
    have hR0 : R₁ s0 = r₁ := by
      dsimp only [R₁]
      rw [generatorRadius_chi hd hΛ hDp hv hu ⟨hr₁.1.le, hr₁.2⟩
        (generatorTimes_start hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩),
        chi_start hd hΛ hDp hv hu ⟨hr₁.1.le, hr₁.2⟩]
    rw [hR0]
    exact intervalIntegral.integral_congr (fun r₀ hr₀ => by
      rw [uIcc_of_le hr₁.1.le] at hr₀; exact hfBdry0_eq r₀ hr₀)
  have hgen : (∫ r₀ in (0 : ℝ)..r₁, fBdry1 r₀ - fBdry0 r₀) =
      ∫ r₀ in (0 : ℝ)..r₁, ∫ s in s0..bfun r₀,
        (generatorRadius hd hDp hv hu s r₀) ^ (-ρ) *
          Hext (s,generatorRadius hd hDp hv hu s r₀) * volumeForm hd hDp hv hu s r₀ := by
    apply intervalIntegral.integral_congr_uIoo
    intro r₀ hr₀
    rw [uIoo_of_le hr₁.1.le] at hr₀
    have hg := mgH1Imp_generator_transport_integrated hΛ hd hf hρ₀ hmass hDp hv ha2 hρ hρ1 hu hr₁ h01lt h1a hr₀
    dsimp only at hg
    change fBdry1 r₀ - fBdry0 r₀ = _
    calc
      _ = ∫ s in s0..bfun r₀, (generatorRadius hd hDp hv hu s r₀) ^ (-ρ) *
          volumeForm hd hDp hv hu s r₀ * Hext (s,generatorRadius hd hDp hv hu s r₀) := hg
      _ = _ := intervalIntegral.integral_congr (fun s _ => by ring)
  rw [intervalIntegral.integral_sub hi_bdry1 hi_bdry0,hint_bdry1,hint_bdry0,hdVol_H] at hgen
  exact hgen

end CriticalCollapse.Mgi284
