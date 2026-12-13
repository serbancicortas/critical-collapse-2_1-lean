module

public import CriticalCollapse.Proofs.Mgi284.H2EnergyCarrier
public import CriticalCollapse.Proofs.Mgi284.GeneratorChart
public import CriticalCollapse.Proofs.Mgv242.Quartic

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#absorption`: the actual
slice-plus-flux energies of every subtruncation form a bounded real set.
Continuity of the source fields on the compact physical truncation gives a
common bound for all radial slices and generator fluxes, including arrival. -/
theorem mgH2_supEnergy_finite_model {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
    BddAbove ((fun p : ℝ × ℝ => mgH2TruncationEnergy U w gb s0 rad p.1 p.2) '' K) := by
  dsimp only
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let rs := r (u₀,a)
  let rad := fun s label => generatorRadius hd hDp hv hu s label
  let K := truncatedDomain D r u₀ u₁ (sliceInverse r u₀ a r₁)
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hrs : 0 < rs := hr₁.1.trans_le hr₁.2
  have hV := sliceInverse_spec hd hDp hv hu ⟨hr₁.1.le,hr₁.2⟩
  have h1v' : u₁ ≤ sliceInverse r u₀ a r₁ := by
    rwa [← generatorV_eq_sliceInverse hd hDp hv hu ⟨hr₁.1.le,hr₁.2⟩]
  have hK : IsCompact K := Mgi257.truncatedDomain_isCompact hd hΛ hDp hu.1 h1a hV.1.2
  have hphys : ∀ q ∈ K, q ∈ U ∧ 0 ≤ q.2 ∧ q.2 ≤ rs := by
    rintro q ⟨p,hp,hpq⟩
    have hp' : p ∈ truncatedNullDomain u₀ u₁ a := ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hV.1.2⟩
    have hh := truncated_mem hΛ hρ₀ hm hd hDp hv ha2 hu h01 h1a ⟨p,hp',hpq⟩
    have hn : 0 ≤ q.2 := by
      rw [← hpq]
      exact (hd.2.2.2.2.2.2.1 p (hDp (mem_deltaP_iff.mpr
        ⟨hu.1.trans hp.1,hp.2.2.1,hp.2.2.2.trans hV.1.2,hp.2.1.trans_lt h1a⟩))).1
    exact ⟨hh.1,hn,hh.2⟩
  have hwr := (Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv).2.1
  have hnw := (Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv).2.2.1
  obtain ⟨Cw,hCw⟩ := hK.exists_bound_of_continuousOn (hwr.mono (fun q hq => (hphys q hq).1))
  obtain ⟨Cn,hCn⟩ := hK.exists_bound_of_continuousOn (hnw.mono (fun q hq => (hphys q hq).1))
  let M := max 1 (max Cw Cn)
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hwsq : ∀ q ∈ K, partialV U w q ^ 2 ≤ M ^ 2 := by
    intro q hq
    have hh : ‖partialV U w q‖ ≤ M := (hCw q hq).trans
      ((le_max_left Cw Cn).trans (le_max_right 1 (max Cw Cn)))
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hnsq : ∀ q ∈ K, nullDerivative U gb w q ^ 2 ≤ M ^ 2 := by
    intro q hq
    have hh : ‖nullDerivative U gb w q‖ ≤ M := (hCn q hq).trans
      ((le_max_right Cw Cn).trans (le_max_right 1 (max Cw Cn)))
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hh 2
  refine ⟨rs ^ 2 * M ^ 2 + 2 * rs * M ^ 2 * (s1 - s0),?_⟩
  rintro _ ⟨⟨s,label⟩,⟨⟨hs,hl⟩,hend⟩,rfl⟩
  change s ∈ Icc s0 s1 at hs
  change label ∈ Icc 0 r₁ at hl
  change s ≤ generatorEndTime D r u₀ a label at hend
  have hgen : ∀ z ∈ Icc s0 s, (z,rad z label) ∈ K := by
    intro z hz
    exact Mgi257.generatorPoint_mem_truncatedDomain hd hΛ hDp hv hu hr₁ h01 h1a hl
      ⟨hz.1,le_min (hz.2.trans hend) (hz.2.trans hs.2)⟩
  have hrad := (hphys _ (hgen s ⟨hs.1,le_rfl⟩)).2
  obtain ⟨t,ht,hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
  have htI : t ∈ Ico u₀ a := ⟨ht.1,ht.2.trans_lt h1a⟩
  have hcut : r (u₀,t) ≤ label := by
    apply (endTime_le_iff hd hΛ hDp hv hu htI ⟨hl.1,hl.2.trans hr₁.2⟩).mp
    rwa [hts]
  have hradle : rad s label ≤ generatorRadius hd hDp hv hu s r₁ := by
    rw [← hts]
    exact generatorRadius_monotone hd hΛ hDp hv hu htI ⟨hcut,hl.2.trans hr₁.2⟩
      ⟨hcut.trans hl.2,hr₁.2⟩ hl.2
  have hslice : ∀ y ∈ Icc 0 (rad s label), (s,y) ∈ K := by
    intro y hy
    exact Mgi257.slicePoint_mem_truncatedDomain hd hΛ hDp hv hu hr₁ h01 h1a h1v' hs
      ⟨hy.1,hy.2.trans hradle⟩
  have hb1 : ‖∫ y in (0 : ℝ)..rad s label, y * partialV U w (s,y) ^ 2‖ ≤ rs ^ 2 * M ^ 2 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := rad s label)
      (C := rs * M ^ 2) (f := fun y => y * partialV U w (s,y) ^ 2) (fun y hy => ?_)
    swap
    · rw [uIoc_of_le hrad.1] at hy
      have hy' : y ∈ Icc 0 (rad s label) := ⟨hy.1.le,hy.2⟩
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hy.1.le (sq_nonneg _))]
      exact mul_le_mul (hy.2.trans hrad.2) (hwsq _ (hslice y hy')) (sq_nonneg _) hrs.le
    rw [sub_zero,abs_of_nonneg hrad.1] at hh
    have hmrad := mul_le_mul_of_nonneg_left hrad.2 (mul_nonneg hrs.le (sq_nonneg M))
    nlinarith only [hh,hmrad]
  have hb2 : ‖∫ z in s0..s, 2 * rad z label * nullDerivative U gb w (z,rad z label) ^ 2‖ ≤
      2 * rs * M ^ 2 * (s1 - s0) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := s0) (b := s)
      (C := 2 * rs * M ^ 2) (f := fun z => 2 * rad z label * nullDerivative U gb w (z,rad z label) ^ 2)
      (fun z hz => ?_)
    swap
    · rw [uIoc_of_le hs.1] at hz
      have hz' : z ∈ Icc s0 s := ⟨hz.1.le,hz.2⟩
      have hradz := (hphys _ (hgen z hz')).2
      have hrz0 : 0 ≤ rad z label := hradz.1
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith only [hradz.2] : 2 * rad z label ≤ 2 * rs)
        (hnsq _ (hgen z hz')) (sq_nonneg _) (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hs.2]) (by positivity))
  unfold mgH2TruncationEnergy
  exact add_le_add ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb1))
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb2))

end CriticalCollapse.Mgi284
