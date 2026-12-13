module

public import CriticalCollapse.Proofs.Mgh1290.HardyIbp
public import CriticalCollapse.Proofs.Mgi284.WeightedRadial

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H1-IMP#weighted-energy`:
r⁻ρ times a continuous factor is integrable on compact truncated regions,
including the centre, for ρ<1. -/
theorem weighted_integrableOn_compact {K : Set (ℝ × ℝ)} {s0 s1 R ρ : ℝ}
    {G : ℝ × ℝ → ℝ} (hR : 0 ≤ R) (hρ : ρ < 1) (hK : IsCompact K)
    (hbox : K ⊆ Icc s0 s1 ×ˢ Icc 0 R) (hG : ContinuousOn G K) :
    IntegrableOn (fun q => q.2 ^ (-ρ) * G q) K volume := by
  have hw : IntervalIntegrable (fun x : ℝ => x ^ (-ρ)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hwi : IntegrableOn (fun x : ℝ => x ^ (-ρ)) (Icc 0 R) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR).mp hw
  have hprod : IntegrableOn (fun q : ℝ × ℝ => q.2 ^ (-ρ)) (Icc s0 s1 ×ˢ Icc 0 R) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hwi.comp_snd (volume.restrict (Icc s0 s1))
  exact (hprod.mono_set hbox).mul_continuousOn hG hK

section
variable {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀, a)))
  {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
  (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩)
include hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v

/-- Graph node `MG-H1-IMP#weighted-energy`:
the iterated radial integrals of the weighted source densities are integrable in
generator time, despite their r⁻ρ centre singularity. -/
theorem weighted_slice_integral_intervalIntegrable {F G : ℝ × ℝ → ℝ}
    (hρ : ρ < 1)
    (hG : ContinuousOn G (bondiImage D r a))
    (hFG : ∀ q ∈ bondiImage D r a, 0 < q.2 → F q = q.2 ^ (-ρ) * G q) :
    IntervalIntegrable
      (fun s => ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, F (s, y))
      volume (uB D r u₀) (uB D r u₁) := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  set s0 := uB D r u₀
  set s1 := uB D r u₁
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01, h1a.le⟩ h01
  obtain ⟨hval, hRc⟩ := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  set Rf : ℝ → ℝ := fun s => generatorRadius hd hDp hv hu s r₁
  set Om : Set (ℝ × ℝ) := (Icc s0 s1 ×ˢ Icc (0 : ℝ) r₁) ∩ {p | p.2 ≤ Rf p.1}
  have hOm_closed : IsClosed Om := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => Rf p.1 - p.2) (Icc s0 s1 ×ˢ Icc (0 : ℝ) r₁) :=
      (hRc.comp continuousOn_fst (fun p hp => hp.1)).sub continuousOn_snd
    have hpre := hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Ici (a := (0 : ℝ)))
    convert hpre using 2
    ext p
    simp [sub_nonneg]
  have hOm_compact : IsCompact Om :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hOm_closed inter_subset_left
  have hbI : ∀ p ∈ Om, p ∈ bondiImage D r a := by
    rintro ⟨s, y⟩ ⟨⟨hs, hy⟩, hyR⟩
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
    have hyR' : y ≤ r (t, a) := hyR.trans (hval t ht).2.2.2
    obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu htI ⟨hy.1, hyR'⟩
    exact ⟨(t, v), hp, he⟩
  let W : ℝ × ℝ → ℝ := fun q => q.2 ^ (-ρ) * G q
  have hint2 : Integrable (Om.indicator W) volume := by
    rw [integrable_indicator_iff hOm_closed.measurableSet]
    exact weighted_integrableOn_compact hr₁.1.le hρ hOm_compact inter_subset_left (hG.mono hbI)
  have hint1 : Integrable (fun s => ∫ y, Om.indicator W (s, y)) volume := by
    have : Integrable (Om.indicator W) ((volume : Measure ℝ).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hint2
    exact this.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs01]
  refine hint1.integrableOn.congr_fun (fun s hs => ?_) measurableSet_Ioc
  have hs' : s ∈ Icc s0 s1 := ⟨hs.1.le, hs.2⟩
  obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs'
  have hRf0 : 0 ≤ Rf s := by rw [← hts]; exact (hval t ht).2.1
  have hRfle : Rf s ≤ r₁ := by rw [← hts]; exact (hval t ht).2.2.1
  show ∫ y, Om.indicator W (s, y) = _
  have e1 : ∀ y, Om.indicator W (s, y) = (Icc 0 (Rf s)).indicator (fun y => W (s, y)) y := by
    intro y
    by_cases hy : y ∈ Icc 0 (Rf s)
    · have : (s, y) ∈ Om := ⟨⟨hs', hy.1, hy.2.trans hRfle⟩, hy.2⟩
      rw [indicator_of_mem this, indicator_of_mem hy]
    · have : (s, y) ∉ Om := by
        rintro ⟨⟨-, h1, h2⟩, h3⟩
        exact hy ⟨h1, h3⟩
      rw [indicator_of_notMem this, indicator_of_notMem hy]
  simp_rw [e1]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hRf0, intervalIntegral.integral_of_le hRf0,
    intervalIntegral.integral_of_le hRf0]
  refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
  have hsec : (s, y) ∈ bondiImage D r a := hbI _ ⟨⟨hs', hy.1.le, hy.2.trans hRfle⟩, hy.2⟩
  exact (hFG (s, y) hsec hy.1).symm

/-- Graph node `MG-H1-IMP#weighted-energy`:
every fixed radial slice of a source density with an r⁻ρ continuous factor is integrable. -/
theorem weighted_fixed_slice_intervalIntegrable {F G : ℝ × ℝ → ℝ}
    (hρ : ρ < 1) (hG : ContinuousOn G (bondiImage D r a))
    (hFG : ∀ q ∈ bondiImage D r a, 0 < q.2 → F q = q.2 ^ (-ρ) * G q)
    {t : ℝ} (ht : t ∈ Icc u₀ u₁) :
    IntervalIntegrable (fun y => F (uB D r t,y)) volume 0
      (generatorRadius hd hDp hv hu (uB D r t) r₁) := by
  have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
  have hval := (generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v).1 t ht
  let b := generatorRadius hd hDp hv hu (uB D r t) r₁
  have hsec : MapsTo (fun y : ℝ => (uB D r t,y)) (Icc 0 b) (bondiImage D r a) := by
    intro y hy
    obtain ⟨v, _, hp, he⟩ := section_mem hΛ hd hDp hv hu htI ⟨hy.1, hy.2.trans hval.2.2.2⟩
    exact ⟨(t,v), hp, he⟩
  have hGc := hG.comp (continuousOn_const.prodMk continuousOn_id) hsec
  have hi := weightedRadial_integrable hval.2.1 hρ hGc
  apply hi.congr_uIoo
  intro y hy
  rw [uIoo_of_le hval.2.1] at hy
  exact (hFG (uB D r t,y) (hsec ⟨hy.1.le, hy.2.le⟩) hy.1).symm

end

end CriticalCollapse.Mgi284
