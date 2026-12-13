module

public import CriticalCollapse.Proofs.Mgv242.QuarticBoundary

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory Mg155 Cont180

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
include hΛ hρ₀ hm hd hDp hv ha2 hu h01 h1a

omit hρ₀ hm ha2 in
lemma generatorRadius_outer' {t : ℝ} (ht : t ∈ Icc u₀ u₁) :
    generatorRadius hd hDp hv hu (uB D r t) (r (u₀,a)) = r (t,a) := by
  have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
  have hx : r (u₀,a) ∈ Icc (r (u₀,t)) (r (u₀,a)) :=
    ⟨(slice_radius_lt hd hΛ hDp hv hu htI).le, le_rfl⟩
  have hs := sliceInverse_spec hd hDp hv hu (x := r (u₀,a))
    ⟨(hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨hu.2.le, le_rfl⟩)).1, le_rfl⟩
  have : sliceInverse r u₀ a (r (u₀,a)) = a :=
    (radius_slice_strictMono hd hDp hv hu).injOn hs.1 ⟨hu.2.le, le_rfl⟩ hs.2
  rw [generatorRadius_eq' hd hΛ hDp hv hu rfl htI hx, this]

omit hρ₀ hm ha2 h01 h1a hu in
/-- `(∂_rψ)²/r = ((3/2)X + r ∂_r X)²` for `r > 0` (MASS-GAP L383). -/
lemma psi_deriv_sq_div {q : ℝ × ℝ} (hq : q ∈ bondiImage D r a) (hq0 : 0 < q.2) :
    partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 =
      (3 / 2 * bondiX D r φ a q + q.2 * partialV (bondiImage D r a) (bondiX D r φ a) q) ^ 2 := by
  have ha : 0 < a := by
    obtain ⟨p, hp, -⟩ := hq
    have := (mem_deltaP_iff.1 hp)
    linarith [this.2.2.1, this.2.2.2, this.1]
  rw [bondiPsi_partialV_eq hΛ hd ha hDp hv hq]
  have h32 : q.2 ^ (3 / 2 : ℝ) = q.2 * q.2 ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' hq0.le (by norm_num)]; norm_num
  have hsq : (q.2 ^ (1 / 2 : ℝ)) ^ 2 = q.2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  rw [h32]
  have : (3 / 2 * q.2 ^ (1 / 2 : ℝ) * bondiX D r φ a q + q.2 * q.2 ^ (1 / 2 : ℝ) *
      partialV (bondiImage D r a) (bondiX D r φ a) q) ^ 2 =
      (q.2 ^ (1 / 2 : ℝ)) ^ 2 * (3 / 2 * bondiX D r φ a q + q.2 *
        partialV (bondiImage D r a) (bondiX D r φ a) q) ^ 2 := by ring
  rw [this, hsq]
  field_simp

/-- Integrability in `s` of the slice integrals `∫₀^{R(s)} (∂_rψ)²/r dr` over `[u_B(u₀),u_B(u₁)]`. -/
lemma quartic_slice_integrable :
    IntervalIntegrable (fun s => ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)),
      partialV (bondiImage D r a) (bondiPsi D r φ a) (s, y) ^ 2 / y) volume
      (uB D r u₀) (uB D r u₁) := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have ha0 : 0 ≤ a := ha.le
  have hm' := uB_strictMono hd hDp hΛ ha0
  set s0 := uB D r u₀ with hs0
  set s1 := uB D r u₁ with hs1
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01, h1a.le⟩ h01
  set T : ℝ → ℝ := Function.invFunOn (uB D r) (Icc 0 a) with hT
  have hTc : ContinuousOn T (uB D r '' Icc 0 a) :=
    Gt36P.Chart.gt36_continuousOn_invFunOn isCompact_Icc (uB_continuous hd hDp hΛ ha0)
      hm'.injOn
  have hTt : ∀ t ∈ Icc 0 a, T (uB D r t) = t := fun t ht => hm'.injOn.leftInvOn_invFunOn ht
  have hs_img : ∀ s ∈ Icc s0 s1, s ∈ uB D r '' Icc 0 a := by
    intro s hs
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    exact ⟨t, ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le⟩, hts⟩
  set Rf : ℝ → ℝ := fun s => r (T s, a) with hRf
  have hrc : ContinuousOn r D := hd.2.2.2.2.2.1.2.2.2.1.continuousOn
  have hRc : ContinuousOn Rf (Icc s0 s1) := by
    refine hrc.comp ((hTc.mono hs_img).prodMk continuousOn_const) (fun s hs => ?_)
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have : T s = t := by rw [← hts]; exact hTt t ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le⟩
    simp only [this]
    exact hDp (mem_deltaP_iff.mpr ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le, le_rfl,
      ht.2.trans_lt h1a⟩)
  have hRf_eq : ∀ s ∈ Icc s0 s1, Rf s = generatorRadius hd hDp hv hu s (r (u₀,a)) := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    rw [generatorRadius_outer' hΛ hd hDp hv hu h01 h1a ht, hRf]
    simp only [hTt t ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le⟩]
  have hRle : ∀ s ∈ Icc s0 s1, Rf s ≤ r (u₀,a) := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    rw [hRf]
    simp only [hTt t ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le⟩]
    exact radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 ⟨ht.1, ht.2.trans_lt h1a⟩
      (ht.2.trans_lt h1a).le le_rfl
  have hRnn : ∀ s ∈ Icc s0 s1, 0 ≤ Rf s := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    rw [hRf]
    simp only [hTt t ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le⟩]
    exact slice_radius_nonneg hd hΛ hDp hv hu ⟨ht.1, (ht.2.trans_lt h1a).le⟩
      (ht.2.trans_lt h1a) ⟨(ht.2.trans_lt h1a).le, le_rfl⟩
  have hrs0 : 0 ≤ r (u₀,a) :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨hu.2.le, le_rfl⟩)).1
  -- the compact region
  set Om : Set (ℝ × ℝ) := (Icc s0 s1 ×ˢ Icc (0 : ℝ) (r (u₀,a))) ∩ {p | p.2 ≤ Rf p.1} with hOm
  have hOm_closed : IsClosed Om := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => Rf p.1 - p.2) (Icc s0 s1 ×ˢ Icc (0 : ℝ) (r (u₀,a))) :=
      (hRc.comp continuousOn_fst (fun p hp => hp.1)).sub continuousOn_snd
    have := hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Ici (a := (0 : ℝ)))
    convert this using 2
    ext p
    simp [sub_nonneg]
  have hOm_compact : IsCompact Om :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hOm_closed inter_subset_left
  have hbI : ∀ p ∈ Om, p ∈ bondiImage D r a := by
    rintro ⟨s, y⟩ ⟨⟨hs, hy⟩, hyR⟩
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
    have : Rf (uB D r t) = r (t,a) := by
      rw [hRf]; simp only [hTt t ⟨hu.1.trans ht.1, htI.2.le⟩]
    have hyR' : y ≤ r (t,a) := by simpa [this] using hyR
    obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu htI ⟨hy.1, hyR'⟩
    exact ⟨(t,v), hp, he⟩
  have hXc : ContinuousOn (bondiX D r φ a) (bondiImage D r a) := fun q hq =>
    (bondiX_differentiableWithinAt hΛ hd ha hDp hv hq).continuousWithinAt
  have hX'c := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  set G : ℝ × ℝ → ℝ := fun q => (3 / 2 * bondiX D r φ a q + q.2 *
      partialV (bondiImage D r a) (bondiX D r φ a) q) ^ 2 with hG
  have hGc : ContinuousOn G Om := by
    have : ContinuousOn G (bondiImage D r a) :=
      ((continuousOn_const.mul hXc).add (continuousOn_snd.mul hX'c)).pow 2
    exact this.mono hbI
  have hint2 : Integrable (Om.indicator G) volume := by
    rw [integrable_indicator_iff hOm_closed.measurableSet]
    exact hGc.integrableOn_compact hOm_compact
  have hint1 : Integrable (fun s => ∫ y, Om.indicator G (s, y)) volume := by
    have : Integrable (Om.indicator G) ((volume : Measure ℝ).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hint2
    exact this.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs01]
  refine hint1.integrableOn.congr_fun (fun s hs => ?_) measurableSet_Ioc
  have hs' : s ∈ Icc s0 s1 := ⟨hs.1.le, hs.2⟩
  show ∫ y, Om.indicator G (s, y) = _
  have e1 : ∀ y, Om.indicator G (s, y) = (Icc 0 (Rf s)).indicator (fun y => G (s, y)) y := by
    intro y
    by_cases hy : y ∈ Icc 0 (Rf s)
    · have : (s, y) ∈ Om := ⟨⟨hs', hy.1, hy.2.trans (hRle s hs')⟩, hy.2⟩
      rw [indicator_of_mem this, indicator_of_mem hy]
    · have : (s, y) ∉ Om := by
        rintro ⟨⟨-, h1, h2⟩, h3⟩
        exact hy ⟨h1, h3⟩
      rw [indicator_of_notMem this, indicator_of_notMem hy]
  simp_rw [e1]
  rw [integral_indicator measurableSet_Icc, ← hRf_eq s hs', integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hRnn s hs')]
  rw [intervalIntegral.integral_of_le (hRnn s hs'), intervalIntegral.integral_of_le (hRnn s hs')]
  refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
  have hsec : (s, y) ∈ bondiImage D r a := hbI _ ⟨⟨hs', hy.1.le, hy.2.trans (hRle s hs')⟩, hy.2⟩
  exact (psi_deriv_sq_div hΛ hd hDp hv hsec hy.1).symm


/-- Quartic boundary bound (MASS-GAP L411, Step 6), integrated in `s`:
`∫_{u₀}^{u₁} |Λ|γψ⁴/(4r)(χ_{u₀,r_*}(s)) ds ≤ (2|Λ|r_*²/δ²) ∬_{𝒟_{u₁,r_*}} (∂_rψ)²/r dVol`. -/
lemma quartic_boundary_integrated :
    ∫ s in (uB D r u₀)..(uB D r u₁),
        |Λ| * bondiGam D Ω r a (s, generatorRadius hd hDp hv hu s (r (u₀,a))) *
          bondiPsi D r φ a (s, generatorRadius hd hDp hv hu s (r (u₀,a))) ^ 4 /
            (4 * generatorRadius hd hDp hv hu s (r (u₀,a))) ≤
      2 * |Λ| * r (u₀,a) ^ 2 / (1 - Elem.dataMass Λ R φd ρ₀) ^ 2 *
        ∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)),
          partialV (bondiImage D r a) (bondiPsi D r φ a) (s, y) ^ 2 / y := by
  have ha0 : 0 ≤ a := hu.1.trans hu.2.le
  have hm' := uB_strictMono hd hDp hΛ ha0
  set δ := 1 - Elem.dataMass Λ R φd ρ₀ with hδdef
  have hδ : 0 < δ := (Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).1
  set s0 := uB D r u₀ with hs0
  set s1 := uB D r u₁ with hs1
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01, h1a.le⟩ h01
  have hΛa := abs_nonneg Λ
  have hrs0 : 0 ≤ r (u₀,a) :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨hu.2.le, le_rfl⟩)).1
  have hC0 : 0 ≤ 2 * |Λ| * r (u₀,a) ^ 2 / δ ^ 2 := by positivity
  have hRH := quartic_slice_integrable hΛ hρ₀ hm hd hDp hv ha2 hu h01 h1a (φ := φ)
  have hpt : ∀ s ∈ Icc s0 s1,
      |Λ| * bondiGam D Ω r a (s, generatorRadius hd hDp hv hu s (r (u₀,a))) *
          bondiPsi D r φ a (s, generatorRadius hd hDp hv hu s (r (u₀,a))) ^ 4 /
            (4 * generatorRadius hd hDp hv hu s (r (u₀,a))) ≤
      2 * |Λ| * r (u₀,a) ^ 2 / δ ^ 2 *
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)),
          partialV (bondiImage D r a) (bondiPsi D r φ a) (s, y) ^ 2 / y := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    rw [generatorRadius_outer' hΛ hd hDp hv hu h01 h1a ht]
    exact (quartic_boundary_slice hΛ hρ₀ hm hd hDp hv ha2 hu h1a (φ := φ) ht).2
  by_cases hint : IntervalIntegrable (fun s =>
      |Λ| * bondiGam D Ω r a (s, generatorRadius hd hDp hv hu s (r (u₀,a))) *
          bondiPsi D r φ a (s, generatorRadius hd hDp hv hu s (r (u₀,a))) ^ 4 /
            (4 * generatorRadius hd hDp hv hu s (r (u₀,a)))) volume s0 s1
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hs01 hint (hRH.const_mul _) hpt
  · rw [intervalIntegral.integral_undef hint]
    refine mul_nonneg hC0 (intervalIntegral.integral_nonneg hs01 (fun s hs => ?_))
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    rw [generatorRadius_outer' hΛ hd hDp hv hu h01 h1a ht]
    refine intervalIntegral.integral_nonneg ?_ (fun y hy => by have := hy.1; positivity)
    exact slice_radius_nonneg hd hΛ hDp hv hu ⟨ht.1, (ht.2.trans_lt h1a).le⟩
      (ht.2.trans_lt h1a) ⟨(ht.2.trans_lt h1a).le, le_rfl⟩

end
end CriticalCollapse.Mgv242
