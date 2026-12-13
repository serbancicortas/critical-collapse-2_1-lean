module

public import CriticalCollapse.Model.IsDevelopment
public import CriticalCollapse.Proofs.BPIds2.Geometry
public import CriticalCollapse.Proofs.DoubleNull.GT02
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity
public import CriticalCollapse.Proofs.Ident.MassProp
public import CriticalCollapse.Proofs.Gt06b.GT06

@[expose] public section

namespace CriticalCollapse.BpMon4

/-- Graph node GT-08(a) and the shared
wave-radius input to BP-MON(b): the frozen
radius wave equation, with its nonpositive and off-centre strict signs. -/
theorem gt08_radiusMixedEquation
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (hΛ : Λ < 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D r) p = Λ * Ω2 p * r p / 2 ∧
      partialU D (partialV D r) p ≤ 0 ∧
      (p ∉ centerLine → partialU D (partialV D r) p < 0) := by
  have hsol := hdev.2.2.2.2.2.1
  have hwave := (hsol.2.2.2.2.2.2 p hp).2.1
  have hid : partialU D (partialV D r) p = Λ * Ω2 p * r p / 2 := by
    linarith
  have hr := hdev.2.2.2.2.2.2.1 p hp
  have hΩ := hsol.2.2.2.2.2.1 p hp
  refine ⟨hid, ?_, ?_⟩
  · have hn := mul_nonpos_of_nonpos_of_nonneg hΛ.le (mul_nonneg hΩ.le hr.1)
    nlinarith
  · intro hoff
    have hrpos : 0 < r p := by
      rcases lt_or_eq_of_le hr.1 with hp0 | hz
      · exact hp0
      · exact False.elim (hoff (hr.2.mp hz.symm))
    have hneg : Λ * Ω2 p * r p < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hΛ hΩ) hrpos
    rw [hid]
    linarith

/-- Graph node GT-08(b): the incoming radius
derivative is strictly negative throughout a development. The proof integrates
the nonpositive mixed-radius equation from the diagonal centre point. -/
theorem gt08_duRadiusNegative
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (hΛ : Λ < 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D r p < 0 := by
  obtain ⟨u, v⟩ := p
  have hdom := hdev.2.1 hp
  have hdiagDom : (u, u) ∈ domainOfDependence rIn := by
    change 0 ≤ u ∧ u ≤ u ∧ u ≤ 2 * rIn
    exact ⟨hdom.1, le_rfl, le_trans hdom.2.1 hdom.2.2⟩
  have hdiag : (u, u) ∈ D :=
    hdev.2.2.2.1 (u, v) hp (u, u) hdiagDom le_rfl hdom.2.1
  have hreg := BPIds2.gt04_regularCentre_of_isDevelopment hdev
  obtain ⟨a, ha, hduCentre, -, -, -, -⟩ :=
    (BPIds2.gt04_regularCentre_first hreg hdiag).1
  have hsol := hdev.2.2.2.2.2.1
  have hunique := hsol.2.1
  have hr3 : ContDiffOn ℝ 3 r D := by
    have hr := hsol.2.2.2.1
    exact hr.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hpartialU : ContDiffOn ℝ 1 (partialU D r) D :=
    DoubleNull.contDiffOn_partialU (n := 1) hr2 hunique
  have hseg : ∀ s ∈ Set.uIcc u v, (u, s) ∈ D := by
    intro s hs
    have huv : u ≤ s ∧ s ≤ v := by
      rw [Set.uIcc_of_le hdom.2.1] at hs
      exact hs
    have hqdom : (u, s) ∈ domainOfDependence rIn := by
      change 0 ≤ u ∧ u ≤ s ∧ s ≤ 2 * rIn
      exact ⟨hdom.1, huv.1, le_trans huv.2 hdom.2.2⟩
    exact hdev.2.2.2.1 (u, v) hp (u, s) hqdom le_rfl huv.2
  have hftc := Energy2.integral_partialV_segment hunique hpartialU hseg
  have hInt : (∫ s in u..v, partialV D (partialU D r) (u, s)) ≤ 0 := by
    have hneg : 0 ≤ ∫ s in u..v, -partialV D (partialU D r) (u, s) := by
      apply intervalIntegral.integral_nonneg hdom.2.1
      intro s hs
      have hq : (u, s) ∈ D := hseg s (by
        rw [Set.uIcc_of_le hdom.2.1]
        exact hs)
      have hpi := DoubleNull.mem_closure_interior_of_isDevelopment hdev hq
      have hcomm := DoubleNull.partialU_partialV_comm hr2 hunique hq hpi
      have hsign := (gt08_radiusMixedEquation hdev hΛ hq).2.1
      rw [hcomm] at hsign
      linarith
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  rw [hftc] at hInt
  linarith

/-- Graph node GT-08(e): the landed Hawking-mass
propagation identities give the three derivative signs used in its monotonicity
and mass conclusions. -/
theorem gt08_massDerivativeSigns
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (hΛ : Λ < 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (fun q => hawkingMass Λ D Ω2 r q) p ≥ 0 ∧
      (0 ≤ partialV D r p →
        partialU D (fun q => hawkingMass Λ D Ω2 r q) p ≤ 0) ∧
      (partialV D r p ≤ 0 →
        0 ≤ partialU D (fun q => hawkingMass Λ D Ω2 r q) p) := by
  have hsol := hdev.2.2.2.2.2.1
  have hpi := DoubleNull.mem_closure_interior_of_isDevelopment hdev hp
  have hprop := Ident.hmp_hawkingMass_propagation hsol hp hpi
  have hdu := gt08_duRadiusNegative hdev hΛ hp
  have hr := hdev.2.2.2.2.2.2.1 p hp
  have hΩ := hsol.2.2.2.2.2.1 p hp
  have hInv : 0 < (Ω2 p)⁻¹ := inv_pos.mpr hΩ
  have hphiV : 0 ≤ (partialV D φ p) ^ 2 := sq_nonneg _
  have hphiU : 0 ≤ (partialU D φ p) ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [hprop.1]
    have hfactor : 0 ≤ -4 * (Ω2 p)⁻¹ * partialU D r p := by
      have hmul := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) (le_of_lt hInv))
        (le_of_lt (neg_pos.mpr hdu))
      nlinarith
    have hprod := mul_nonneg (mul_nonneg hfactor hr.1) hphiV
    nlinarith
  · intro hvr
    rw [hprop.2]
    have hfactor : -4 * (Ω2 p)⁻¹ * partialV D r p ≤ 0 := by
      have hmul := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) (le_of_lt hInv)) hvr
      nlinarith
    have hbase : -4 * (Ω2 p)⁻¹ * partialV D r p * r p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hfactor hr.1
    have hprod := mul_nonpos_of_nonpos_of_nonneg hbase hphiU
    nlinarith
  · intro hvr
    rw [hprop.2]
    have hfactor : 0 ≤ -4 * (Ω2 p)⁻¹ * partialV D r p := by
      have hmul := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) (le_of_lt hInv))
        (neg_nonneg.mpr hvr)
      nlinarith
    have hprod := mul_nonneg (mul_nonneg hfactor hr.1) hphiU
    nlinarith

/-- Graph node GT-08(c), first bound:
integrating the mixed-radius equation from the initial cone gives `d_v r ≤ 1/2`. -/
theorem gt08_dvRadiusHalf
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (hΛ : Λ < 0) {u v : ℝ} (hp : (u, v) ∈ D) :
    partialV D r (u, v) ≤ 1 / 2 := by
  have hdom := hdev.2.1 hp
  have hsol := hdev.2.2.2.2.2.1
  have huni := hsol.2.1
  have hr3 : ContDiffOn ℝ 3 r D := by
    have hr := hsol.2.2.2.1
    exact hr.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hdvreg : ContDiffOn ℝ 1 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hr2 huni
  have hseg : ∀ s ∈ Set.uIcc 0 u, (s, v) ∈ D := by
    intro s hs
    have hsu : 0 ≤ s ∧ s ≤ u := by
      rw [Set.uIcc_of_le hdom.1] at hs
      exact hs
    have hqdom : (s, v) ∈ domainOfDependence rIn := by
      change 0 ≤ s ∧ s ≤ v ∧ v ≤ 2 * rIn
      exact ⟨hsu.1, le_trans hsu.2 hdom.2.1, hdom.2.2⟩
    have hcone : (0, v) ∈ initialCone rIn := by
      change 0 = 0 ∧ 0 ≤ v ∧ v ≤ 2 * rIn
      exact ⟨rfl, le_trans hdom.1 hdom.2.1, hdom.2.2⟩
    exact hdev.2.2.2.1 (u, v) hp (s, v) hqdom hsu.2 le_rfl
  have hnonpos : ∀ s ∈ Set.uIcc 0 u, partialU D (partialV D r) (s, v) ≤ 0 := by
    intro s hs
    exact (gt08_radiusMixedEquation hdev hΛ (hseg s hs)).2.1
  have hline : ContinuousOn (fun s : ℝ => (s, v)) (Set.uIcc 0 u) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hdercont : ContinuousOn (fun s : ℝ => partialU D (partialV D r) (s, v))
      (Set.uIcc 0 u) := by
    have hc := (DoubleNull.contDiffOn_partialU (n := 0)
      (by simpa using hdvreg) huni).continuousOn
    exact hc.comp hline (fun s hs => hseg s hs)
  have hleInt := intervalIntegral.integral_mono_on hdom.1
    hdercont.intervalIntegrable (intervalIntegrable_const (μ := MeasureTheory.volume))
    (fun s hs => hnonpos s (by rw [Set.uIcc_of_le hdom.1]; exact hs))
  have hftc := Energy2.integral_partialU_segment huni hdvreg hseg
  have hconeV : partialV D r (0, v) = 1 / 2 := by
    exact Gt06b.gt06_coneRadiusDerivative hdev
      ⟨le_trans hdom.1 hdom.2.1, hdom.2.2⟩
  rw [hftc, hconeV] at hleInt
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_zero] at hleInt
  nlinarith [hleInt]

/-- Graph node GT-08(c), radius bound:
integrating `d_v r ≤ 1/2` from the centre gives `r ≤ (v-u)/2`. -/
theorem gt08_radiusFlatBound
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (hΛ : Λ < 0) {u v : ℝ} (hp : (u, v) ∈ D) :
    0 ≤ r (u, v) ∧ r (u, v) ≤ (v - u) / 2 := by
  have hdom := hdev.2.1 hp
  have hsol := hdev.2.2.2.2.2.1
  have huni := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r D := by
    have hr := hsol.2.2.2.1
    have hr3 : ContDiffOn ℝ 3 r D := hr.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
    exact hr3.of_le (by norm_num)
  have hseg : ∀ s ∈ Set.uIcc u v, (u, s) ∈ D := by
    intro s hs
    have huv : u ≤ s ∧ s ≤ v := by
      rw [Set.uIcc_of_le hdom.2.1] at hs
      exact hs
    have hqdom : (u, s) ∈ domainOfDependence rIn :=
      ⟨hdom.1, huv.1, le_trans huv.2 hdom.2.2⟩
    exact hdev.2.2.2.1 (u, v) hp (u, s) hqdom le_rfl huv.2
  have hrad1 : ContDiffOn ℝ 1 r D := hr2.of_le (by norm_num)
  have hftc := Energy2.integral_partialV_segment huni hrad1 hseg
  have hdiagDom : (u, u) ∈ domainOfDependence rIn := by
    change 0 ≤ u ∧ u ≤ u ∧ u ≤ 2 * rIn
    exact ⟨hdom.1, le_rfl, le_trans hdom.2.1 hdom.2.2⟩
  have hdiag := hdev.2.2.2.1 (u, v) hp (u, u) hdiagDom le_rfl hdom.2.1
  have hrdiag : r (u, u) = 0 := (hdev.2.2.2.2.2.2.1 (u, u) hdiag).2.mpr rfl
  have hrad1 : ContDiffOn ℝ 1 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 1) (hr2.of_le (by norm_num)) huni
  have hcont : ContinuousOn (fun s : ℝ => partialV D r (u, s)) (Set.uIcc u v) := by
    have hc := hrad1.continuousOn
    exact hc.comp (continuous_const.prodMk continuous_id).continuousOn hseg
  have hInt : (∫ s in u..v, partialV D r (u, s)) ≤ (∫ s in u..v, (1 / 2 : ℝ)) := by
    apply intervalIntegral.integral_mono_on hdom.2.1 hcont.intervalIntegrable
      (intervalIntegrable_const (μ := MeasureTheory.volume))
    intro s hs
    have hsuv : u ≤ s ∧ s ≤ v := hs
    have hsuI : s ∈ Set.uIcc u v := by
      rw [Set.uIcc_of_le hdom.2.1]
      exact hs
    have hqdom : (u, s) ∈ domainOfDependence rIn :=
      ⟨hdom.1, hsuv.1, le_trans hsuv.2 hdom.2.2⟩
    have hq := hdev.2.2.2.1 (u, v) hp (u, s) hqdom le_rfl hsuv.2
    exact gt08_dvRadiusHalf hdev hΛ hq
  rw [hftc, hrdiag] at hInt
  have hrnonneg := (hdev.2.2.2.2.2.2.1 (u, v) hp).1
  rw [intervalIntegral.integral_const] at hInt
  constructor
  · exact hrnonneg
  · simpa [smul_eq_mul, div_eq_mul_inv] using hInt

/-- Graph node GT-08(d): at every point whose
incoming diagonal centre point belongs to the development, the outgoing radius
derivative is bounded below by its strictly positive centre value. -/
theorem gt08_diagonalLowerBound
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (hΛ : Λ < 0) {u v : ℝ} (hp : (u, v) ∈ D) (hdiag : (v, v) ∈ D) :
    partialV D r (u, v) ≥ partialV D r (v, v) ∧ 0 < partialV D r (v, v) := by
  have hdom := hdev.2.1 hp
  have hsol := hdev.2.2.2.2.2.1
  have huni := hsol.2.1
  have hr3 : ContDiffOn ℝ 3 r D := by
    have hr := hsol.2.2.2.1
    exact hr.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hdvreg : ContDiffOn ℝ 1 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hr2 huni
  have hseg : ∀ s ∈ Set.uIcc u v, (s, v) ∈ D := by
    intro s hs
    have huv : u ≤ s ∧ s ≤ v := by
      rw [Set.uIcc_of_le hdom.2.1] at hs
      exact hs
    have hqdom : (s, v) ∈ domainOfDependence rIn :=
      ⟨le_trans hdom.1 huv.1, huv.2, hdom.2.2⟩
    exact hdev.2.2.2.1 (v, v) hdiag (s, v) hqdom huv.2 le_rfl
  have hsign : ∀ s ∈ Set.uIcc u v, partialU D (partialV D r) (s, v) ≤ 0 := by
    intro s hs
    exact (gt08_radiusMixedEquation hdev hΛ (hseg s hs)).2.1
  have hline : ContinuousOn (fun s : ℝ => (s, v)) (Set.uIcc u v) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hdercont : ContinuousOn (fun s : ℝ => partialU D (partialV D r) (s, v))
      (Set.uIcc u v) := by
    have hc := (DoubleNull.contDiffOn_partialU (n := 0)
      (by simpa using hdvreg) huni).continuousOn
    exact hc.comp hline hseg
  have hInt : (∫ s in u..v, partialU D (partialV D r) (s, v)) ≤ 0 := by
    have hmono := intervalIntegral.integral_mono_on hdom.2.1 hdercont.intervalIntegrable
      (intervalIntegrable_const (μ := MeasureTheory.volume)) (fun s hs => by
        exact hsign s (by rw [Set.uIcc_of_le hdom.2.1]; exact hs))
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hftc := Energy2.integral_partialU_segment huni hdvreg hseg
  have hcentre :
      partialV D r (v, v) > 0 := by
    have hreg := BPIds2.gt04_regularCentre_of_isDevelopment hdev
    obtain ⟨a, ha, -, hdv, -, -, -⟩ := (BPIds2.gt04_regularCentre_first hreg hdiag).1
    rw [hdv]
    exact ha
  have hdiff : partialV D r (v, v) - partialV D r (u, v) ≤ 0 := by
    rw [hftc] at hInt
    linarith
  exact ⟨by linarith, hcentre⟩

end CriticalCollapse.BpMon4
