module

public import CriticalCollapse.Proofs.BpTsc.SegmentCalculus

@[expose] public section

namespace CriticalCollapse.BpTsc

open Set Filter Model2
open scoped Topology

/-- The scalar amplitude √r ∂ᵤφ used in Step C, BRANCH-POSITIVE L.430. -/
noncomputable def amplitude (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (r p) * partialU D φ p

/-- The difference ζ of scalar amplitudes, BRANCH-POSITIVE L.426-430. -/
noncomputable def zeta (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (u v₁ v₂ : ℝ) : ℝ := amplitude D r φ (u,v₂)-amplitude D r φ (u,v₁)

/-- The mass difference m₂-m₁, BRANCH-POSITIVE L.425-430. -/
noncomputable def massDifference (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ)
    (v₁ v₂ u : ℝ) : ℝ := hawkingMass Λ D Ω2 r (u,v₂)-hawkingMass Λ D Ω2 r (u,v₁)

/-- The normalized mass difference η, BRANCH-POSITIVE L.427. -/
noncomputable def eta (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ)
    (v₁ v₂ u : ℝ) : ℝ := massDifference Λ D Ω2 r v₁ v₂ u / (|Λ| * r (u,v₂)^2)

/-- The positive lapse ratio excess K, BRANCH-POSITIVE L.430. -/
noncomputable def lapseExcess (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ)
    (u v₁ v₂ : ℝ) : ℝ := renormLapse D Ω2 r (u,v₂) / renormLapse D Ω2 r (u,v₁) - 1

/-- Graph node BP-TSC#stepC-differential-inequality, Step C.1
(BRANCH-POSITIVE L.430): incoming mass flux in scalar-amplitude form. -/
theorem bpTsc_duMass_amplitude {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : 0 < partialV D r p) :
    partialU D (hawkingMass Λ D Ω2 r) p =
      -(4 / renormLapse D Ω2 r p) * amplitude D r φ p ^ 2 := by
  rw [(Ident.hmp_hawkingMass_propagation hdev.2.2.2.2.2.1 hp
    (DoubleNull.mem_closure_interior_of_isDevelopment hdev hp)).2]
  have hΩ := hdev.2.2.2.2.2.1.2.2.2.2.2.1 p hp
  unfold amplitude renormLapse
  rw [mul_pow,Real.sq_sqrt (hdev.2.2.2.2.2.2.1 p hp).1]
  field_simp

/-- Graph node BP-TSC#stepC-differential-inequality, Step C.1
(BRANCH-POSITIVE L.430): exact incoming mass-difference identity. -/
theorem bpTsc_stepC_massIdentity {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {u v₁ v₂ : ℝ}
    (hp₁ : (u,v₁) ∈ D) (hp₂ : (u,v₂) ∈ D)
    (hv₁ : 0 < partialV D r (u,v₁)) (hv₂ : 0 < partialV D r (u,v₂)) :
    partialU D (hawkingMass Λ D Ω2 r) (u,v₂) -
        partialU D (hawkingMass Λ D Ω2 r) (u,v₁) =
      -(4 / renormLapse D Ω2 r (u,v₂)) *
        (zeta D r φ u v₁ v₂ ^ 2 + 2 * zeta D r φ u v₁ v₂ * amplitude D r φ (u,v₁) -
          lapseExcess D Ω2 r u v₁ v₂ * amplitude D r φ (u,v₁)^2) := by
  rw [bpTsc_duMass_amplitude hdev hp₁ hv₁,bpTsc_duMass_amplitude hdev hp₂ hv₂]
  have hg₁ := gamma_pos hdev hp₁ hv₁
  have hg₂ := gamma_pos hdev hp₂ hv₂
  unfold zeta lapseExcess
  field_simp
  ring

/-- Graph node BP-TSC#stepC-differential-inequality, Step C.4
(BRANCH-POSITIVE L.433-435): pointwise logarithmic-lapse derivative is at least
the outgoing mass flux divided by the upper radius squared. -/
theorem bpTsc_stepC_logDerivative {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : 0 < partialV D r p)
    (hm : 1 ≤ hawkingMass Λ D Ω2 r p)
    {R : ℝ} (hrR : r p ≤ R) :
    partialV D (hawkingMass Λ D Ω2 r) p / (|Λ| *R^2) ≤
      partialV D (fun q => Real.log (renormLapse D Ω2 r q)) p := by
  let B := 1-hawkingMass Λ D Ω2 r p+|Λ| *r p^2
  have hs := solution_two hdev
  have hru := BpMon4.gt08_duRadiusNegative hdev hΛ hp
  have hΩ := hs.2.2.2.2.2.1 p hp
  have hB : 0 < B := by
    have h := (BPIds2.bpIds_regularTrapped_of_nonpos hΩ hru hΛ.le).1.mp hv
    dsimp [B]
    linarith
  have hr := (hdev.2.2.2.2.2.2.1 p hp).1
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hBR : B ≤ |Λ| *R^2 := by
    have hsq : r p^2 ≤ R^2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq hL.le
    dsimp [B]
    linarith
  have hflux := (BpMon4.gt08_massDerivativeSigns hdev hΛ hp).1
  have hlog : partialV D (fun q => Real.log (renormLapse D Ω2 r q)) p =
      partialV D (hawkingMass Λ D Ω2 r) p / B := by
    rw [Ident.pDvLogGamma_fst hs hp hv.ne']
    have halg := BPIds2.bpIds_massAlgebra_of_nonpos (D := D) (r := r) hΩ.ne' hΛ.le
    change B = -4 * partialU D r p / renormLapse D Ω2 r p at halg
    rw [halg, (Ident.w2_massPropagation hs hp
      (DoubleNull.mem_closure_interior_of_isDevelopment hdev hp)).1]
    unfold renormLapse
    field_simp [hΩ.ne', hv.ne', hru.ne]
  rw [hlog]
  exact div_le_div_of_nonneg_left hflux hB hBR


/-- Graph node BP-TSC#stepC-differential-inequality, regularity input
(BRANCH-POSITIVE L.432): γ is differentiable within D wherever ∂ᵥr is positive. -/
theorem gamma_differentiable {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : 0 < partialV D r p) :
    DifferentiableWithinAt ℝ (renormLapse D Ω2 r) D p := by
  have hs := solution_two hdev
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hs.2.2.1.of_le (by norm_num)
  change DifferentiableWithinAt ℝ (fun q => Ω2 q / partialV D r q) D p
  have hmul := (hΩ1.differentiableOn (by norm_num) p hp).mul
    (((dvRadius_regular hdev).differentiableOn one_ne_zero p hp).inv hv.ne')
  change DifferentiableWithinAt ℝ (fun q => Ω2 q * (partialV D r q)⁻¹) D p at hmul
  simpa only [div_eq_mul_inv] using hmul

/-- Graph node BP-TSC#stepC-differential-inequality, regularity input
(BRANCH-POSITIVE L.432): the lapse trace is continuous on a regular null segment. -/
theorem gamma_trace_continuous {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {u a b : ℝ} (hseg : ∀ v ∈ Icc a b, (u,v) ∈ D ∧ 0 < partialV D r (u,v)) :
    ContinuousOn (fun v => renormLapse D Ω2 r (u,v)) (Icc a b) := by
  have hc : ContinuousOn (fun v : ℝ => (u,v)) (Icc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hm : MapsTo (fun v => (u,v)) (Icc a b) D := fun v hv => (hseg v hv).1
  exact (hdev.2.2.2.2.2.1.2.2.1.continuousOn.comp hc hm).div
    ((dvRadius_regular hdev).continuousOn.comp hc hm) (fun v hv => (hseg v hv).2.ne')

/-- Graph node BP-TSC#stepC-differential-inequality, Step C.2/C.4
(BRANCH-POSITIVE L.432-434): the integral of ∂ᵥ log γ is log(γ₂/γ₁). -/
theorem bpTsc_logGamma_integral {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {u v₁ v₂ : ℝ} (h12 : v₁ < v₂)
    (hseg : ∀ v ∈ Icc v₁ v₂, (u,v) ∈ D ∧ 0 < partialV D r (u,v)) :
    ∫ v in v₁..v₂, partialV D (fun q => Real.log (renormLapse D Ω2 r q)) (u,v) =
      Real.log (renormLapse D Ω2 r (u,v₂) / renormLapse D Ω2 r (u,v₁)) := by
  have hmem : ∀ v ∈ Icc v₁ v₂, (u,v) ∈ D := fun v hv => (hseg v hv).1
  have hgpos : ∀ v ∈ Icc v₁ v₂, 0 < renormLapse D Ω2 r (u,v) :=
    fun v hv => gamma_pos hdev (hmem v hv) (hseg v hv).2
  have hg := gamma_trace_continuous hdev hseg
  have hlogc : ContinuousOn (fun v => Real.log (renormLapse D Ω2 r (u,v))) (Icc v₁ v₂) :=
    hg.log (fun v hv => (hgpos v hv).ne')
  have hs := solution_two hdev
  have hφ1 : ContDiffOn ℝ 1 φ D := hs.2.2.2.2.1.of_le (by norm_num)
  have hφvc := (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hφ1) hs.2.1).continuousOn
  have hc : ContinuousOn (fun v : ℝ => (u,v)) (Icc v₁ v₂) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hqcont : ContinuousOn (fun v => r (u,v) * partialV D φ (u,v)^2 / partialV D r (u,v))
      (Icc v₁ v₂) :=
    ((hs.2.2.2.1.continuousOn.comp hc hmem).mul ((hφvc.comp hc hmem).pow 2)).div
      ((dvRadius_regular hdev).continuousOn.comp hc hmem) (fun v hv => (hseg v hv).2.ne')
  have hdc : ContinuousOn
      (fun v => partialV D (fun q => Real.log (renormLapse D Ω2 r q)) (u,v)) (Icc v₁ v₂) := by
    apply hqcont.congr
    intro v hv
    exact (Ident.pDvLogGamma_fst hs (hmem v hv) (hseg v hv).2.ne')
  rw [outgoing_ftc h12 hmem
    (fun v hv => (gamma_differentiable hdev (hmem v hv) (hseg v hv).2).log (hgpos v hv).ne')
    hlogc hdc]
  exact (Real.log_div (hgpos v₂ ⟨h12.le,le_rfl⟩).ne' (hgpos v₁ ⟨le_rfl,h12.le⟩).ne').symm

/-- Graph node BP-TSC#stepC-differential-inequality, Step C.4
(BRANCH-POSITIVE L.434): the logarithmic lapse ratio controls η; the strict
mass difference also forces K>0, as asserted in Step C.2. -/
theorem bpTsc_stepC_logBound {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {u v₁ v₂ : ℝ} (h12 : v₁ < v₂)
    (hseg : ∀ v ∈ Icc v₁ v₂, (u,v) ∈ D ∧ 0 < partialV D r (u,v))
    (hm₁ : 1 ≤ hawkingMass Λ D Ω2 r (u,v₁))
    (hgap : 0 < massDifference Λ D Ω2 r v₁ v₂ u) :
    eta Λ D Ω2 r v₁ v₂ u ≤
      Real.log (renormLapse D Ω2 r (u,v₂) / renormLapse D Ω2 r (u,v₁)) ∧
    0 < lapseExcess D Ω2 r u v₁ v₂ := by
  have hs := solution_two hdev
  have hmem : ∀ v ∈ Icc v₁ v₂, (u,v) ∈ D := fun v hv => (hseg v hv).1
  have hupper := hseg v₂ ⟨h12.le,le_rfl⟩
  have hmass := mass_regular hdev
  have hmc := (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hmass) hs.2.1).continuousOn
  have hc : ContinuousOn (fun v : ℝ => (u,v)) (uIcc v₁ v₂) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hmem' : ∀ v ∈ uIcc v₁ v₂, (u,v) ∈ D := by simpa [uIcc_of_le h12.le] using hmem
  have hfluxc := hmc.comp hc hmem'
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hr₂ : 0 < r (u,v₂) := by
    have hm₂ := BpMon4.bpMon_massMonotoneOnSegment hdev hΛ h12.le hmem'
    have hz := hdev.2.2.2.2.2.2.1 _ hupper.1
    apply lt_of_le_of_ne hz.1
    intro heq
    have hm0 := hdev.2.2.2.2.2.2.2.1 _ hupper.1 (hz.2.mp heq.symm)
    linarith
  have hη : 0 < eta Λ D Ω2 r v₁ v₂ u := div_pos hgap (mul_pos hL (sq_pos_of_pos hr₂))
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hpoint : ∀ v ∈ Icc v₁ v₂,
      partialV D (hawkingMass Λ D Ω2 r) (u,v) / (|Λ| *r (u,v₂)^2) ≤
      partialV D (fun q => Real.log (renormLapse D Ω2 r q)) (u,v) := by
    intro v hv
    have hmv : 1 ≤ hawkingMass Λ D Ω2 r (u,v) := by
      have hmono := BpMon4.bpMon_massMonotoneOnSegment hdev hΛ hv.1 (by
        intro t ht
        rw [uIcc_of_le hv.1] at ht
        exact hmem t ⟨ht.1,ht.2.trans hv.2⟩)
      exact hm₁.trans hmono
    have hrad : r (u,v) ≤ r (u,v₂) := by
      have hsg : ∀ t ∈ uIcc v v₂, (u,t) ∈ D := by
        rw [uIcc_of_le hv.2]
        intro t ht
        exact hmem t ⟨hv.1.trans ht.1,ht.2⟩
      have hi := Energy2.integral_partialV_segment hs.2.1 hr1 hsg
      have hn := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hv.2
        (f := fun t => partialV D r (u,t)) (fun t ht => (hseg t ⟨hv.1.trans ht.1,ht.2⟩).2.le)
      linarith
    exact bpTsc_stepC_logDerivative hdev hΛ (hmem v hv) (hseg v hv).2 hmv hrad
  have hφ1 : ContDiffOn ℝ 1 φ D := hs.2.2.2.2.1.of_le (by norm_num)
  have hφvc := (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hφ1) hs.2.1).continuousOn
  have hlogc : ContinuousOn
      (fun v => partialV D (fun q => Real.log (renormLapse D Ω2 r q)) (u,v)) (uIcc v₁ v₂) := by
    have hq := ((hs.2.2.2.1.continuousOn.comp hc hmem').mul ((hφvc.comp hc hmem').pow 2)).div
      ((dvRadius_regular hdev).continuousOn.comp hc hmem')
      (fun v hv => (hseg v (by simpa [uIcc_of_le h12.le] using hv)).2.ne')
    apply hq.congr
    intro v hv
    exact (Ident.pDvLogGamma_fst hs (hmem' v hv)
      (hseg v (by simpa [uIcc_of_le h12.le] using hv)).2.ne')
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h12.le
    (hfluxc.div_const (|Λ| *r (u,v₂)^2)).intervalIntegrable hlogc.intervalIntegrable hpoint
  rw [intervalIntegral.integral_div] at hi
  simp only [Function.comp_apply] at hi
  rw [Energy2.integral_partialV_segment hs.2.1 hmass hmem', bpTsc_logGamma_integral hdev h12 hseg] at hi
  have hηlog : eta Λ D Ω2 r v₁ v₂ u ≤
      Real.log (renormLapse D Ω2 r (u,v₂)/renormLapse D Ω2 r (u,v₁)) := by
    simpa [eta,massDifference,Function.comp_def] using hi
  refine ⟨hηlog,?_⟩
  have hg₁ := gamma_pos hdev (hmem v₁ ⟨le_rfl,h12.le⟩) (hseg v₁ ⟨le_rfl,h12.le⟩).2
  have hg₂ := gamma_pos hdev hupper.1 hupper.2
  exact sub_pos.mpr ((Real.log_pos_iff (div_pos hg₂ hg₁).le).mp (hη.trans_le hηlog))

end CriticalCollapse.BpTsc
