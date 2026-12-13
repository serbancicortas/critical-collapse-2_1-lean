module

public import CriticalCollapse.Proofs.BpMon4.GT08
public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.Ident.DvLogGamma

@[expose] public section

namespace CriticalCollapse.BpMon4

open Model2
open Set

/-- The Hawking mass is nondecreasing on an outgoing interval in a development. -/
theorem bpMon_massMonotoneOnSegment
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (hΛ : Λ < 0) {u v₁ v₂ : ℝ} (h12 : v₁ ≤ v₂)
    (hseg : ∀ s ∈ Set.uIcc v₁ v₂, (u, s) ∈ D) :
    hawkingMass Λ D Ω2 r (u, v₁) ≤ hawkingMass Λ D Ω2 r (u, v₂) := by
  have hsol := hdev.2.2.2.2.2.1
  have huni := hsol.2.1
  have hrad3 : ContDiffOn ℝ 3 r D := by
    have hr := hsol.2.2.2.1
    exact hr.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hrad2 : ContDiffOn ℝ 2 r D := hrad3.of_le (by norm_num)
  have hmass1 : ContDiffOn ℝ 1 (fun q => hawkingMass Λ D Ω2 r q) D := by
    have hΩ1 : ContDiffOn ℝ 1 Ω2 D := by
      have hΩ := hsol.2.2.1
      exact hΩ.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
    have hΩinv : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹) D := by
      apply ContDiffOn.inv hΩ1
      intro q hq
      exact ne_of_gt (hsol.2.2.2.2.2.1 q hq)
    have hdu : ContDiffOn ℝ 1 (partialU D r) D :=
      DoubleNull.contDiffOn_partialU (n := 1) hrad2 huni
    have hdv : ContDiffOn ℝ 1 (partialV D r) D :=
      DoubleNull.contDiffOn_partialV (n := 1) hrad2 huni
    have hr1 : ContDiffOn ℝ 1 r D := hrad2.of_le (by norm_num)
    unfold hawkingMass
    fun_prop
  have hftc := Energy2.integral_partialV_segment huni hmass1 hseg
  have hnonneg : 0 ≤ ∫ s in v₁..v₂,
      partialV D (fun q => hawkingMass Λ D Ω2 r q) (u, s) := by
    apply intervalIntegral.integral_nonneg h12
    intro s hs
    have hp : (u, s) ∈ D := hseg s (by
      rw [Set.uIcc_of_le h12]
      exact hs)
    exact (gt08_massDerivativeSigns hdev hΛ hp).1
  rw [hftc] at hnonneg
  linarith

/-- The renormalized lapse is nondecreasing on every outgoing interval where
the outgoing radius derivative stays strictly positive. -/
theorem bpMon_gammaMonotoneOnSegment
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {u v₁ v₂ : ℝ} (h12 : v₁ < v₂)
    (hseg : ∀ s ∈ Set.Icc v₁ v₂,
      (u, s) ∈ D ∧ 0 < partialV D r (u, s)) :
    renormLapse D Ω2 r (u, v₁) ≤ renormLapse D Ω2 r (u, v₂) := by
  have hsol := hdev.2.2.2.2.2.1
  have huni := hsol.2.1
  have hrad3 : ContDiffOn ℝ 3 r D := by
    have hr := hsol.2.2.2.1
    exact hr.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hrad2 : ContDiffOn ℝ 2 r D := hrad3.of_le (by norm_num)
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := by
    have hΩ := hsol.2.2.1
    exact hΩ.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hdv1 : ContDiffOn ℝ 1 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hrad2 huni
  let g : ℝ → ℝ := fun s => Real.log (renormLapse D Ω2 r (u, s))
  let f : ℝ → ℝ := fun s =>
    r (u, s) * (partialV D φ (u, s)) ^ 2 / partialV D r (u, s)
  have hmaps : ∀ s ∈ Set.Icc v₁ v₂, (u, s) ∈ D := fun s hs => (hseg s hs).1
  have hΩcont : ContinuousOn (fun s => Ω2 (u, s)) (Set.Icc v₁ v₂) :=
    hΩ1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
  have hdvcont : ContinuousOn (fun s => partialV D r (u, s)) (Set.Icc v₁ v₂) :=
    hdv1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
  have hden : ∀ s ∈ Set.Icc v₁ v₂, partialV D r (u, s) ≠ 0 := by
    intro s hs
    exact ne_of_gt (hseg s hs).2
  have hgammaCont : ContinuousOn (fun s => renormLapse D Ω2 r (u, s))
      (Set.Icc v₁ v₂) := by
    have hdiv := hΩcont.div hdvcont hden
    have heq : (fun s => renormLapse D Ω2 r (u, s)) =
        (fun s => Ω2 (u, s) / partialV D r (u, s)) := by
      funext s
      rfl
    rw [heq]
    exact hdiv
  have hgammaPos : ∀ s ∈ Set.Icc v₁ v₂,
      0 < renormLapse D Ω2 r (u, s) := by
    intro s hs
    rw [renormLapse]
    exact div_pos (hsol.2.2.2.2.2.1 (u, s) (hmaps s hs)) (hseg s hs).2
  have hcont : ContinuousOn g (Set.Icc v₁ v₂) := by
    have hlogmaps : Set.MapsTo (fun s => renormLapse D Ω2 r (u, s))
        (Set.Icc v₁ v₂) ({x : ℝ | x ≠ 0}) := by
      intro s hs
      exact ne_of_gt (hgammaPos s hs)
    have hc := Real.continuousOn_log.comp hgammaCont hlogmaps
    simpa [g, Function.comp_def] using hc
  have hfcont : ContinuousOn f (Set.Icc v₁ v₂) := by
    have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by
      exact_mod_cast hsol.1
    have hφk : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le hk2
    have hφ1 : ContDiffOn ℝ 1 φ D := hφk.of_le (by norm_num)
    have hφv : ContDiffOn ℝ 0 (partialV D φ) D :=
      DoubleNull.contDiffOn_partialV (n := 0)
        (hsol.2.2.2.2.1.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)) huni
    have hrad1 : ContDiffOn ℝ 0 r D := hrad2.of_le (by norm_num)
    have hφvc := hφv.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
    have hrc := hrad1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
    have hdvc := hdvcont
    have hsq := hφvc.pow 2
    have hnum := hrc.mul hsq
    exact hnum.div hdvc hden
  have hderiv : ∀ s ∈ Set.Ioo v₁ v₂, HasDerivWithinAt g (f s) (Set.Ioi s) s := by
    intro s hs
    have hp : (u, s) ∈ D := hmaps s (⟨le_of_lt hs.1, le_of_lt hs.2⟩)
    have hpi := DoubleNull.mem_closure_interior_of_isDevelopment hdev hp
    have hrv := (hseg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).2
    have hΩpos := hsol.2.2.2.2.2.1 (u, s) hp
    have hΩdiff : DifferentiableWithinAt ℝ Ω2 D (u, s) :=
      hΩ1.differentiableOn (by norm_num) (u, s) hp
    have hdvDiff : DifferentiableWithinAt ℝ (partialV D r) D (u, s) :=
      hdv1.differentiableOn (by norm_num) (u, s) hp
    have hgamDiff : DifferentiableWithinAt ℝ (renormLapse D Ω2 r) D (u, s) := by
      have hinv := hdvDiff.inv (ne_of_gt hrv)
      have hmul := hΩdiff.mul hinv
      change DifferentiableWithinAt ℝ
        (fun q => Ω2 q * (partialV D r q)⁻¹) D (u, s) at hmul
      change DifferentiableWithinAt ℝ
        (fun q => Ω2 q / partialV D r q) D (u, s)
      simpa [div_eq_mul_inv] using hmul
    have hgamNonzero : renormLapse D Ω2 r (u, s) ≠ 0 :=
      ne_of_gt (hgammaPos s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
    have hlog := (Real.hasDerivAt_log hgamNonzero).comp_hasFDerivWithinAt
      (u, s) hgamDiff.hasFDerivWithinAt
    have hlogId := Ident.pDvLogGamma_fst hsol hp (ne_of_gt hrv)
    have hformula : partialV D (fun q => Real.log (renormLapse D Ω2 r q)) (u, s) = f s := by
      rw [hlogId]
    have hpath : HasDerivWithinAt (fun x : ℝ => ((u, x) : ℝ × ℝ))
        (0, 1) (Set.Icc v₁ v₂) s := by
      simpa using ((hasDerivAt_const s u).prodMk (hasDerivAt_id s)).hasDerivWithinAt
    have hmaps' : MapsTo (fun x : ℝ => ((u, x) : ℝ × ℝ))
        (Set.Icc v₁ v₂) D := by
      intro x hx
      exact (hseg x hx).1
    have hcomp := hlog.comp_hasDerivWithinAt s hpath hmaps'
    have hI : UniqueDiffWithinAt ℝ (Set.Icc v₁ v₂) s :=
      uniqueDiffOn_Icc h12 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hlogD := hlog.fderivWithin (huni (u, s) hp)
    have hcomp' : HasDerivWithinAt g (f s) (Set.Icc v₁ v₂) s := by
      have hcoef :
          ((renormLapse D Ω2 r (u, s))⁻¹ •
            fderivWithin ℝ (renormLapse D Ω2 r) D (u, s)) (0, 1) =
          partialV D (fun q => Real.log (renormLapse D Ω2 r q)) (u, s) := by
        have hpoint := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hlogD
        simpa [partialV, Function.comp_def] using hpoint.symm
      have hcomp'' := hcomp
      change HasDerivWithinAt g
        (((renormLapse D Ω2 r (u, s))⁻¹ •
          fderivWithin ℝ (renormLapse D Ω2 r) D (u, s)) (0, 1))
        (Set.Icc v₁ v₂) s at hcomp''
      rw [hcoef, hformula] at hcomp''
      exact hcomp''
    have hderAt : HasDerivAt g (f s) s := by
      have hnhds : Set.Icc v₁ v₂ ∈ nhds s :=
        Icc_mem_nhds hs.1 hs.2
      exact hcomp'.hasDerivAt hnhds
    exact hderAt.hasDerivWithinAt
  have hint : IntervalIntegrable f MeasureTheory.volume v₁ v₂ := by
    have hfu : ContinuousOn f (Set.uIcc v₁ v₂) := by
      rw [Set.uIcc_of_le (le_of_lt h12)]
      exact hfcont
    exact hfu.intervalIntegrable
  have hcont' : ContinuousOn g (Set.uIcc v₁ v₂) := by
    rw [Set.uIcc_of_le (le_of_lt h12)]
    exact hcont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    hcont'
    (by simpa [min_eq_left (le_of_lt h12), max_eq_right (le_of_lt h12)] using hderiv)
    hint
  have hnonneg : 0 ≤ ∫ s in v₁..v₂, f s := by
    apply intervalIntegral.integral_nonneg (le_of_lt h12)
    intro s hs
    have hp := hseg s hs
    have hrad := (hdev.2.2.2.2.2.2.1 (u, s) hp.1).1
    exact div_nonneg (mul_nonneg hrad (sq_nonneg _)) (le_of_lt hp.2)
  rw [hftc] at hnonneg
  have hlogOrder : g v₁ ≤ g v₂ := by
    dsimp [g]
    linarith
  exact (Real.log_le_log_iff (hgammaPos v₁ ⟨le_rfl, le_of_lt h12⟩)
    (hgammaPos v₂ ⟨le_of_lt h12, le_rfl⟩)).mp hlogOrder

/-- Graph node BP-MON as amended by :
all four monotonicity clauses hold on every development under the section
hypothesis Λ < 0. -/
theorem bpMon_amended
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (hΛ : Λ < 0) :
    (∀ p ∈ D, partialU D r p < 0) ∧
    (∀ t : ℝ, (t, t) ∈ D →
      partialV D r (t, t) = -partialU D r (t, t) ∧
      0 < partialV D r (t, t)) ∧
    (∀ p ∈ D, partialU D (partialV D r) p = Λ * Ω2 p * r p / 2 ∧
      partialU D (partialV D r) p ≤ 0 ∧
      (p ∉ centerLine → partialU D (partialV D r) p < 0)) ∧
    (∀ p ∈ D, partialV D r p ≤ partialV D r (0, p.2) ∧
      partialV D r (0, p.2) = 1 / 2) ∧
    (∀ u v₁ v₂ : ℝ, v₁ ≤ v₂ →
      (∀ s ∈ Set.Icc v₁ v₂, (u, s) ∈ D ∧ 0 < partialV D r (u, s)) →
      hawkingMass Λ D Ω2 r (u, v₁) ≤ hawkingMass Λ D Ω2 r (u, v₂) ∧
      renormLapse D Ω2 r (u, v₁) ≤ renormLapse D Ω2 r (u, v₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact gt08_duRadiusNegative hdev hΛ hp
  · intro t hp
    have hreg := BPIds2.gt04_regularCentre_of_isDevelopment hdev
    obtain ⟨a, ha, hdu, hdv, -, -, -⟩ :=
      (BPIds2.gt04_regularCentre_first hreg hp).1
    exact ⟨by linarith, by rw [hdv]; exact ha⟩
  · intro p hp
    exact gt08_radiusMixedEquation hdev hΛ hp
  · intro p hp
    have hdom := hdev.2.1 hp
    have hcone : (0, p.2) ∈ initialCone rIn := by
      exact ⟨rfl, le_trans hdom.1 hdom.2.1, hdom.2.2⟩
    have hconeD := hdev.2.2.2.2.1 hcone
    exact ⟨by
      have hhalf := gt08_dvRadiusHalf hdev hΛ hp
      have hstart := Gt06b.gt06_coneRadiusDerivative hdev ⟨hcone.2.1, hcone.2.2⟩
      linarith, Gt06b.gt06_coneRadiusDerivative hdev ⟨hcone.2.1, hcone.2.2⟩⟩
  · intro u v₁ v₂ h12 hseg
    have hmass := bpMon_massMonotoneOnSegment hdev hΛ h12 (by
      intro s hs
      rw [Set.uIcc_of_le h12] at hs
      exact (hseg s hs).1)
    by_cases hlt : v₁ < v₂
    · exact ⟨hmass, bpMon_gammaMonotoneOnSegment hdev hlt hseg⟩
    · have heq : v₁ = v₂ := le_antisymm h12 (le_of_not_gt hlt)
      subst v₂
      exact ⟨le_rfl, le_rfl⟩

end CriticalCollapse.BpMon4
