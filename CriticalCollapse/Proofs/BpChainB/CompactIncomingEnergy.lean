module

public import CriticalCollapse.Proofs.BpChainB.IncomingRepresentations
public import CriticalCollapse.Proofs.Ident.DuMass

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-b#terms,: the frozen
Hawking mass is C1 already for the source C2 solution class. -/
theorem mass_contDiffOn_one {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi) :
    ContDiffOn ℝ 1 (hawkingMass (-L) D O r) D := by
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hO1 : ContDiffOn ℝ 1 O D := hs.2.2.1.of_le (by norm_num)
  have hOi : ContDiffOn ℝ 1 (fun q => (O q)⁻¹) D :=
    hO1.inv (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hru : ContDiffOn ℝ 1 (partialU D r) D := DoubleNull.contDiffOn_partialU hr2 hs.2.1
  have hrv : ContDiffOn ℝ 1 (partialV D r) D := DoubleNull.contDiffOn_partialV hr2 hs.2.1
  have hr1 : ContDiffOn ℝ 1 r D := hr2.of_le (by norm_num)
  unfold hawkingMass
  fun_prop

/-- BP-PERT-b#terms,: integrate the
actual incoming mass equation on the compact source segment. The endpoint
mass bounds and BG radius/lapse comparisons give the scalar energy directly,
including height zero; no improper-integrability premise is required. -/
theorem incoming_scalar_energy_compact {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {gamma : ℝ → ℝ} {L u0 u z : ℝ}
    (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hL : 0 ≤ L) (hu : u ∈ Ico u0 0)
    (hseg : ∀ t ∈ Icc u0 u, (t,z) ∈ D)
    (hgc : ContinuousOn gamma (Icc u0 u))
    (hgp : ∀ t ∈ Icc u0 u, 0 < gamma t)
    (hrv : ∀ t ∈ Icc u0 u, 0 < partialV D r (t,z))
    (hr : ∀ t ∈ Icc u0 u, |t|/2 ≤ r (t,z))
    (hcomp : ∀ t ∈ Icc u0 u, renormLapse D O r (t,z) ≤ 2*gamma t)
    (hmlo : 1 ≤ hawkingMass (-L) D O r (u,z))
    (hmhi : hawkingMass (-L) D O r (u0,z) ≤ 1+L*u0^2) :
    (∫ t in u0..u, |t| *(gamma t)⁻¹*(partialU D phi (t,z))^2) ≤ L*u0^2 := by
  let m := hawkingMass (-L) D O r
  have hm := mass_contDiffOn_one hs
  have hpc := (DoubleNull.contDiffOn_partialU (n := 1) hs.2.2.2.2.1 hs.2.1).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hseg
  have hec : ContinuousOn (fun t => |t| *(gamma t)⁻¹*(partialU D phi (t,z))^2) (Icc u0 u) :=
    (continuousOn_id.abs.mul (hgc.inv₀ (fun t ht => (hgp t ht).ne'))).mul (hpc.pow 2)
  have hdc := (DoubleNull.contDiffOn_partialU (n := 0) hm hs.2.1).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hseg
  have hpoint : ∀ t ∈ Icc u0 u,
      |t| *(gamma t)⁻¹*(partialU D phi (t,z))^2 ≤ -partialU D m (t,z) := by
    intro t ht
    have hg : 0 < renormLapse D O r (t,z) :=
      div_pos (hs.2.2.2.2.2.1 _ (hseg t ht)) (hrv t ht)
    have hmass : -partialU D m (t,z) =
        (4*r (t,z)/renormLapse D O r (t,z))*(partialU D phi (t,z))^2 := by
      rw [Ident.gt01_hawkingMass_du hs (hseg t ht)]
      unfold renormLapse
      field_simp
      <;> ring
    rw [hmass]
    apply mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (hgp t ht) hg).mpr
    have hh := mul_le_mul_of_nonneg_left (hcomp t ht) (abs_nonneg t)
    have hj := mul_le_mul_of_nonneg_right (hr t ht) (hgp t ht).le
    nlinarith only [hh,hj]
  have hi := intervalIntegral.integral_mono_on hu.1
    (hec.intervalIntegrable_of_Icc (μ := volume) hu.1)
    (hdc.neg.intervalIntegrable_of_Icc (μ := volume) hu.1) hpoint
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
    (hm.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hseg)
    (f' := fun t => partialU D m (t,z))
    (fun t ht => (BpTsc.traceU_derivative
      (hm.differentiableOn (by norm_num) _ (hseg t ⟨ht.1.le,ht.2.le⟩)) hseg).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))
    (hdc.intervalIntegrable_of_Icc (μ := volume) hu.1)
  change (∫ t in u0..u, |t| *(gamma t)⁻¹*(partialU D phi (t,z))^2) ≤
    ∫ t in u0..u, -partialU D m (t,z) at hi
  rw [intervalIntegral.integral_neg,hFTC] at hi
  dsimp only [Function.comp_apply,id_eq] at hi
  linarith only [hi,hmlo,hmhi]

end CriticalCollapse.BpChainB
