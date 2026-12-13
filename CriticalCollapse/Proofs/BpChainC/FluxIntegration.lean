module

public import CriticalCollapse.Proofs.BpChainC.EnergyAlgebra
public import CriticalCollapse.Proofs.BpChainB.FieldCalculus
public import CriticalCollapse.Proofs.BpChainA.Transport

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Model2

/-- BP-INST#eta-delta-estimates,: the actual
mass propagation equation rewritten with theta and the positive renormalized
lapse, in the frozen within-domain derivative convention. -/
theorem bpInst_mass_flux_identity {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {O r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D O r φ)
    {q : ℝ × ℝ} (hq : q ∈ D) (hpi : q ∈ closure (interior D))
    (hr : 0 ≤ r q) (hv : partialV D r q ≠ 0) (hu : partialU D r q ≤ 0) :
    partialV D (hawkingMass Λ D O r) q =
      4 * |partialU D r q| * (renormLapse D O r q)⁻¹ *
        (renormDvPhi D r φ q)^2 * partialV D r q := by
  rw [(Ident.w2_massPropagation hs hq hpi).1, abs_of_nonpos hu]
  dsimp only [renormLapse,renormDvPhi]
  rw [div_pow,mul_pow,Real.sq_sqrt hr]
  have hO := (hs.2.2.2.2.2.1 q hq).ne'
  field_simp
  <;> ring

/-- BP-INST#eta-delta-estimates, L.758-760, analytic flux integration
on the actual solution segment. The source pointwise geometry is supplied
as ordinary helper data; the flux identity and its FTC are proved internally. -/
theorem bpInst_mass_flux_integrated {L u v b gamma0 : ℝ}
    {D : Set (ℝ × ℝ)} {O r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 (-L) D O r φ) (hv : 0 ≤ v) (hg0 : 0 < gamma0)
    (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hpi : ∀ t ∈ Icc 0 v, (u,t) ∈ closure (interior D))
    (hr : ∀ t ∈ Icc 0 v, 0 ≤ r (u,t))
    (hdu : ∀ t ∈ Icc 0 v, partialU D r (u,t) ≤ 0 ∧ (1/2 : ℝ) ≤ |partialU D r (u,t)|)
    (hdv : ∀ t ∈ Icc 0 v, 0 < partialV D r (u,t) ∧ Real.exp (-b)/6 ≤ partialV D r (u,t))
    (hgamma : ∀ t ∈ Icc 0 v, renormLapse D O r (u,t) ≤ 2*gamma0) :
    (Real.exp (-b)/(6*gamma0)) *
        (∫ t in (0 : ℝ)..v, (renormDvPhi D r φ (u,t))^2) ≤
      hawkingMass (-L) D O r (u,v) - hawkingMass (-L) D O r (u,0) := by
  have hm1 := BpChainA.mass_regular_solution hs
  have hmFTC := Energy2.integral_partialV_segment hs.2.1 hm1 (a := 0) (b := v) (u := u)
    (by simpa only [uIcc_of_le hv] using hseg)
  have hmc := (DoubleNull.contDiffOn_partialV (n := 0) hm1 hs.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  let S := (fun t : ℝ => (u,t)) '' Icc 0 v
  have hSD : S ⊆ D := by rintro _ ⟨t,ht,rfl⟩; exact hseg t ht
  have htc : ContinuousOn (fun t => renormDvPhi D r φ (u,t)) (Icc 0 v) :=
    (BpChainB.theta_continuousOn (BpChainA.solution_two_of_three hs) hSD
      (by rintro _ ⟨t,ht,rfl⟩; exact (hdv t ht).1.ne')).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => mem_image_of_mem _ ht)
  have hpoint : ∀ t ∈ Icc 0 v,
      (Real.exp (-b)/(6*gamma0)) * (renormDvPhi D r φ (u,t))^2 ≤
        partialV D (hawkingMass (-L) D O r) (u,t) := by
    intro t ht
    have hgp : 0 < renormLapse D O r (u,t) :=
      div_pos (hs.2.2.2.2.2.1 _ (hseg t ht)) (hdv t ht).1
    have hflux := bpInst_mass_flux_identity (BpChainA.solution_two_of_three hs)
      (hseg t ht) (hpi t ht) (hr t ht) (hdv t ht).1.ne' (hdu t ht).1
    have hh := bpInst_mass_flux_bound hg0 hgp (Real.exp_pos (-b)).le
      (hdu t ht).2 (hgamma t ht) (hdv t ht).2 hflux
    convert hh using 1 <;> ring
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hv
    (((htc.pow 2).const_mul (Real.exp (-b)/(6*gamma0))).intervalIntegrable_of_Icc hv)
    (hmc.intervalIntegrable_of_Icc hv) hpoint
  simp only [Function.comp_apply,id_eq,Pi.pow_apply] at hi
  rw [intervalIntegral.integral_const_mul,hmFTC] at hi
  exact hi

/-- BP-INST#eta-delta-estimates, L.761: actual radius increment is strictly
positive, and its upper bound follows by integrating B1 on the closed segment. -/
theorem bpInst_radius_increment {Λ u v b : ℝ} {D : Set (ℝ × ℝ)}
    {O r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D O r φ)
    (hv : 0 < v) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hdv : ∀ t ∈ Icc 0 v, 0 < partialV D r (u,t) ∧ partialV D r (u,t) ≤ 10*Real.exp (-b)) :
    0 < r (u,v)-r (u,0) ∧ r (u,v)-r (u,0) ≤ 10*v*Real.exp (-b) := by
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hc := (DoubleNull.contDiffOn_partialV (n := 0) hr1 hs.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have hFTC := Energy2.integral_partialV_segment hs.2.1 hr1 (a := 0) (b := v) (u := u)
    (by simpa only [uIcc_of_le hv.le] using hseg)
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hv.le)
    (fun t ht => (hdv t ⟨ht.1.le,ht.2.le⟩).1) hv
  have hupp := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hv.le
    (hc.intervalIntegrable_of_Icc hv.le) (intervalIntegrable_const)
    (fun t ht => (hdv t ht).2)
  simp only [Function.comp_apply,id_eq] at hp hupp
  rw [hFTC] at hp hupp
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hupp
  exact ⟨hp,by nlinarith [hupp]⟩

end CriticalCollapse.BpChainC
