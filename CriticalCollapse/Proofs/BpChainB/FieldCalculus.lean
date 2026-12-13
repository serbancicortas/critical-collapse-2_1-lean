module

public import CriticalCollapse.Proofs.BpChainB.Representations
public import CriticalCollapse.Proofs.BpChainB.ErrorBound
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-LOC#exact-representations,:
regularity of the actual lapse quotient at a regular point of a solution. -/
theorem gamma_differentiable {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    {q : ℝ × ℝ} (hq : q ∈ D) (hv : partialV D r q ≠ 0) :
    DifferentiableWithinAt ℝ (renormLapse D O r) D q := by
  have hO : DifferentiableWithinAt ℝ O D q := hs.2.2.1.differentiableOn (by norm_num) q hq
  have hdv := DoubleNull.differentiableWithinAt_partialV
    (hs.2.2.2.1.of_le (by norm_num)) hs.2.1 hq
  change DifferentiableWithinAt ℝ (fun p => O p / partialV D r p) D q
  simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def] using hO.mul (hdv.inv hv)

/-- BP-PERT-LOC#exact-representations, L.590-598: regularity of theta,
with all partials taken on the original solution domain. -/
theorem theta_differentiable {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    {q : ℝ × ℝ} (hq : q ∈ D) (hr : 0 < r q) (hv : partialV D r q ≠ 0) :
    DifferentiableWithinAt ℝ (renormDvPhi D r phi) D q := by
  have hd : DifferentiableWithinAt ℝ r D q := hs.2.2.2.1.differentiableOn (by norm_num) q hq
  have hphi := DoubleNull.differentiableWithinAt_partialV hs.2.2.2.2.1 hs.2.1 hq
  have hdv := DoubleNull.differentiableWithinAt_partialV
    (hs.2.2.2.1.of_le (by norm_num)) hs.2.1 hq
  change DifferentiableWithinAt ℝ (fun p => Real.sqrt (r p) * partialV D phi p / partialV D r p) D q
  simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def] using ((hd.sqrt hr.ne').mul hphi).mul (hdv.inv hv)

/-- BP-PERT-LOC#exact-representations, L.590-598: regularity of sqrt(r) phi_u. -/
theorem sqrtDuPhi_differentiable {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    {q : ℝ × ℝ} (hq : q ∈ D) (hr : 0 < r q) :
    DifferentiableWithinAt ℝ (fun p => Real.sqrt (r p) * partialU D phi p) D q := by
  exact ((hs.2.2.2.1.differentiableOn (by norm_num) q hq).sqrt hr.ne').mul
    (DoubleNull.differentiableWithinAt_partialU hs.2.2.2.2.1 hs.2.1 hq)

/-- BP-PERT-LOC#exact-representations, L.590-598: lapse regularity on a
regular subset; the derivatives continue to use the full solution domain. -/
theorem gamma_continuousOn {D S : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hSD : S ⊆ D) (hv : ∀ q ∈ S, partialV D r q ≠ 0) :
    ContinuousOn (renormLapse D O r) S := by
  exact (hs.2.2.1.continuousOn.mono hSD).div
    ((DoubleNull.contDiffOn_partialV (n := 1)
      (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.mono hSD) hv

/-- BP-PERT-LOC#exact-representations, L.590-598: theta regularity on a
regular subset, including the closed rectangle edges. -/
theorem theta_continuousOn {D S : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hSD : S ⊆ D) (hv : ∀ q ∈ S, partialV D r q ≠ 0) :
    ContinuousOn (renormDvPhi D r phi) S := by
  exact ((hs.2.2.2.1.continuousOn.mono hSD).sqrt.mul
    ((DoubleNull.contDiffOn_partialV (n := 1) hs.2.2.2.2.1 hs.2.1).continuousOn.mono hSD)).div
      ((DoubleNull.contDiffOn_partialV (n := 1)
        (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.mono hSD) hv

/-- BP-PERT-LOC#exact-representations, L.598: outgoing FTC for functions
whose derivatives exist on the segment, including at its endpoints. -/
theorem outgoing_primitive_on {D : Set (ℝ × ℝ)} {f F : ℝ × ℝ → ℝ}
    {u v : ℝ} (hv : 0 ≤ v) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hf : ∀ t ∈ Icc 0 v, DifferentiableWithinAt ℝ f D (u,t))
    (hc : ContinuousOn (fun t => f (u,t)) (Icc 0 v))
    (hFc : ContinuousOn (fun t => F (u,t)) (Icc 0 v))
    (hd : ∀ t ∈ Icc 0 v, partialV D f (u,t) = F (u,t)) :
    f (u,v) - f (u,0) = ∫ t in (0 : ℝ)..v, F (u,t) := by
  by_cases hz : v = 0
  · subst v; simp
  have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hz)
  have hdc : ContinuousOn (fun t => partialV D f (u,t)) (Icc 0 v) :=
    hFc.congr (fun t ht => hd t ht)
  rw [← BpTsc.outgoing_ftc hvp hseg hf hc hdc]
  apply intervalIntegral.integral_congr
  intro t ht
  exact hd t (by simpa only [uIcc_of_le hv] using ht)

/-- BP-PERT-LOC#exact-representations (R4), L.598: exact Ray-v primitive
for the logarithmic lapse of one frozen solution. -/
theorem logGamma_primitive {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L u v : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hv : 0 ≤ v) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hr : ∀ t ∈ Icc 0 v, 0 < r (u,t))
    (hrv : ∀ t ∈ Icc 0 v, 0 < partialV D r (u,t)) :
    Real.log (renormLapse D O r (u,v)) - Real.log (renormLapse D O r (u,0)) =
      ∫ t in (0 : ℝ)..v, (renormDvPhi D r phi (u,t)) ^ 2 * partialV D r (u,t) := by
  let S := (fun t : ℝ => (u,t)) '' Icc 0 v
  have hSD : S ⊆ D := by rintro q ⟨t,ht,rfl⟩; exact hseg t ht
  have hSv : ∀ q ∈ S, partialV D r q ≠ 0 := by
    rintro q ⟨t,ht,rfl⟩; exact (hrv t ht).ne'
  have hg := (gamma_continuousOn hs hSD hSv).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => mem_image_of_mem _ ht)
  have ht := (theta_continuousOn hs hSD hSv).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => mem_image_of_mem _ ht)
  have hdv := (DoubleNull.contDiffOn_partialV (n := 1)
    (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hseg
  apply outgoing_primitive_on (f := fun q => Real.log (renormLapse D O r q))
    (F := fun q => renormDvPhi D r phi q ^ 2 * partialV D r q) hv hseg
  · intro t ht
    exact (gamma_differentiable hs (hseg t ht) (hrv t ht).ne').log
      (div_pos (hs.2.2.2.2.2.1 _ (hseg t ht)) (hrv t ht)).ne'
  · exact hg.log (fun t ht =>
      (div_pos (hs.2.2.2.2.2.1 _ (hseg t ht)) (hrv t ht)).ne')
  · exact (ht.pow 2).mul hdv
  · intro t ht
    exact (Ident.pDvLogGamma hs (hseg t ht) (hrv t ht).ne' (hr t ht).le).1.trans
      (Ident.pDvLogGamma hs (hseg t ht) (hrv t ht).ne' (hr t ht).le).2

/-- BP-PERT-LOC#exact-representations (R5), L.598: the wave-radius
primitive for the incoming radius derivative of one frozen solution. -/
theorem duRadius_primitive {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L u v : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hv : 0 ≤ v) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hpi : ∀ t ∈ Icc 0 v, (u,t) ∈ closure (interior D))
    (hrv : ∀ t ∈ Icc 0 v, partialV D r (u,t) ≠ 0) :
    partialU D r (u,v) - partialU D r (u,0) =
      ∫ t in (0 : ℝ)..v, -(L / 2) * r (u,t) * renormLapse D O r (u,t) * partialV D r (u,t) := by
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrc := hs.2.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have hOc := hs.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have hdu := (DoubleNull.contDiffOn_partialU (n := 1) hr2 hs.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have hdv := (DoubleNull.contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have hgc : ContinuousOn (fun t => renormLapse D O r (u,t)) (Icc 0 v) := hOc.div hdv hrv
  apply outgoing_primitive_on (f := partialU D r)
    (F := fun q => -(L / 2) * r q * renormLapse D O r q * partialV D r q) hv hseg
  · intro t ht
    exact DoubleNull.differentiableWithinAt_partialU hr2 hs.2.1 (hseg t ht)
  · exact hdu
  · exact ((continuousOn_const.mul hrc).mul hgc).mul hdv
  · intro t ht
    rw [← DoubleNull.partialU_partialV_comm hr2 hs.2.1 (hseg t ht) (hpi t ht),
      BPIds2.bpIds_waveRadius hs (hseg t ht) (hrv t ht)]
    ring

/-- BP-PERT-LOC#exact-representations (R6), L.598: the exact outgoing
primitive of sqrt(r) phi_u in the frozen within-domain convention. -/
theorem sqrtDuPhi_primitive {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L u v : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hv : 0 ≤ v) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hpi : ∀ t ∈ Icc 0 v, (u,t) ∈ closure (interior D))
    (hr : ∀ t ∈ Icc 0 v, 0 < r (u,t))
    (hrv : ∀ t ∈ Icc 0 v, partialV D r (u,t) ≠ 0) :
    Real.sqrt (r (u,v)) * partialU D phi (u,v) -
        Real.sqrt (r (u,0)) * partialU D phi (u,0) =
      ∫ t in (0 : ℝ)..v,
        -(partialU D r (u,t) * partialV D r (u,t) * renormDvPhi D r phi (u,t) / (2 * r (u,t))) := by
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrc := hs.2.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have hpc := (DoubleNull.contDiffOn_partialU (n := 1) hs.2.2.2.2.1 hs.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have hdu := (DoubleNull.contDiffOn_partialU (n := 1) hr2 hs.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have hdv := (DoubleNull.contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have htheta : ContinuousOn (fun t => renormDvPhi D r phi (u,t)) (Icc 0 v) := by
    exact (hrc.sqrt.mul ((DoubleNull.contDiffOn_partialV (n := 1)
      hs.2.2.2.2.1 hs.2.1).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hseg)).div hdv hrv
  apply outgoing_primitive_on (f := fun q => Real.sqrt (r q) * partialU D phi q)
    (F := fun q => -(partialU D r q * partialV D r q * renormDvPhi D r phi q / (2 * r q))) hv hseg
  · intro t ht
    exact sqrtDuPhi_differentiable hs (hseg t ht) (hr t ht)
  · exact hrc.sqrt.mul hpc
  · exact (((hdu.mul hdv).mul htheta).div (continuousOn_const.mul hrc)
      (fun t ht => mul_ne_zero (by norm_num) (hr t ht).ne')).neg
  · intro t ht
    obtain ⟨h1,h2⟩ := BPIds2.bpIds_dvSqrtDuPhi_offCentre hs (hseg t ht)
      (hpi t ht) (hr t ht) (hrv t ht)
    rw [h1, h2]
    ring

end CriticalCollapse.BpChainB
