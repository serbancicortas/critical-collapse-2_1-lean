module

public import CriticalCollapse.Proofs.BpChainB.FieldCalculus
public import CriticalCollapse.Proofs.BpChainB.InitialData

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT#initial-data,: integrating the
actual Ray-v equation gives the exponential lapse ratio on the outgoing cone. -/
theorem lapse_ratio_identity {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L u v : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hv : 0 ≤ v) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hr : ∀ t ∈ Icc 0 v, 0 < r (u,t))
    (hrv : ∀ t ∈ Icc 0 v, 0 < partialV D r (u,t)) :
    renormLapse D O r (u,v) / renormLapse D O r (u,0) =
      Real.exp (∫ t in (0 : ℝ)..v, renormDvPhi D r phi (u,t) ^ 2 * partialV D r (u,t)) := by
  have hg : ∀ t ∈ Icc 0 v, 0 < renormLapse D O r (u,t) :=
    fun t ht => div_pos (hs.2.2.2.2.2.1 _ (hseg t ht)) (hrv t ht)
  have hi := logGamma_primitive hs hv hseg hr hrv
  rw [← hi, Real.exp_sub, Real.exp_log (hg v ⟨hv,le_rfl⟩),
    Real.exp_log (hg 0 ⟨le_rfl,hv⟩)]

/-- BP-PERT#initial-data, L.660-663: the source nonnegative lapse-ratio
chain follows from Ray-v and the small cone energy. Its energy threshold is
an explicit analytic premise here; the whole-node S1/S3 instantiation is separate. -/
theorem bpPert_initialData_lapse_ratio {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L u v : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hv : 0 ≤ v) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hr : ∀ t ∈ Icc 0 v, 0 < r (u,t))
    (hrv : ∀ t ∈ Icc 0 v, 0 < partialV D r (u,t))
    (henergy : (∫ t in (0 : ℝ)..v, renormDvPhi D r phi (u,t) ^ 2 * partialV D r (u,t)) ≤ 1) :
    0 ≤ renormLapse D O r (u,v) / renormLapse D O r (u,0) - 1 ∧
    renormLapse D O r (u,v) / renormLapse D O r (u,0) - 1 ≤
      2 * ∫ t in (0 : ℝ)..v, renormDvPhi D r phi (u,t) ^ 2 * partialV D r (u,t) := by
  rw [lapse_ratio_identity hs hv hseg hr hrv]
  have hnonneg := intervalIntegral.integral_nonneg (μ := volume) hv
    (fun t ht => mul_nonneg (sq_nonneg (renormDvPhi D r phi (u,t))) (hrv t ht).le)
  constructor
  · exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr hnonneg)
  · have hh := Real.abs_exp_sub_one_le (x := ∫ t in (0 : ℝ)..v, renormDvPhi D r phi (u,t) ^ 2 * partialV D r (u,t)) (by simpa only [abs_of_nonneg hnonneg] using henergy)
    exact (le_abs_self _).trans (by simpa only [abs_of_nonneg hnonneg] using hh)

/-- BP-PERT#initial-data, L.659-663: the full outgoing shifted-energy
comparison, with the exact source polynomial integral. -/
theorem bpPert_initialData_shift_energy (p : ℕ) {lam v : ℝ} (hv : 0 ≤ v)
    {theta0 thetal : ℝ → ℝ} (hc0 : ContinuousOn theta0 (Icc 0 v))
    (hcl : ContinuousOn thetal (Icc 0 v))
    (hshift : ∀ t ∈ Icc 0 v, thetal t = theta0 t + lam * t ^ p) :
    (∫ t in (0 : ℝ)..v, thetal t ^ 2 * (1 / 2 : ℝ)) ≤
      (∫ t in (0 : ℝ)..v, theta0 t ^ 2) + lam ^ 2 * v ^ (2 * p + 1) / (2 * p + 1) := by
  have hcp : ContinuousOn (fun t => (lam * t ^ p) ^ 2) (Icc 0 v) := by fun_prop
  have hh := intervalIntegral.integral_mono_on (f := fun t => thetal t ^ 2 * (1 / 2 : ℝ))
    (g := fun t => theta0 t ^ 2 + (lam * t ^ p) ^ 2) hv
    (((hcl.pow 2).mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume) hv)
    (((hc0.pow 2).add hcp).intervalIntegrable_of_Icc (μ := volume) hv) (fun t ht => ?_)
  · rw [intervalIntegral.integral_add (f := fun t => theta0 t ^ 2) (g := fun t => (lam * t ^ p) ^ 2)
      ((hc0.pow 2).intervalIntegrable_of_Icc hv) (hcp.intervalIntegrable_of_Icc hv), bpPert_initialData_square] at hh
    exact hh
  · rw [hshift t ht]
    nlinarith only [sq_nonneg (theta0 t - lam * t ^ p)]

end CriticalCollapse.BpChainB
