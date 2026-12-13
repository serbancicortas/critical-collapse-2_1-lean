module

public import CriticalCollapse.Proofs.BpChainB.IncomingRepresentations
public import CriticalCollapse.Proofs.BpChainB.EdgeEnergy

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-a#edge-identities (K2,K3,G0'),:
Ray-v and positive outgoing radius derivative make r, gamma and r gamma
nondecreasing along a regular outgoing segment. -/
theorem outgoing_regular_monotonicities {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {L u v : ℝ}
    (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hv : 0 ≤ v) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hr : ∀ t ∈ Icc 0 v, 0 < r (u,t))
    (hrv : ∀ t ∈ Icc 0 v, 0 < partialV D r (u,t)) :
    r (u,0) ≤ r (u,v) ∧ renormLapse D O r (u,0) ≤ renormLapse D O r (u,v) ∧
      r (u,0) * renormLapse D O r (u,0) ≤ r (u,v) * renormLapse D O r (u,v) := by
  have hrC := hs.2.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have hdvC := (DoubleNull.contDiffOn_partialV (n := 1)
    (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hseg
  have hi := outgoing_primitive_on (f := r) (F := partialV D r) hv hseg
    (fun t ht => hs.2.2.2.1.differentiableOn (by norm_num) _ (hseg t ht)) hrC hdvC (fun _ _ => rfl)
  have hrmono : r (u,0) ≤ r (u,v) := by
    have hn := intervalIntegral.integral_nonneg (μ := volume) hv (fun t ht => (hrv t ht).le)
    linarith
  have hgpos : ∀ t ∈ Icc 0 v, 0 < renormLapse D O r (u,t) :=
    fun t ht => div_pos (hs.2.2.2.2.2.1 _ (hseg t ht)) (hrv t ht)
  have hlog := logGamma_primitive hs hv hseg hr hrv
  have hn := intervalIntegral.integral_nonneg (μ := volume) hv
    (fun t ht => mul_nonneg (sq_nonneg (renormDvPhi D r phi (u,t))) (hrv t ht).le)
  have hgmono : renormLapse D O r (u,0) ≤ renormLapse D O r (u,v) :=
    (Real.log_le_log_iff (hgpos 0 ⟨le_rfl,hv⟩) (hgpos v ⟨hv,le_rfl⟩)).mp (by linarith)
  exact ⟨hrmono, hgmono, mul_le_mul hrmono hgmono
    (hgpos 0 ⟨le_rfl,hv⟩).le (hr v ⟨hv,le_rfl⟩).le⟩

/-- BP-PERT-a#edge-identities (K1),:
the blueshift primitive increases away from the incoming edge. This integrates
the proved r gamma monotonicity over the source rectangle. -/
theorem blueshift_outgoing_lower {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {L u0 u v : ℝ}
    (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hL : 0 ≤ L) (hu : u0 ≤ u) (hv : 0 ≤ v)
    (hrect : ∀ t ∈ Icc u0 u, ∀ z ∈ Icc 0 v, (t,z) ∈ D)
    (hr : ∀ t ∈ Icc u0 u, ∀ z ∈ Icc 0 v, 0 < r (t,z))
    (hrv : ∀ t ∈ Icc u0 u, ∀ z ∈ Icc 0 v, 0 < partialV D r (t,z)) :
    coneB L u0 D O r (u,0) ≤ coneB L u0 D O r (u,v) := by
  have hcontinuity : ∀ z ∈ Icc 0 v,
      ContinuousOn (fun t => (L / 2) * r (t,z) * renormLapse D O r (t,z)) (Icc u0 u) := by
    intro z hz
    have hseg := fun t ht => hrect t ht z hz
    have hrc := hs.2.2.2.1.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hseg
    have hOc := hs.2.2.1.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hseg
    have hdv := (DoubleNull.contDiffOn_partialV (n := 1)
      (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn hseg
    have hgc : ContinuousOn (fun t => renormLapse D O r (t,z)) (Icc u0 u) :=
      hOc.div hdv (fun t ht => (hrv t ht z hz).ne')
    exact (continuousOn_const.mul hrc).mul hgc
  apply intervalIntegral.integral_mono_on hu
    ((hcontinuity 0 ⟨le_rfl,hv⟩).intervalIntegrable_of_Icc (μ := volume) hu)
    ((hcontinuity v ⟨hv,le_rfl⟩).intervalIntegrable_of_Icc (μ := volume) hu)
  intro t ht
  have hh := (outgoing_regular_monotonicities hs hv (hrect t ht) (hr t ht) (hrv t ht)).2.2
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ L / 2 by positivity)
  simpa only [mul_assoc] using hh'

/-- BP-PERT-a#edge-identities (K1,G0'),:
source incoming matching converts the monotonicity of b_lambda into the
background lower bound and the exact outgoing derivative upper bound. -/
theorem bpPertA_edge_blueshift {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 : ℝ × ℝ → ℝ} {L u0 u v : ℝ}
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hL : 0 ≤ L) (hu : u0 ≤ u) (hv : 0 ≤ v)
    (hrect : ∀ t ∈ Icc u0 u, ∀ z ∈ Icc 0 v, (t,z) ∈ D)
    (hr : ∀ t ∈ Icc u0 u, ∀ z ∈ Icc 0 v, 0 < rl (t,z))
    (hrv : ∀ t ∈ Icc u0 u, ∀ z ∈ Icc 0 v, 0 < partialV D rl (t,z))
    (hmatch : ∀ t ∈ Icc u0 u, rl (t,0) = r0 (t,0) ∧
      renormLapse D Ol rl (t,0) = renormLapse E O0 r0 (t,0))
    (hedge : partialV D rl (u0,v) = 1 / 2) :
    coneB L u0 E O0 r0 (u,0) ≤ coneB L u0 D Ol rl (u,v) ∧
      partialV D rl (u,v) = (1 / 2) * Real.exp (-coneB L u0 D Ol rl (u,v)) ∧
      partialV D rl (u,v) ≤ (1 / 2) * Real.exp (-coneB L u0 E O0 r0 (u,0)) := by
  have hmatchB : coneB L u0 D Ol rl (u,0) = coneB L u0 E O0 r0 (u,0) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc u0 u := by simpa only [uIcc_of_le hu] using ht
    dsimp only
    rw [(hmatch t ht').1, (hmatch t ht').2]
  have hbl := blueshift_outgoing_lower hl hL hu hv hrect hr hrv
  rw [hmatchB] at hbl
  have hidentity := incoming_radius_transport hl hu (fun t ht => hrect t ht v ⟨hv,le_rfl⟩)
    (fun t ht => (hrv t ht v ⟨hv,le_rfl⟩).ne') hedge
  refine ⟨hbl, hidentity, ?_⟩
  rw [hidentity]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hbl)) (by norm_num)

end CriticalCollapse.BpChainB
