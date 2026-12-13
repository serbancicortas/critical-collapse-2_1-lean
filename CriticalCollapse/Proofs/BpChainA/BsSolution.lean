module

public import CriticalCollapse.Proofs.BpChainA.Transport
public import CriticalCollapse.Proofs.BpChainA.Blueshift

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory Model2

/-- The source two-variable blueshift primitive b,.
All derivatives in gamma are within the displayed solution domain. -/
noncomputable def stripB (L u0 : ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ t in u0..q.1, (L / 2) * r (t, q.2) * renormLapse D Ω2 r (t, q.2)

/-- The source incoming primitive s,. -/
noncomputable def stripS (L u0 : ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r : ℝ × ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in u0..u, (L / 4) * r (t, 0) ^ 2 * renormLapse D Ω2 r (t, 0)

/-- Graph node BP-BS, calculus input:
every point of the source strip is in the closure of its interior. -/
theorem strip_mem_closure_interior {u0 v1 : ℝ} (hu0 : u0 < 0) (hv1 : 0 < v1)
    {p : ℝ × ℝ} (hp : p ∈ Ico u0 0 ×ˢ Icc 0 v1) :
    p ∈ closure (interior (Ico u0 0 ×ˢ Icc 0 v1)) := by
  rw [interior_prod_eq, interior_Ico, interior_Icc, closure_prod_eq,
    closure_Ioo hu0.ne, closure_Ioo hv1.ne]
  exact ⟨⟨hp.1.1, hp.1.2.le⟩, hp.2⟩

/-- Graph node BP-BS(c), intrinsic normalized-strip step
: integrating the actual wave-radius equation
gives the exact outgoing derivative exp(-b)/2 on the whole strip. -/
theorem bs_radius_transport {Λ u0 v1 : ℝ} (hu0 : u0 < 0) (hv1 : 0 < v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hreg : ∀ p ∈ Ico u0 0 ×ˢ Icc 0 v1, 0 < partialV (Ico u0 0 ×ˢ Icc 0 v1) r p)
    (hnorm : ∀ v ∈ Icc 0 v1, r (u0, v) = (v - u0) / 2) :
    ∀ q ∈ Ico u0 0 ×ˢ Icc 0 v1,
      partialV (Ico u0 0 ×ˢ Icc 0 v1) r q =
        (1 / 2) * Real.exp (-stripB (-Λ) u0 (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r q) := by
  let D := Ico u0 0 ×ˢ Icc 0 v1
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hdv : ContDiffOn ℝ 1 (partialV D r) D := DoubleNull.contDiffOn_partialV hr2 hs.2.1
  have hgc : ContinuousOn (renormLapse D Ω2 r) D :=
    hs.2.2.1.continuousOn.div hdv.continuousOn (fun p hp => (hreg p hp).ne')
  intro q hq
  have hseg : ∀ t ∈ Icc u0 q.1, (t, q.2) ∈ D :=
    fun t ht => ⟨⟨ht.1, ht.2.trans_lt hq.1.2⟩, hq.2⟩
  have hf : ContinuousOn (fun t => partialV D r (t, q.2)) (Icc u0 q.1) :=
    hdv.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hseg
  have hrc : ContinuousOn (fun t => r (t, q.2)) (Icc u0 q.1) :=
    hs.2.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hseg
  have hGc : ContinuousOn (fun t => renormLapse D Ω2 r (t, q.2)) (Icc u0 q.1) :=
    hgc.comp (continuous_id.prodMk continuous_const).continuousOn hseg
  have hk : ContinuousOn (fun t => ((-Λ) / 2) * r (t, q.2) * renormLapse D Ω2 r (t, q.2))
      (Icc u0 q.1) := (continuousOn_const.mul hrc).mul hGc
  have hh := homogeneous_transport hq.1.1 hk hf (fun t ht => ?_)
    (normalized_outgoing_dv hu0 hv1 hs hnorm hq.2)
  · exact hh
  · have hpt := hseg t ⟨ht.1.le, ht.2.le⟩
    have hd := (BpTsc.traceU_derivative
      (hdv.differentiableOn (by norm_num) (t, q.2) hpt) hseg).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    convert hd using 1
    rw [BPIds2.bpIds_waveRadius (solution_two_of_three hs) hpt (hreg _ hpt).ne']
    ring

/-- Graph node BP-BS(a), intrinsic normalized-strip geometry
: the incoming radius and mass lower bounds
propagate to the strip; the radius wave equation gives du r <= -1/2,
and the regular mass algebra gives the upper mass bound. -/
theorem bs_strip_geometry {Λ u0 v1 : ℝ} (hΛ : Λ < 0) (hu0 : u0 < 0) (hv1 : 0 < v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hreg : ∀ p ∈ Ico u0 0 ×ˢ Icc 0 v1, 0 < partialV (Ico u0 0 ×ˢ Icc 0 v1) r p)
    (hnorm : ∀ u ∈ Ico u0 0, r (u, 0) = -u / 2)
    (hm0 : ∀ u ∈ Ico u0 0, 1 ≤ hawkingMass Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0)) :
    ∀ q ∈ Ico u0 0 ×ˢ Icc 0 v1,
      |q.1| / 2 ≤ r q ∧ 0 < r q ∧ partialU (Ico u0 0 ×ˢ Icc 0 v1) r q ≤ -1 / 2 ∧
      (1 ≤ hawkingMass Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r q ∧
        hawkingMass Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r q < 1 + (-Λ) * r q ^ 2) := by
  let D := Ico u0 0 ×ˢ Icc 0 v1
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hdu : ContDiffOn ℝ 1 (partialU D r) D := DoubleNull.contDiffOn_partialU hr2 hs.2.1
  have hrad : ∀ q ∈ D, |q.1| / 2 ≤ r q ∧ 0 < r q := by
    intro q hq
    have hseg : ∀ t ∈ Icc 0 q.2, (q.1, t) ∈ D :=
      fun t ht => ⟨hq.1, ht.1, ht.2.trans hq.2.2⟩
    have h := outgoing_ge hs.2.1 hr1 hq.2.1 hseg (fun t ht => (hreg _ (hseg t ht)).le)
    rw [hnorm q.1 hq.1, ← abs_of_neg hq.1.2] at h
    exact ⟨h, (div_pos (abs_pos.mpr hq.1.2.ne) (by norm_num)).trans_le h⟩
  have hduBound : ∀ q ∈ D, partialU D r q ≤ -1 / 2 := by
    intro q hq
    have hseg : ∀ t ∈ Icc 0 q.2, (q.1, t) ∈ D :=
      fun t ht => ⟨hq.1, ht.1, ht.2.trans hq.2.2⟩
    have hh := BpTsc.outgoing_le hs.2.1 hdu hq.2.1 hseg (fun t ht => ?_)
    · rw [normalized_incoming_du hv1.le hs hnorm hq.1] at hh
      exact hh
    · have hp := hseg t ht
      rw [← DoubleNull.partialU_partialV_comm hr2 hs.2.1 hp (strip_mem_closure_interior hu0 hv1 hp)]
      have hw := (hs.2.2.2.2.2.2 _ hp).2.1
      have hneg : Λ * Ω2 (q.1, t) * r (q.1, t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hΛ.le
          (hs.2.2.2.2.2.1 _ hp).le) (hrad _ hp).2.le
      linarith
  intro q hq
  have hseg : ∀ t ∈ Icc 0 q.2, (q.1, t) ∈ D :=
    fun t ht => ⟨hq.1, ht.1, ht.2.trans hq.2.2⟩
  have hmass := outgoing_ge hs.2.1 (mass_regular_solution hs) hq.2.1 hseg (fun t ht => ?_)
  · refine ⟨(hrad q hq).1, (hrad q hq).2, hduBound q hq, (hm0 q.1 hq.1).trans hmass, ?_⟩
    have hh := (BPIds2.bpIds_regularTrapped_signed (Λ := Λ) (hs.2.2.2.2.2.1 _ hq)
      (lt_of_le_of_lt (hduBound q hq) (by norm_num : (-1 / 2 : ℝ) < 0))).1.mp (hreg q hq)
    linarith
  · have hp := hseg t ht
    rw [(Ident.w2_massPropagation (solution_two_of_three hs) hp (strip_mem_closure_interior hu0 hv1 hp)).1]
    have hΩ := (hs.2.2.2.2.2.1 _ hp).le
    have hduNeg : partialU D r (q.1, t) ≤ 0 := (hduBound _ hp).trans (by norm_num)
    have hfour : 0 ≤ -4 * (Ω2 (q.1, t))⁻¹ * partialU D r (q.1, t) :=
      mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (inv_nonneg.mpr hΩ)) hduNeg
    exact mul_nonneg (mul_nonneg hfour (hrad _ hp).2.le) (sq_nonneg _)

/-- Graph node BP-BS(d), intrinsic incoming lapse estimate
: Ray-u and the exact incoming normalization
make the lapse antitone; the exponential transport formula identifies
exp(-b) gamma with twice that lapse. -/
theorem bs_incoming_lapse {Λ u0 v1 : ℝ} (hu0 : u0 < 0) (hv1 : 0 < v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hreg : ∀ p ∈ Ico u0 0 ×ˢ Icc 0 v1, 0 < partialV (Ico u0 0 ×ˢ Icc 0 v1) r p)
    (hin : ∀ u ∈ Ico u0 0, r (u, 0) = -u / 2)
    (hout : ∀ v ∈ Icc 0 v1, r (u0, v) = (v - u0) / 2) :
    AntitoneOn (fun u => Ω2 (u, 0)) (Ico u0 0) ∧
    (∀ u ∈ Ico u0 0,
      Real.exp (-stripB (-Λ) u0 (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0)) *
        renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0) = 2 * Ω2 (u, 0) ∧
      2 * Ω2 (u, 0) ≤ 2 * Ω2 (u0, 0)) := by
  let D := Ico u0 0 ×ˢ Icc 0 v1
  have hline : ∀ u ∈ Ico u0 0, (u, (0 : ℝ)) ∈ D := fun u hu => ⟨hu, le_rfl, hv1.le⟩
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hs.2.2.1.of_le (by norm_num)
  have hqreg : ContDiffOn ℝ 1 (fun p => (Ω2 p)⁻¹ * partialU D r p) D :=
    (hΩ1.inv (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).mul
      (DoubleNull.contDiffOn_partialU hr2 hs.2.1)
  have hanti : AntitoneOn (fun u => Ω2 (u, 0)) (Ico u0 0) := by
    intro u hu v hv huv
    have hseg : ∀ t ∈ Icc u v, (t, (0 : ℝ)) ∈ D :=
      fun t ht => hline t ⟨hu.1.trans ht.1, ht.2.trans_lt hv.2⟩
    have hh := BpTsc.incoming_le hs.2.1 hqreg huv hseg (fun t ht => ?_)
    · rw [normalized_incoming_du hv1.le hs hin hu, normalized_incoming_du hv1.le hs hin hv] at hh
      have hi : (Ω2 (u, 0))⁻¹ ≤ (Ω2 (v, 0))⁻¹ := by linarith
      exact (inv_le_inv₀ (hs.2.2.2.2.2.1 _ (hline u hu)) (hs.2.2.2.2.2.1 _ (hline v hv))).mp hi
    · have hp := hseg t ht
      rw [(hs.2.2.2.2.2.2 _ hp).2.2.2.1]
      have hrad : 0 ≤ r (t, 0) := by rw [hin t hp.1]; linarith [hp.1.2]
      exact neg_nonpos.mpr (mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (hs.2.2.2.2.2.1 _ hp).le) hrad) (sq_nonneg _))
  refine ⟨hanti, ?_⟩
  intro u hu
  have hdv := bs_radius_transport hu0 hv1 hs hreg hout (u, 0) (hline u hu)
  refine ⟨?_, mul_le_mul_of_nonneg_left (hanti ⟨le_rfl, hu0⟩ hu hu.1) (by norm_num)⟩
  unfold renormLapse
  rw [hdv]
  field_simp

/-- Graph node BP-BS(b), intrinsic cone estimate:
the mass identity, incoming normalization and cone mass lower bound give
exactly gamma >= 8/(L u^2). -/
theorem bs_incoming_gamma {Λ u0 v1 : ℝ} (hΛ : Λ < 0) (hv1 : 0 ≤ v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hreg : ∀ p ∈ Ico u0 0 ×ˢ Icc 0 v1, 0 < partialV (Ico u0 0 ×ˢ Icc 0 v1) r p)
    (hin : ∀ u ∈ Ico u0 0, r (u, 0) = -u / 2)
    (hm0 : ∀ u ∈ Ico u0 0, 1 ≤ hawkingMass Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0)) :
    ∀ u ∈ Ico u0 0, 8 / ((-Λ) * u ^ 2) ≤ renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0) := by
  let D := Ico u0 0 ×ˢ Icc 0 v1
  intro u hu
  have hp : (u, (0 : ℝ)) ∈ D := ⟨hu, le_rfl, hv1⟩
  have hΩ := hs.2.2.2.2.2.1 _ hp
  have hg : 0 < renormLapse D Ω2 r (u, 0) := div_pos hΩ (hreg _ hp)
  have halg := BPIds2.bpIds_massAlgebra (Λ := Λ) (r := r) (D := D) hΩ.ne'
  rw [normalized_incoming_du hv1 hs hin hu, hin u hu] at halg
  have hid : renormLapse D Ω2 r (u, 0) *
      (1 - hawkingMass Λ D Ω2 r (u, 0) + (-Λ) * u ^ 2 / 4) = 2 := by
    have hh := (eq_div_iff hg.ne').mp halg
    nlinarith
  exact bs_gamma_lower (neg_pos.mpr hΛ) hu.2 hg (hm0 u hu) hid

/-- Graph node BP-BS(e,f), source integral normalization
: the two source primitives reduce exactly
to the incoming b and s integrals, not just to comparable quantities. -/
theorem bs_cone_integrals {L u0 v1 u : ℝ} {Ω2 r : ℝ × ℝ → ℝ}
    (hin : ∀ t ∈ Ico u0 0, r (t, 0) = -t / 2) (hu : u ∈ Ico u0 0) :
    stripB L u0 (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0) =
      coneB L u0 (fun t => renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (t, 0)) u ∧
    stripS L u0 (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r u =
      coneS L u0 (fun t => renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (t, 0)) u := by
  constructor
  all_goals
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu.1] at ht
    have ht' : t ∈ Ico u0 0 := ⟨ht.1, ht.2.trans_lt hu.2⟩
    dsimp only
    rw [hin t ht']
  · rw [abs_of_neg ht'.2]; ring
  · ring

end CriticalCollapse.BpChainA
