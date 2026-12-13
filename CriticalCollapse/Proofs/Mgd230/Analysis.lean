module

public import CriticalCollapse.Proofs.Fs224.CentreReduction
public import CriticalCollapse.Proofs.Mg155.Gauge3

@[expose] public section
namespace CriticalCollapse.Mgd230
open Set Filter Topology MeasureTheory

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
include hd hDp

omit hd in
/-- Graph node MG-DOMAIN (MASS-GAP L303–308): an outgoing slice before the
missing centre endpoint is contained in the development. -/
lemma slice_mem {u : ℝ} (hu : u ∈ Ico 0 a) {v : ℝ} (hv : v ∈ Icc u a) :
    (u,v) ∈ D :=
  hDp (Mg155.mem_deltaP_iff.mpr ⟨hu.1,hv.1,hv.2,hu.2⟩)

/-- Graph node MG-DOMAIN (MASS-GAP L303–308): radius is continuous on each
outgoing slice, with the source's within-domain regularity. -/
lemma radius_slice_continuous {u : ℝ} (hu : u ∈ Ico 0 a) :
    ContinuousOn (fun v => r (u,v)) (Icc u a) :=
  hd.2.2.2.2.2.1.2.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hv => slice_mem hDp hu hv)

/-- Graph node MG-DOMAIN (MASS-GAP L303–308): positive outgoing derivative
makes radius strictly increasing on each outgoing slice. -/
lemma radius_slice_strictMono
    (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
    {u : ℝ} (hu : u ∈ Ico 0 a) :
    StrictMonoOn (fun v => r (u,v)) (Icc u a) := by
  have sol := hd.2.2.2.2.2.1
  have hr1 : ContDiffOn ℝ 1 r D := sol.2.2.2.1.of_le (by
    have hk := sol.1; norm_cast; omega)
  have hc := (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hr1) sol.2.1).continuousOn
  intro x hx y hy hxy
  have hs : ∀ t ∈ uIcc x y, (u,t) ∈ D := by
    intro t ht
    rw [uIcc_of_le hxy.le] at ht
    exact slice_mem hDp hu ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
  have hi : IntervalIntegrable (fun t => partialV D r (u,t)) volume x y :=
    (hc.comp (continuous_const.prodMk continuous_id).continuousOn hs).intervalIntegrable
  have hp : 0 < ∫ t in x..y, partialV D r (u,t) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun t ht =>
      hv (u,t) (Mg155.mem_deltaP_iff.mpr
        ⟨hu.1,hx.1.trans ht.1.le,ht.2.le.trans hy.2,hu.2⟩)) hxy
  rw [Energy2.integral_partialV_segment sol.2.1 hr1 hs] at hp
  linarith

/-- Graph node MG-DOMAIN (MASS-GAP L303–308): each outgoing radius slice
has image the full interval from zero to the outer radius. -/
lemma radius_slice_image
    (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
    {u : ℝ} (hu : u ∈ Ico 0 a) :
    (fun v => r (u,v)) '' Icc u a = Icc 0 (r (u,a)) := by
  have hz : r (u,u) = 0 :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl,hu.2.le⟩)).2.mpr rfl
  simpa only [hz] using (radius_slice_continuous hd hDp hu).image_Icc_of_monotoneOn
    hu.2.le (radius_slice_strictMono hd hDp hv hu).monotoneOn

/-- Graph node MG-DOMAIN (MASS-GAP L308): the centre integrand is integrable
up to the missing endpoint, by GT-08 and continuity below it. -/
lemma centre_intervalIntegrable (hΛ : Λ < 0) (ha : 0 ≤ a) :
    IntervalIntegrable (fun s => 2 * partialV D r (s,s)) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le ha]
  have hc := Mg155.uB_integrand_continuousOn hd hDp
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ico 0 a) volume := integrableOn_const (by simp)
  apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ico)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  have hp := (BpMon4.gt08_diagonalLowerBound hd hΛ
    (hDp (Mg155.diag_mem_deltaP hs)) (hDp (Mg155.diag_mem_deltaP hs))).2
  have hb := BpMon4.gt08_dvRadiusHalf hd hΛ (hDp (Mg155.diag_mem_deltaP hs))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith

/-- Graph node MG-DOMAIN (MASS-GAP L303–308): normalized time extends
continuously to the missing centre time by its defining integral. -/
lemma uB_continuous (hΛ : Λ < 0) (ha : 0 ≤ a) :
    ContinuousOn (Mg155.uB D r) (Icc 0 a) := by
  change ContinuousOn (fun b => ∫ s in (0 : ℝ)..b, 2 * partialV D r (s,s)) (Icc 0 a)
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (centre_intervalIntegrable hd hDp hΛ ha) (show (0 : ℝ) ∈ uIcc 0 a from left_mem_uIcc)
  simpa only [uIcc_of_le ha] using hc

/-- Graph node MG-DOMAIN (MASS-GAP L303–308): normalized time is strictly
increasing including its endpoint integral value. -/
lemma uB_strictMono (hΛ : Λ < 0) (ha : 0 ≤ a) :
    StrictMonoOn (Mg155.uB D r) (Icc 0 a) := by
  have hi := centre_intervalIntegrable hd hDp hΛ ha
  intro x hx y hy hxy
  have hix := hi.mono_set (uIcc_subset_uIcc
    (show x ∈ uIcc 0 a by rwa [uIcc_of_le ha])
    (show y ∈ uIcc 0 a by rwa [uIcc_of_le ha]))
  have hp : 0 < ∫ s in x..y, 2 * partialV D r (s,s) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hix _ hxy
    intro s hs
    have hsI : s ∈ Ico 0 a := ⟨hx.1.trans hs.1.le,hs.2.trans_le hy.2⟩
    have hh := (BpMon4.gt08_diagonalLowerBound hd hΛ
      (hDp (Mg155.diag_mem_deltaP hsI)) (hDp (Mg155.diag_mem_deltaP hsI))).2
    positivity
  have h0x := hi.mono_set (uIcc_subset_uIcc_left
    (show x ∈ uIcc 0 a by rwa [uIcc_of_le ha]))
  have he := intervalIntegral.integral_add_adjacent_intervals h0x hix
  change Mg155.uB D r x < Mg155.uB D r y
  dsimp [Mg155.uB]
  linarith

end
end CriticalCollapse.Mgd230
