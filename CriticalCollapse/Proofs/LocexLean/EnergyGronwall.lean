module

public import CriticalCollapse.Proofs.LocexLean.EnergyEstimate

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Filter MeasureTheory Topology Loc4 Loc4b

/-- Coefficient r_t²/(r r_ρ) in, using off-centre within derivatives. -/
noncomputable def energyDrift (u v : ℝ) (r : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialV (energyOffCentre u v) r q^2/(r q*partialU (energyOffCentre u v) r q)

/-- Exact constant A=sup_(T minus Γ) r_t²/(r r_ρ),.
It is a function of r and the trapezoid only. -/
noncomputable def energyDriftSup (u v : ℝ) (r : ℝ × ℝ → ℝ) : ℝ :=
  sSup (energyDrift u v r '' energyOffCentre u v)

/-- Graph node LOCEX-E: bounded drift gives the
scalar cutoff integral inequality, with all discarded flux and absorption terms nonnegative. -/
theorem locexE_cutoff_gronwall {u v ε s A : ℝ} (huv : u < v) (hε : 0 < ε)
    (hεs : ε < s) (hs : s ≤ (v-u)/2) {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : ScalarEnergySolution u v r φ F) (hA : 0 ≤ A)
    (hcoef : ∀ q ∈ energyOffCentre u v, energyDrift u v r q ≤ A) :
    realSliceEnergy u v φ s ≤ realSliceEnergy u v φ ε+
      A*(∫ ρ in ε..s, realSliceEnergy u v φ ρ) := by
  let K := energyOffCentre u v
  let T := energyTrapezoid u v
  obtain ⟨hB,hF,hnn⟩ := locexE_source_densities huv h
  have hT : UniqueDiffOn ℝ T := by
    rw [show T = deltaJ u (v-u) from locexE_trapezoid_eq_deltaJ u v]
    exact uniqueDiffOn_deltaJ u (sub_pos.mpr huv)
  have hu : ContinuousOn (partialU T φ) T :=
    (contDiffOn_dirD (e := (1,0)) (n := 0) hT h.scalar_regular).continuousOn
  have hv : ContinuousOn (partialV T φ) T :=
    (contDiffOn_dirD (e := (0,1)) (n := 0) hT h.scalar_regular).continuousOn
  have hPc : ContinuousOn (energyDensity T φ) T := (hu.pow 2).add (hv.pow 2)
  have hAc : ContinuousOn (fun q => A*energyDensity T φ q) K :=
    continuousOn_const.mul (hPc.mono inter_subset_left)
  have hforce : ∀ q ∈ K, forcingDensity K r φ q ≤ A*energyDensity T φ q := by
    intro q hq
    obtain ⟨-,hφv⟩ := locexE_offCentre_partials u v φ hq.2
    have hsquare : partialV T φ q^2 ≤ energyDensity T φ q := by
      unfold energyDensity
      linarith [sq_nonneg (partialU T φ q)]
    change energyDrift u v r q*partialV K φ q^2 ≤ _
    rw [hφv]
    exact (mul_le_mul_of_nonneg_right (hcoef q hq) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsquare hA)
  have hi := locexE_cutoffBulk_mono hεs.le hs (locexE_cutoff_maps hε hs) hF hAc hforce
  have hAi : cutoffBulk (fun q => A*energyDensity T φ q) u v ε s =
      A*(∫ ρ in ε..s, realSliceEnergy u v φ ρ) := by
    simp only [cutoffBulk,realSliceEnergy,intervalIntegral.integral_const_mul,T]
  rw [hAi] at hi
  have hcut := locexE_source_cutoff huv hε hεs hs h
  have hb := locexE_cutoffBulk_nonneg hε hεs.le hs (fun q hq => (hnn q hq).1)
  have hl : 0 ≤ ∫ ρ in ε..s, leftNullDensity u v φ ρ :=
    intervalIntegral.integral_nonneg_of_forall hεs.le (fun _ => sq_nonneg _)
  have hr : 0 ≤ ∫ ρ in ε..s, rightNullDensity u v φ ρ :=
    intervalIntegral.integral_nonneg_of_forall hεs.le (fun _ => sq_nonneg _)
  linarith

/-- Graph node LOCEX-E: continuity of the primitive
justifies letting the lower endpoint 1/(n+1) tend to zero in the Gronwall integral. -/
theorem locexE_primitive_lower_limit {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 s)) :
    Tendsto (fun n : ℕ => ∫ ρ in (1/(n+1 : ℝ))..s, f ρ) atTop
      (𝓝 (∫ ρ in (0 : ℝ)..s, f ρ)) := by
  have hint : IntegrableOn f (uIcc 0 s) volume := by
    rw [uIcc_of_le hs.le]
    exact hf.integrableOn_compact isCompact_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval_left hint
  rw [uIcc_of_le hs.le] at hc
  have hlim : Tendsto (fun n : ℕ => 1/(n+1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem : ∀ᶠ n : ℕ in atTop, 1/(n+1 : ℝ) ∈ Icc 0 s := by
    filter_upwards [hlim.eventually (gt_mem_nhds hs)] with n hn
    exact ⟨by positivity,hn.le⟩
  simpa only [Function.comp_def] using (hc 0 ⟨le_rfl,hs.le⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlim,hmem⟩)

/-- Graph node LOCEX-E: exact integral Gronwall
inequality after the centre cutoff is removed, under a radius-only coefficient bound. -/
theorem locexE_integral_inequality {u v A : ℝ} (huv : u < v)
    {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (h : ScalarEnergySolution u v r φ F) (hA : 0 ≤ A)
    (hcoef : ∀ q ∈ energyOffCentre u v, energyDrift u v r q ≤ A)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (v-u)/2) :
    realSliceEnergy u v φ s ≤ (∫ t in u..v, derivWithin F (Icc u v) t^2)+
      ∫ ρ in (0 : ℝ)..s, A*realSliceEnergy u v φ ρ := by
  rcases hs0.eq_or_lt with hz | hspos
  · subst s
    simp [locexE_centre_energy huv h]
  have hEc : ContinuousOn (realSliceEnergy u v φ) (Icc 0 s) :=
    (locexE_slice_energy_continuous huv h.scalar_regular).mono
    (fun x hx => ⟨hx.1,hx.2.trans hs⟩)
  have hlim : Tendsto (fun n : ℕ => realSliceEnergy u v φ (1/(n+1 : ℝ)) +
      A*(∫ ρ in (1/(n+1 : ℝ))..s, realSliceEnergy u v φ ρ)) atTop
      (𝓝 ((∫ t in u..v, derivWithin F (Icc u v) t^2) +
        A*(∫ ρ in (0 : ℝ)..s, realSliceEnergy u v φ ρ))) :=
    (locexE_bottom_limit huv h).add
      (tendsto_const_nhds.mul (locexE_primitive_lower_limit hspos hEc))
  rw [intervalIntegral.integral_const_mul]
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  have heps : Tendsto (fun n : ℕ => 1/(n+1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [heps.eventually (gt_mem_nhds hspos)] with n hn
  exact locexE_cutoff_gronwall huv (by positivity) hn hs h hA hcoef

/-- Graph node LOCEX-E, corollary (E-G):
the precise exponential energy bound for any nonnegative uniform drift bound.
This helper is specialized to the actual supremum in locexE_gronwall below. -/
theorem locexE_gronwall_of_coefficientBound {u v A : ℝ} (huv : u < v)
    {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (h : ScalarEnergySolution u v r φ F) (hA : 0 ≤ A)
    (hcoef : ∀ q ∈ energyOffCentre u v, energyDrift u v r q ≤ A) :
    ∀ s ∈ Icc 0 ((v-u)/2), realSliceEnergy u v φ s ≤
      Real.exp (A*s)*(∫ t in u..v, derivWithin F (Icc u v) t^2) := by
  exact locexE_gronwall_step (locexE_slice_energy_continuous huv h.scalar_regular) hA
    (fun s hs => locexE_integral_inequality huv h hA hcoef hs.1 hs.2)

/-- Graph node LOCEX-E, corollary (E-G):
A is exactly the radius-only supremum on T minus Γ; finite A gives the source's
Gronwall bound, with no extra constant or global regularity premise. -/
theorem locexE_gronwall {u v : ℝ} (huv : u < v)
    {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (h : ScalarEnergySolution u v r φ F)
    (hbounded : BddAbove (energyDrift u v r '' energyOffCentre u v)) :
    ∀ s ∈ Icc 0 ((v-u)/2), realSliceEnergy u v φ s ≤
      Real.exp (energyDriftSup u v r*s)*(∫ t in u..v, derivWithin F (Icc u v) t^2) := by
  have hp : (((v-u)/4,(u+v)/2) : ℝ × ℝ) ∈ energyOffCentre u v := by
    change (0 ≤ (v-u)/4 ∧ u+(v-u)/4 ≤ (u+v)/2 ∧ (u+v)/2 ≤ v-(v-u)/4) ∧ 0 < (v-u)/4
    exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩
  have hcoeff : ∀ q ∈ energyOffCentre u v, energyDrift u v r q ≤ energyDriftSup u v r :=
    fun q hq => le_csSup hbounded ⟨q,hq,rfl⟩
  have hA : 0 ≤ energyDriftSup u v r := by
    have hnonneg : 0 ≤ energyDrift u v r ((v-u)/4,(u+v)/2) := by
      have hr := (h.radius_positive _ hp).le
      have hρ := (h.radial_positive _ hp).le
      unfold energyDrift
      positivity
    exact hnonneg.trans (hcoeff _ hp)
  exact locexE_gronwall_of_coefficientBound huv h hA hcoeff

end CriticalCollapse.LocexLean
