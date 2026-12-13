module

public import CriticalCollapse.Proofs.LocexLean.EnergySource
public import CriticalCollapse.Proofs.LocexLean.NonnegativeIntegrals
public import CriticalCollapse.Proofs.LocexLean.CutoffEstimate
public import CriticalCollapse.Proofs.LocexLean.CutoffLimit

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Filter MeasureTheory Topology Loc4 Loc4b
open scoped ENNReal

/-- Extended nonnegative bulk integral on T_s,. -/
noncomputable def extendedBulk (f : ℝ × ℝ → ℝ) (u v s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ρ in Icc 0 s, ∫⁻ t in Icc (u+ρ) (v-ρ), ENNReal.ofReal (f (ρ,t))

/-- Left null boundary density in. -/
noncomputable def leftNullDensity (u v : ℝ) (φ : ℝ × ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (partialV (energyTrapezoid u v) φ (ρ,u+ρ)+partialU (energyTrapezoid u v) φ (ρ,u+ρ))^2

/-- Right null boundary density in. -/
noncomputable def rightNullDensity (u v : ℝ) (φ : ℝ × ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (partialV (energyTrapezoid u v) φ (ρ,v-ρ)-partialU (energyTrapezoid u v) φ (ρ,v-ρ))^2

/-- Graph node LOCEX-E: the two absorption densities
are continuous and nonnegative off Γ, derived from the source hypotheses. -/
theorem locexE_source_densities {u v : ℝ} (huv : u < v) {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : ScalarEnergySolution u v r φ F) :
    ContinuousOn (absorptionDensity (energyOffCentre u v) r φ) (energyOffCentre u v) ∧
    ContinuousOn (forcingDensity (energyOffCentre u v) r φ) (energyOffCentre u v) ∧
    ∀ q ∈ energyOffCentre u v, 0 ≤ absorptionDensity (energyOffCentre u v) r φ q ∧
      0 ≤ forcingDensity (energyOffCentre u v) r φ q := by
  let K := energyOffCentre u v
  have hK := (locexE_offCentre_geometry huv).1
  have hru : ContinuousOn (partialU K r) K :=
    (contDiffOn_dirD (e := (1,0)) (n := 0) hK h.radius_regular).continuousOn
  have hrv : ContinuousOn (partialV K r) K :=
    (contDiffOn_dirD (e := (0,1)) (n := 0) hK h.radius_regular).continuousOn
  have hφu : ContinuousOn (partialU K φ) K :=
    (contDiffOn_dirD (e := (1,0)) (n := 1) hK h.scalar_off_regular).continuousOn
  have hφv : ContinuousOn (partialV K φ) K :=
    (contDiffOn_dirD (e := (0,1)) (n := 1) hK h.scalar_off_regular).continuousOn
  refine ⟨(hru.div h.radius_regular.continuousOn
      (fun q hq => (h.radius_positive q hq).ne')).mul (hφu.pow 2),
    ((hrv.pow 2).div (h.radius_regular.continuousOn.mul hru)
      (fun q hq => (mul_pos (h.radius_positive q hq) (h.radial_positive q hq)).ne')).mul
      (hφv.pow 2),?_⟩
  intro q hq
  have hr := (h.radius_positive q hq).le
  have hρ := (h.radial_positive q hq).le
  unfold absorptionDensity forcingDensity
  constructor <;> positivity

/-- Graph node LOCEX-E: null boundary densities
are continuous down to Γ under precisely the whole-trapezoid C¹ scalar premise. -/
theorem locexE_null_continuous {u v s : ℝ} (huv : u < v) (hs : s ≤ (v-u)/2)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (energyTrapezoid u v)) :
    ContinuousOn (leftNullDensity u v φ) (Icc 0 s) ∧
      ContinuousOn (rightNullDensity u v φ) (Icc 0 s) := by
  let T := energyTrapezoid u v
  have hT : UniqueDiffOn ℝ T := by
    rw [show T = deltaJ u (v-u) from locexE_trapezoid_eq_deltaJ u v]
    exact uniqueDiffOn_deltaJ u (sub_pos.mpr huv)
  have hu : ContinuousOn (partialU T φ) T :=
    (contDiffOn_dirD (e := (1,0)) (n := 0) hT hφ).continuousOn
  have hv : ContinuousOn (partialV T φ) T :=
    (contDiffOn_dirD (e := (0,1)) (n := 0) hT hφ).continuousOn
  have hl : MapsTo (fun ρ => (ρ,u+ρ)) (Icc 0 s) T := by
    intro ρ hρ
    exact ⟨hρ.1,le_rfl,by linarith [hρ.2]⟩
  have hr : MapsTo (fun ρ => (ρ,v-ρ)) (Icc 0 s) T := by
    intro ρ hρ
    exact ⟨hρ.1,by linarith [hρ.2],le_rfl⟩
  exact ⟨((hv.comp (by fun_prop) hl).add (hu.comp (by fun_prop) hl)).pow 2,
    ((hv.comp (by fun_prop) hr).sub (hu.comp (by fun_prop) hr)).pow 2⟩

/-- Graph node LOCEX-E: finite-cutoff estimate in the
source's whole-trapezoid scalar derivatives; no geometric premise remains. -/
theorem locexE_source_cutoff {u v ε s : ℝ} (huv : u < v) (hε : 0 < ε)
    (hεs : ε < s) (hs : s ≤ (v-u)/2) {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : ScalarEnergySolution u v r φ F) :
    realSliceEnergy u v φ s + cutoffBulk (absorptionDensity (energyOffCentre u v) r φ) u v ε s +
      (∫ ρ in ε..s, leftNullDensity u v φ ρ) + (∫ ρ in ε..s, rightNullDensity u v φ ρ) ≤
      realSliceEnergy u v φ ε+cutoffBulk (forcingDensity (energyOffCentre u v) r φ) u v ε s := by
  obtain ⟨hK,hcl⟩ := locexE_offCentre_geometry huv
  have he := locexE_cutoff_estimate hεs hs (locexE_cutoff_maps hε hs) hK hcl
    h.radius_regular h.scalar_off_regular h.radius_positive h.radial_positive h.scalar_wave
  rw [locexE_slice_offCentre_eq (hε.trans hεs),locexE_slice_offCentre_eq hε] at he
  have hl : (∫ ρ in ε..s,
      (partialV (energyOffCentre u v) φ (ρ,u+ρ)+partialU (energyOffCentre u v) φ (ρ,u+ρ))^2) =
      ∫ ρ in ε..s, leftNullDensity u v φ ρ := by
    apply intervalIntegral.integral_congr
    intro ρ hρ
    rw [uIcc_of_le hεs.le] at hρ
    obtain ⟨hu,hv⟩ := locexE_offCentre_partials u v φ (q := (ρ,u+ρ)) (lt_of_lt_of_le hε hρ.1)
    dsimp only [leftNullDensity]
    rw [hu,hv]
  have hr : (∫ ρ in ε..s,
      (partialV (energyOffCentre u v) φ (ρ,v-ρ)-partialU (energyOffCentre u v) φ (ρ,v-ρ))^2) =
      ∫ ρ in ε..s, rightNullDensity u v φ ρ := by
    apply intervalIntegral.integral_congr
    intro ρ hρ
    rw [uIcc_of_le hεs.le] at hρ
    obtain ⟨hu,hv⟩ := locexE_offCentre_partials u v φ (q := (ρ,v-ρ)) (lt_of_lt_of_le hε hρ.1)
    dsimp only [rightNullDensity]
    rw [hu,hv]
  rwa [hl,hr] at he

/-- Graph node LOCEX-E: interval cutoff convergence
for any nonnegative integrand, including an infinite limiting integral. -/
theorem locexE_interval_cutoff_limit (s : ℝ) (f : ℝ → ℝ≥0∞) :
    Tendsto (fun n : ℕ => ∫⁻ ρ in Icc (1/(n+1 : ℝ)) s, f ρ) atTop
      (𝓝 (∫⁻ ρ in Icc 0 s, f ρ)) := by
  have he := locexE_monotone_cutoff volume (Icc 0 s) (fun ρ : ℝ => ρ) f
  have hcut : ∀ n : ℕ, Icc 0 s ∩ {ρ : ℝ | 1/(n+1 : ℝ) ≤ ρ} = Icc (1/(n+1 : ℝ)) s := by
    intro n
    ext ρ
    have hn : 0 < 1/(n+1 : ℝ) := by positivity
    constructor
    · intro hρ; exact ⟨hρ.2,hρ.1.2⟩
    · intro hρ; exact ⟨⟨hn.le.trans hρ.1,hρ.2⟩,hρ.1⟩
  have hfull : Icc 0 s ∩ {ρ : ℝ | 0 < ρ} = Ioc 0 s := by
    ext ρ
    constructor
    · intro hρ; exact ⟨hρ.2,hρ.1.2⟩
    · intro hρ; exact ⟨⟨hρ.1.le,hρ.2⟩,hρ.1⟩
  simp_rw [hcut] at he
  rw [hfull] at he
  have hae : (∫⁻ ρ in Ioc 0 s, f ρ) = ∫⁻ ρ in Icc 0 s, f ρ :=
    setLIntegral_congr Ioc_ae_eq_Icc
  rwa [hae] at he

/-- Graph node LOCEX-E: every cutoff bulk density
that is nonnegative on the source domain has a nonnegative real integral. -/
theorem locexE_cutoffBulk_nonneg {u v ε s : ℝ} (hε : 0 < ε) (hεs : ε ≤ s)
    (hs : s ≤ (v-u)/2) {f : ℝ × ℝ → ℝ}
    (hf : ∀ q ∈ energyOffCentre u v, 0 ≤ f q) : 0 ≤ cutoffBulk f u v ε s := by
  apply intervalIntegral.integral_nonneg hεs
  intro ρ hρ
  apply intervalIntegral.integral_nonneg (by linarith [hρ.2])
  intro t ht
  have hρpos : 0 < ρ := lt_of_lt_of_le hε hρ.1
  exact hf (ρ,t) ⟨⟨hρpos.le,ht.1,ht.2⟩,hρpos⟩

/-- Graph node LOCEX-E: the cutoff inequality in
extended nonnegative form, with every conversion justified by source regularity. -/
theorem locexE_source_cutoff_extended {u v ε s : ℝ} (huv : u < v) (hε : 0 < ε)
    (hεs : ε < s) (hs : s ≤ (v-u)/2) {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : ScalarEnergySolution u v r φ F) :
    ENNReal.ofReal (realSliceEnergy u v φ s) +
      (∫⁻ ρ in Icc ε s, ∫⁻ t in Icc (u+ρ) (v-ρ),
        ENNReal.ofReal (absorptionDensity (energyOffCentre u v) r φ (ρ,t))) +
      (∫⁻ ρ in Icc ε s, ENNReal.ofReal (leftNullDensity u v φ ρ)) +
      (∫⁻ ρ in Icc ε s, ENNReal.ofReal (rightNullDensity u v φ ρ)) ≤
      ENNReal.ofReal (realSliceEnergy u v φ ε) +
      ∫⁻ ρ in Icc ε s, ∫⁻ t in Icc (u+ρ) (v-ρ),
        ENNReal.ofReal (forcingDensity (energyOffCentre u v) r φ (ρ,t)) := by
  obtain ⟨hB,hF,hnn⟩ := locexE_source_densities huv h
  obtain ⟨hL,hR⟩ := locexE_null_continuous huv hs h.scalar_regular
  have hsub : Icc ε s ⊆ Icc 0 s := fun _ hρ => ⟨hε.le.trans hρ.1,hρ.2⟩
  have hLnn : ∀ ρ ∈ Icc ε s, 0 ≤ leftNullDensity u v φ ρ := fun _ _ => sq_nonneg _
  have hRnn : ∀ ρ ∈ Icc ε s, 0 ≤ rightNullDensity u v φ ρ := fun _ _ => sq_nonneg _
  have he := ENNReal.ofReal_le_ofReal (locexE_source_cutoff huv hε hεs hs h)
  have hEnn : 0 ≤ realSliceEnergy u v φ s :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hEεnn : 0 ≤ realSliceEnergy u v φ ε :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hBnn := locexE_cutoffBulk_nonneg hε hεs.le hs (fun q hq => (hnn q hq).1)
  have hFnn := locexE_cutoffBulk_nonneg hε hεs.le hs (fun q hq => (hnn q hq).2)
  have hLn := intervalIntegral.integral_nonneg (μ := volume) hεs.le hLnn
  have hRn := intervalIntegral.integral_nonneg (μ := volume) hεs.le hRnn
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hEnn hBnn) hLn) hRn,
    ENNReal.ofReal_add (add_nonneg hEnn hBnn) hLn,ENNReal.ofReal_add hEnn hBnn,
    ENNReal.ofReal_add hEεnn hFnn,
    locexE_ofReal_cutoffBulk hε hεs.le hs hB (fun q hq => (hnn q hq).1),
    locexE_ofReal_cutoffBulk hε hεs.le hs hF (fun q hq => (hnn q hq).2),
    locexE_ofReal_intervalIntegral hεs.le (hL.mono hsub) hLnn,
    locexE_ofReal_intervalIntegral hεs.le (hR.mono hsub) hRnn] at he
  exact he

/-- Graph node LOCEX-E, estimate (E) (arXiv v1 L.905): the complete extended nonnegative energy inequality under exactly
the source's C¹(T) and C²(T minus Γ) hypotheses. The datum integral is finite and
is written as ofReal of its real integral; all bulk and null terms may be infinite. -/
theorem locexE_energyEstimate_ofReal {u v : ℝ} (huv : u < v)
    {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (h : ScalarEnergySolution u v r φ F)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (v-u)/2) :
    ENNReal.ofReal (realSliceEnergy u v φ s) +
      extendedBulk (absorptionDensity (energyOffCentre u v) r φ) u v s +
      (∫⁻ ρ in Icc 0 s, ENNReal.ofReal (leftNullDensity u v φ ρ)) +
      (∫⁻ ρ in Icc 0 s, ENNReal.ofReal (rightNullDensity u v φ ρ)) ≤
      ENNReal.ofReal (∫ t in u..v, derivWithin F (Icc u v) t ^ 2) +
      extendedBulk (forcingDensity (energyOffCentre u v) r φ) u v s := by
  rcases hs0.eq_or_lt with hz | hspos
  · subst s
    simp [extendedBulk,locexE_centre_energy huv h]
  have hlim : Tendsto (fun n : ℕ => 1/(n+1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply locexE_cutoff_limit (locexE_bottom_limit huv h)
    (locexE_interval_cutoff_limit s _)
    (locexE_interval_cutoff_limit s _)
    (locexE_interval_cutoff_limit s _)
    (locexE_interval_cutoff_limit s _)
  filter_upwards [hlim.eventually (gt_mem_nhds hspos)] with n hn
  exact locexE_source_cutoff_extended huv (by positivity) hn hs h


/-- Graph node LOCEX-E, estimate (E) (arXiv v1 L.905):
the exact displayed inequality with every term an extended nonnegative integral.
The off-centre radius derivatives agree with the original domain derivatives by locality. -/
theorem locexE_energyEstimate {u v : ℝ} (huv : u < v)
    {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (h : ScalarEnergySolution u v r φ F)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (v-u)/2) :
    sliceEnergy (energyTrapezoid u v) φ u v s +
      extendedBulk (absorptionDensity (energyOffCentre u v) r φ) u v s +
      (∫⁻ ρ in Icc 0 s, ENNReal.ofReal (leftNullDensity u v φ ρ)) +
      (∫⁻ ρ in Icc 0 s, ENNReal.ofReal (rightNullDensity u v φ ρ)) ≤
      (∫⁻ t in Icc u v, ENNReal.ofReal (derivWithin F (Icc u v) t ^ 2)) +
      extendedBulk (forcingDensity (energyOffCentre u v) r φ) u v s := by
  have hT : UniqueDiffOn ℝ (energyTrapezoid u v) := by
    rw [locexE_trapezoid_eq_deltaJ]
    exact uniqueDiffOn_deltaJ u (sub_pos.mpr huv)
  have hu : ContinuousOn (partialU (energyTrapezoid u v) φ) (energyTrapezoid u v) :=
    (contDiffOn_dirD (e := (1,0)) (n := 0) hT h.scalar_regular).continuousOn
  have hv : ContinuousOn (partialV (energyTrapezoid u v) φ) (energyTrapezoid u v) :=
    (contDiffOn_dirD (e := (0,1)) (n := 0) hT h.scalar_regular).continuousOn
  have hP : ContinuousOn (energyDensity (energyTrapezoid u v) φ) (energyTrapezoid u v) :=
    (hu.pow 2).add (hv.pow 2)
  have hline : MapsTo (fun t => (s,t)) (Icc (u+s) (v-s)) (energyTrapezoid u v) :=
    fun t ht => ⟨hs0,ht.1,ht.2⟩
  have hslice : ENNReal.ofReal (realSliceEnergy u v φ s) = sliceEnergy (energyTrapezoid u v) φ u v s :=
    locexE_ofReal_intervalIntegral (by linarith) (hP.comp (by fun_prop) hline)
      (fun t _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hdata : ENNReal.ofReal (∫ t in u..v, derivWithin F (Icc u v) t ^ 2) =
      ∫⁻ t in Icc u v, ENNReal.ofReal (derivWithin F (Icc u v) t ^ 2) :=
    locexE_ofReal_intervalIntegral huv.le
      ((h.datum_regular.continuousOn_derivWithin (uniqueDiffOn_Icc huv) le_rfl).pow 2)
      (fun t _ => sq_nonneg _)
  have he := locexE_energyEstimate_ofReal huv h hs0 hs
  rwa [hslice,hdata] at he

end CriticalCollapse.LocexLean
