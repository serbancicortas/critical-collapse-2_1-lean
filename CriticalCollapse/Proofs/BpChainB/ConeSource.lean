module

public import CriticalCollapse.Proofs.BpChainB.ConeEstimates
public import CriticalCollapse.Proofs.Ext.Gronwall

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology MeasureTheory

/-- BP-PERT-a#cone-inequalities (F5),:
FTC for the incoming primitive, with the source one-sided derivative at u0. -/
theorem incoming_primitive_derivative {u0 u : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ico u0 0)) (hu : u ∈ Ico u0 0) :
    HasDerivWithinAt (fun t => ∫ z in u0..t, f z) (f u) (Ico u0 0) u := by
  let w := u / 2
  have huw : u < w := by dsimp [w]; linarith [hu.2]
  have hw0 : w < 0 := by dsimp [w]; linarith [hu.2]
  have hsub : Icc u0 w ⊆ Ico u0 0 := fun t ht => ⟨ht.1, ht.2.trans_lt hw0⟩
  have hc' := hc.mono hsub
  have hu' : u ∈ Icc u0 w := ⟨hu.1,huw.le⟩
  have : Fact (u ∈ Icc u0 w) := ⟨hu'⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right
    (s := Icc u0 w) (t := Icc u0 w)
    ((hc.mono (by rw [uIcc_of_le hu.1]; exact fun t ht => ⟨ht.1,ht.2.trans_lt hu.2⟩)).intervalIntegrable)
    (hc'.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u) (hc' u hu')
  apply hd.congr_set
  filter_upwards [Iio_mem_nhds huw] with t ht
  exact propext (and_congr_right (fun _ => iff_of_true ht.le (ht.trans hw0)))

/-- Graph node BP-PERT-a#cone-inequalities:
all F1-F8 comparisons on the normalized incoming cone, conditional on the full
BP-BS conclusion. The solution and incoming normalization are the source bar
gauge context. No individual cone estimate is assumed as a proof-step premise. -/
theorem bpPertA_coneInequalities_of_inputs {L u0 v1 A : ℝ}
    (hL : 0 < L) (hu0 : u0 < 0) (hv1 : 0 ≤ v1) (hA : 0 < A)
    (O r phi : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 (-L) (Ico u0 0 ×ˢ Icc 0 v1) O r phi)
    (hnorm : ∀ u ∈ Ico u0 0, r (u,0) = -u / 2) :
    let E := Ico u0 0 ×ˢ Icc 0 v1
    let gamma := fun u => Model2.renormLapse E O r (u,0)
    let b := fun u => coneB L u0 E O r (u,0)
    let s := coneS L u0 E O r
    let x := coneX u0 E O r
    ∀ (hBPBs : (∀ q ∈ E, 1 ≤ hawkingMass (-L) E O r q ∧ hawkingMass (-L) E O r q ≤ 1 + L * r q ^ 2) ∧
      (∀ u ∈ Ico u0 0, 8 / (L * u ^ 2) ≤ gamma u) ∧
      (∀ q ∈ E, partialV E r q = (1 / 2 : ℝ) * Real.exp (-coneB L u0 E O r q)) ∧
      AntitoneOn (fun u => O (u, 0)) (Ico u0 0) ∧
      (∀ u ∈ Ico u0 0, Real.exp (-b u) * gamma u = 2 * O (u, 0) ∧
        Real.exp (-b u) * gamma u ≤ 2 * A) ∧
      (∀ u ∈ Ico u0 0, 2 * Real.log (u0 / u) ≤ b u ∧ Real.exp (-b u) ≤ (u / u0) ^ 2) ∧
      Tendsto b (𝓝[<] 0) atTop ∧
      (∀ u ∈ Ico u0 0, s u ≤ (|u0| / 4) * b u) ∧
      MonotoneOn s (Ico u0 0) ∧ MonotoneOn b (Ico u0 0) ∧
      (∀ u ∈ Ico u0 0, (∫ t in u0..u, |t| * gamma t * Real.exp (b t)) =
        (4 / L) * (Real.exp (b u) - 1))),
    ∀ u ∈ Ico u0 0,
      Real.exp (-b u) * gamma u ≤ 2 * A ∧
      1 ≤ (L / 8) * u ^ 2 * gamma u ∧
      (Real.exp (-b u) ≤ (u / u0) ^ 2 ∧ 0 ≤ b u) ∧
      (∫ t in u0..u, t ^ 2 * gamma t) = (16 / L) * s u ∧
      HasDerivWithinAt b ((L / 4) * |u| * gamma u) (Ico u0 0) u ∧
      ((∫ t in u0..u, |t| * gamma t * Real.exp (b t)) = (4 / L) * (Real.exp (b u) - 1) ∧
        (∫ t in u0..u, |t| * gamma t * Real.exp (b t)) ≤ (4 / L) * Real.exp (b u)) ∧
      ((∫ t in u0..u, Real.exp (b t)) ≤ |u0| * Real.exp (b u) ∧
        (∫ t in u0..u, gamma t * Real.exp (-b t)) ≤ 2 * A * |u0|) ∧
      (∀ t ∈ Icc u0 u, Real.exp (-b u / 2) ≤ Real.exp (-b t / 2) ∧
        |t| ^ (3 / 2 : ℝ) ≤ t ^ 2 * |u| ^ (-1 / 2 : ℝ)) ∧
      Real.exp (-b u / 2) * x u ≤ Real.sqrt (2 * A) * |u| ^ (-1 / 2 : ℝ) * (16 / L) * s u ∧
      (Real.sqrt (|u| * gamma u) * Real.exp (-b u) * x u ≤ (32 * A / L) * s u ∧
        |u| * gamma u * Real.exp (-b u) * x u ≤ (32 * A / L) * s u * Real.sqrt (|u| * gamma u)) ∧
      |u| * gamma u * Real.exp (-b u) * x u ≤
        (16 * Real.sqrt (2 * A) / L) * s u * |u| ^ (1 / 2 : ℝ) * gamma u * Real.exp (-b u / 2) ∧
      Real.exp (-b u) * (|u| * gamma u) ^ (3 / 2 : ℝ) ≤
        |u0| * Real.sqrt (2 * A) * Real.exp (-b u / 2) * |u| ^ (1 / 2 : ℝ) * gamma u ∧
      |u| * gamma u ≤ 2 * A * |u0| * Real.exp (b u) ∧
      MonotoneOn b (Ico u0 0) ∧ MonotoneOn s (Ico u0 0) ∧
        MonotoneOn x (Ico u0 0) ∧ AntitoneOn (fun t => O (t,0)) (Ico u0 0) := by
  dsimp only
  intro hBPBs
  let E := Ico u0 0 ×ˢ Icc 0 v1
  let gamma := fun u => Model2.renormLapse E O r (u,0)
  let b := fun u => coneB L u0 E O r (u,0)
  let s := coneS L u0 E O r
  let x := coneX u0 E O r
  obtain ⟨_, hGlow, hRv, hOmono, hF1, hF3, _, _, hsmono, hbmono, hF5⟩ := hBPBs
  have hcone : ∀ u ∈ Ico u0 0, (u,(0 : ℝ)) ∈ E := fun u hu => ⟨hu, le_rfl, hv1⟩
  have hRvPos : ∀ u ∈ Ico u0 0, 0 < partialV E r (u,0) := by
    intro u hu
    rw [hRv _ (hcone u hu)]
    positivity
  have hgpos : ∀ u ∈ Ico u0 0, 0 < gamma u := by
    intro u hu
    exact div_pos (hsol.2.2.2.2.2.1 _ (hcone u hu)) (hRvPos u hu)
  have hgc : ContinuousOn gamma (Ico u0 0) :=
    (hsol.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hcone).div
      ((DoubleNull.contDiffOn_partialV (n := 1) (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn hcone) (fun u hu => (hRvPos u hu).ne')
  have hbzero : b u0 = 0 := by simp [b, coneB]
  have hszero : s u0 = 0 := by simp [s, coneS]
  have hxmono : MonotoneOn x (Ico u0 0) := by
    intro a ha c hc hac
    have hsub : Icc u0 c ⊆ Ico u0 0 := fun t ht => ⟨ht.1, ht.2.trans_lt hc.2⟩
    have hg := hgc.mono hsub
    have hxc : ContinuousOn (fun t => (|t| * gamma t) ^ (3 / 2 : ℝ)) (Icc u0 c) :=
      (continuousOn_id.abs.mul hg).rpow_const (by norm_num)
    apply intervalIntegral.integral_mono_interval le_rfl ha.1 hac ?_ (hxc.intervalIntegrable_of_Icc (μ := volume) hc.1)
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro t ht
    have hg0 := (hgpos t (hsub ⟨ht.1.le,ht.2⟩)).le
    positivity
  intro u hu
  have hsub : Icc u0 u ⊆ Ico u0 0 := fun t ht => ⟨ht.1, ht.2.trans_lt hu.2⟩
  have hg : ContinuousOn gamma (Icc u0 u) := hgc.mono hsub
  have hbc : ContinuousOn b (Icc u0 u) := by
    change ContinuousOn (fun u => ∫ t in u0..u, (L / 2) * r (t,0) * gamma t) (Icc u0 u)
    apply Ext.continuousOn_primitive_Icc hu.1
    exact (continuousOn_const.mul (hsol.2.2.2.1.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => hcone t (hsub ht)))).mul hg
  have hbderiv : HasDerivWithinAt b ((L / 4) * |u| * gamma u) (Ico u0 0) u := by
    have hk : ContinuousOn (fun t => (L / 2) * r (t,0) * gamma t) (Ico u0 0) :=
      (continuousOn_const.mul (hsol.2.2.2.1.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn hcone)).mul hgc
    have hd := incoming_primitive_derivative hk hu
    change HasDerivWithinAt b ((L / 2) * r (u,0) * gamma u) (Ico u0 0) u at hd
    convert hd using 1
    rw [hnorm u hu, abs_of_neg hu.2]
    ring
  have hF4 : (∫ t in u0..u, t ^ 2 * gamma t) = (16 / L) * s u := by
    have hid : s u = (L / 16) * ∫ t in u0..u, t ^ 2 * gamma t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' := hsub (by simpa only [uIcc_of_le hu.1] using ht)
      dsimp only [s, coneS, gamma]
      rw [hnorm t ht']
      ring
    rw [hid]
    field_simp
  have hspos : 0 ≤ s u := by
    have hh := hsmono ⟨le_rfl, hu0⟩ hu hu.1
    change s u0 ≤ s u at hh
    rwa [hszero] at hh
  have hxpos : 0 ≤ x u := by
    dsimp only [x, coneX]
    apply intervalIntegral.integral_nonneg hu.1
    intro t ht
    have hg0 := (hgpos t (hsub ht)).le
    positivity
  have hF7 := bpPertA_cone_F7 hu hg (fun t ht => (hgpos t (hsub ht)).le)
    (fun t ht => hbmono (hsub ht) hu ht.2) (fun t ht => (hF1 t (hsub ht)).2)
  change Real.exp (-b u / 2) * x u ≤
    Real.sqrt (2 * A) * |u| ^ (-1 / 2 : ℝ) * (∫ t in u0..u, t ^ 2 * gamma t) at hF7
  rw [hF4] at hF7
  have hF7' : Real.exp (-b u / 2) * x u ≤ Real.sqrt (2 * A) * |u| ^ (-1 / 2 : ℝ) * (16 / L) * s u := by
    simpa only [mul_assoc] using hF7
  obtain ⟨h8a,h8b⟩ := bpPertA_cone_F8ab hu.2 (hgpos u hu).le hA.le hL hspos hxpos (hF1 u hu).2 hF7'
  have huabs : |u| ≤ |u0| := by rw [abs_of_neg hu.2, abs_of_neg hu0]; linarith [hu.1]
  refine ⟨(hF1 u hu).2, ?_, ⟨(hF3 u hu).2, ?_⟩, hF4, hbderiv, ⟨hF5 u hu, ?_⟩, ⟨?_, ?_⟩,
    (fun t ht => ⟨?_, bpPertA_cone_power ht.2 hu.2⟩), hF7', h8a, h8b,
    bpPertA_cone_F8c (hgpos u hu).le huabs (hF1 u hu).2,
    bpPertA_cone_F8d hA.le huabs (hF1 u hu).2, hbmono, hsmono, hxmono, hOmono⟩
  · have hh := (div_le_iff₀ (mul_pos hL (sq_pos_of_ne_zero hu.2.ne))).mp (hGlow u hu)
    nlinarith only [hh]
  · have hh := hbmono ⟨le_rfl,hu0⟩ hu hu.1
    change b u0 ≤ b u at hh
    rwa [hbzero] at hh
  · rw [hF5 u hu]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (by positivity)
  · have hh := intervalIntegral.integral_mono_on (g := fun _ => Real.exp (b u)) hu.1
      (hbc.rexp.intervalIntegrable_of_Icc (μ := volume) hu.1)
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hu.1)
      (fun t ht => Real.exp_le_exp.mpr (hbmono (hsub ht) hu ht.2))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by rw [abs_of_neg hu0]; linarith [hu.2]) (Real.exp_pos _).le)
  · have hh := intervalIntegral.integral_mono_on (g := fun _ => 2 * A) hu.1
      ((hg.mul hbc.neg.rexp).intervalIntegrable_of_Icc (μ := volume) hu.1)
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hu.1)
      (fun t ht => by
        change gamma t * Real.exp (-b t) ≤ 2 * A
        simpa only [mul_comm] using (hF1 t (hsub ht)).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hh
    exact hh.trans (by
      have hl : u - u0 ≤ |u0| := by rw [abs_of_neg hu0]; linarith [hu.2]
      have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2 * A by positivity)
      simpa only [mul_comm] using hm)
  · exact Real.exp_le_exp.mpr (by linarith only [hbmono (hsub ht) hu ht.2])

end CriticalCollapse.BpChainB
