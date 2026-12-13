module

public import CriticalCollapse.Proofs.SmallA150.StepDCore

@[expose] public section
namespace CriticalCollapse.SmallA150
open Set Filter BpTsc MiscSmall
open scoped Topology

/-- Graph node BP-TSC#stepD-vanishing-mass-difference (BRANCH-POSITIVE L468-L470):
for `0 < δ ≤ 1/10`, `F(x_1) ≤ 0.48 δ` (the numerical constant of Step D.3). -/
theorem tscF_endpoint_le {δ : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/10) :
    tscF δ (tscEndpoint δ) ≤ (48/100 : ℝ) * δ := by
  have hF := bpTsc_F_endpoint_bound hδ hsmall
  have hlog10pos : 1 ≤ Real.log 10 := by
    have he : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1/(10*δ) by positivity)
  have heq : Real.log (1/(10*δ)) = Real.log (1/δ)-Real.log 10 := by
    rw [one_div,Real.log_inv,Real.log_mul (by norm_num : (10 : ℝ) ≠ 0) hδ.ne',
      Real.log_div one_ne_zero hδ.ne',Real.log_one]
    ring
  rw [heq] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hδ.le
  have hcancel : δ*(1/(10*δ)-1) = 1/10-δ := by field_simp
  rw [hcancel] at hmul
  have hlogδ : δ*Real.log (1/δ) ≤ (2303/10000 : ℝ) := by
    have haux := mul_nonneg (show (0 : ℝ) ≤ 1/10-δ by linarith)
      (show 0 ≤ Real.log 10-1 by linarith)
    nlinarith [bpTsc_log_ten_le]
  have hbracket : 1+(561/100 : ℝ)*δ+(1487/1000 : ℝ)*δ*Real.log (1/δ) ≤
      (1 : ℝ)+(561/1000)+(1487/1000)*(2303/10000) := by nlinarith
  have := hF.trans (mul_le_mul_of_nonneg_left hbracket (by positivity : (0 : ℝ) ≤ δ/4))
  linarith

/-- Graph node BP-TSC#stepD-vanishing-mass-difference (BRANCH-POSITIVE L466-L471,
WCC2 l.1338): `F` is decreasing on `[x_1,1]`. -/
theorem tscF_antitoneOn {δ : ℝ} (hδ : 0 < δ) :
    AntitoneOn (tscF δ) (Icc (tscEndpoint δ) 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (f' := fun x => -(tscWeight δ x * tscForcing δ x / x))
  · exact fun x hx => (bpTsc_F_hasDerivAt hδ hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (bpTsc_F_hasDerivAt hδ (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have hx' := interior_subset hx
    have hp := bpTsc_den_pos hδ hx'.1
    have hw : 0 < tscWeight δ x := Real.exp_pos _
    have hf : 0 < tscForcing δ x := by unfold tscForcing; have := hp.2; positivity
    have := hp.1
    have : 0 < tscWeight δ x * tscForcing δ x / x := by positivity
    linarith

/-- Graph node BP-TSC#stepD-vanishing-mass-difference (BRANCH-POSITIVE L466-L471;
WCC2 l.1338, `vanishing-mass-difference-case`). In the setting of Step C (strip
`Σ ⊆ D` regular on `[u_a,u_1]`, (H3), `u_1` the threshold level of Step B with
`r(u_1,v_2) = x_1 r(u_a,v_2)`), assume (H5) and that `m_2 - m_1` vanishes somewhere
on `[u_a,u_1]`, and let `u_s` be the infimum of the zero set. Then `u_s > u_a`;
`x_s := r(u_s,v_2)/r(u_a,v_2) ≥ x_1`; Step C on `[u_a,u_s)` gives
`η_0 ≤ F(x_s)` (since `η(u_s) = 0`); `F` is decreasing so `F(x_s) ≤ F(x_1)`;
`F(x_1) ≤ 0.48 δ_0 < δ_0/2`. -/
theorem bpTscStepD_vanishingMassDifference
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {ua u1 ub v1 v2 : ℝ} (hu1 : u1 ∈ Ioo ua ub) (hub : ub ≤ v1) (hv12 : v1 < v2)
    (hstrip : ∀ u ∈ Icc ua u1, ∀ v ∈ Icc v1 v2,
      (u,v) ∈ D ∧ 0 < partialV D r (u,v))
    (hm1 : ∀ u ∈ Icc ua u1, 1 ≤ hawkingMass Λ D Ω r (u,v1))
    (hδ : 0 < relativeWidth r ua v1 v2 ∧ relativeWidth r ua v1 v2 ≤ 1/10)
    (hη0 : relativeWidth r ua v1 v2 < eta Λ D Ω r v1 v2 ua)
    (hthreshold : r (u1,v2) = tscEndpoint (relativeWidth r ua v1 v2)*r (ua,v2))
    (hex : ∃ u ∈ Icc ua u1, massDifference Λ D Ω r v1 v2 u = 0) :
    let δ := relativeWidth r ua v1 v2
    let us := sInf {u | u ∈ Icc ua u1 ∧ massDifference Λ D Ω r v1 v2 u = 0}
    ua < us ∧ tscEndpoint δ ≤ r (us,v2)/r (ua,v2) ∧
    eta Λ D Ω r v1 v2 ua ≤ tscF δ (r (us,v2)/r (ua,v2)) ∧
    tscF δ (r (us,v2)/r (ua,v2)) ≤ tscF δ (tscEndpoint δ) ∧
    tscF δ (tscEndpoint δ) ≤ (48/100 : ℝ)*δ ∧ (48/100 : ℝ)*δ < δ/2 := by
  intro δ us
  let I := Icc ua u1
  let B := r (ua,v2)
  let E := eta Λ D Ω r v1 v2
  let X := fun u => r (u,v2)/B
  let MD := massDifference Λ D Ω r v1 v2
  have hδpos : 0 < δ := hδ.1
  have hua : ua ∈ I := ⟨le_rfl,hu1.1.le⟩
  have hp1 (u : ℝ) (hu : u ∈ I) := (hstrip u hu v1 ⟨le_rfl,hv12.le⟩).1
  have hp2 (u : ℝ) (hu : u ∈ I) := (hstrip u hu v2 ⟨hv12.le,le_rfl⟩).1
  have hrpos : ∀ u ∈ I, ∀ v ∈ Icc v1 v2, 0 < r (u,v) := by
    intro u hu v hv
    have hz := hd.2.2.2.2.2.2.1 (u,v) (hstrip u hu v hv).1
    apply lt_of_le_of_ne hz.1
    intro hz0
    have he := hz.2.mp hz0.symm
    change u = v at he
    linarith [hu.2,hv.1,hu1.2]
  have hB : 0 < B := hrpos ua hua v2 ⟨hv12.le,le_rfl⟩
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hr1 : ContDiffOn ℝ 1 r D :=
    (solution_two hd).2.2.2.1.of_le (by norm_num)
  have hmass := mass_regular hd
  have hrtrace : ContDiffOn ℝ 1 (fun u => r (u,v2)) I :=
    hr1.comp (by fun_prop) (fun u hu => hp2 u hu)
  have hMDreg : ContDiffOn ℝ 1 MD I := by
    have hm2 := hmass.comp (show ContDiffOn ℝ 1 (fun u : ℝ => (u,v2)) I by fun_prop)
      (fun u hu => hp2 u hu)
    have hm1' := hmass.comp (show ContDiffOn ℝ 1 (fun u : ℝ => (u,v1)) I by fun_prop)
      (fun u hu => hp1 u hu)
    exact hm2.sub hm1'
  have hEreg : ContDiffOn ℝ 1 E I := by
    exact hMDreg.div (contDiffOn_const.mul (hrtrace.pow 2))
      (fun u hu => mul_ne_zero hL.ne' (pow_ne_zero 2 (hrpos u hu v2 ⟨hv12.le,le_rfl⟩).ne'))
  -- the zero set
  set S : Set ℝ := {u | u ∈ Icc ua u1 ∧ MD u = 0} with hS
  have hSclosed : IsClosed S := by
    have := hMDreg.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0:ℝ)))
    exact this
  have hSne : S.Nonempty := by
    obtain ⟨u, hu, h0⟩ := hex
    exact ⟨u, hu, h0⟩
  have hSbdd : BddBelow S := ⟨ua, fun u hu => hu.1.1⟩
  have hus : us ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hle_of_mem : ∀ u ∈ S, us ≤ u := fun u hu => csInf_le hSbdd hu
  have hMDua : 0 < MD ua := by
    by_contra hneg
    have hneg' : MD ua ≤ 0 := not_lt.mp hneg
    have : E ua ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hneg' (mul_nonneg hL.le (sq_nonneg _))
    linarith
  have hua_us : ua < us := by
    rcases eq_or_lt_of_le hus.1.1 with h | h
    · exfalso
      have := hus.2
      rw [← h] at this
      linarith
    · exact h
  have hus_u1 : us ≤ u1 := hus.1.2
  have hpos_before : ∀ u ∈ Ico ua us, 0 < MD u := by
    intro u hu
    by_contra hneg
    have hneg' : MD u ≤ 0 := not_lt.mp hneg
    have huI : Icc ua u ⊆ I := Icc_subset_Icc le_rfl (hu.2.le.trans hus_u1)
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hu.1
      (hMDreg.continuousOn.mono huI) ⟨hneg', hMDua.le⟩
    have hcS : c ∈ S := ⟨⟨hc.1, hc.2.trans (hu.2.le.trans hus_u1)⟩, hc0⟩
    have := hle_of_mem c hcS
    linarith [hc.2, hu.2]
  -- the range of X and the lower bound by x₁
  have hXlow : ∀ u ∈ I, tscEndpoint δ ≤ X u := by
    intro u hu
    have hdec2 := incoming_le hd.2.2.2.2.2.1.2.1 hr1 hu.2
      (fun t ht => hp2 t ⟨hu.1.trans ht.1,ht.2⟩)
      (fun t ht => (BpMon4.gt08_duRadiusNegative hd hΛ (hp2 t ⟨hu.1.trans ht.1,ht.2⟩)).le)
    have hXb : X u1 = tscEndpoint δ := by
      dsimp [X]
      rw [hthreshold]
      exact mul_div_cancel_right₀ _ hB.ne'
    rw [← hXb]
    exact div_le_div_of_nonneg_right hdec2 hB.le
  have hXle : ∀ u ∈ I, X u ≤ 1 := by
    intro u hu
    have hdec1 := incoming_le hd.2.2.2.2.2.1.2.1 hr1 hu.1
      (fun t ht => hp2 t ⟨ht.1,ht.2.trans hu.2⟩)
      (fun t ht => (BpMon4.gt08_duRadiusNegative hd hΛ (hp2 t ⟨ht.1,ht.2.trans hu.2⟩)).le)
    exact (div_le_one hB).mpr hdec1
  have hXrange : ∀ u ∈ I, X u ∈ Icc (tscEndpoint δ) 1 := fun u hu => ⟨hXlow u hu, hXle u hu⟩
  -- continuity of the right side of the Step C inequality
  have hXc : ContinuousOn X I := hrtrace.continuousOn.div_const B
  have hFc : ContinuousOn (tscF δ) (Icc (tscEndpoint δ) 1) := fun x hx =>
    (bpTsc_F_hasDerivAt hδpos hx).continuousAt.continuousWithinAt
  have hWc : ContinuousOn (tscWeight δ) (Icc (tscEndpoint δ) 1) := fun x hx =>
    (bpTsc_weight_hasDerivAt (bpTsc_den_pos hδpos hx.1).1
      (bpTsc_den_pos hδpos hx.1).2).continuousAt.continuousWithinAt
  have hΦc : ContinuousOn (fun u => tscF δ (X u) + E u * tscWeight δ (X u)) I :=
    (hFc.comp hXc hXrange).add (hEreg.continuousOn.mul (hWc.comp hXc hXrange))
  -- Step C on [u_a, u'] for every u' < u_s
  have hstep : ∀ u' ∈ Ioo ua us, E ua ≤ tscF δ (X u') + E u' * tscWeight δ (X u') := by
    intro u' hu'
    have hu'I : Icc ua u' ⊆ I := Icc_subset_Icc le_rfl (hu'.2.le.trans hus_u1)
    have hu'ub : u' ∈ Ioo ua ub := ⟨hu'.1, hu'.2.trans_le (hus_u1.trans hu1.2.le)⟩
    have := stepC_integration_on hd hΛ hu'ub hub hv12
      (fun u hu => hstrip u (hu'I hu))
      (fun u hu => hm1 u (hu'I hu))
      (fun u hu => hpos_before u ⟨hu.1, lt_of_le_of_lt hu.2 hu'.2⟩)
      hδ (fun u hu => hXlow u (hu'I hu)) u' ⟨hu'.1.le, le_rfl⟩
    exact this
  have hNe : (𝓝[Ioo ua us] us).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hua_us]; infer_instance
  have hus_I : us ∈ I := ⟨hus.1.1, hus_u1⟩
  have hlim : Tendsto (fun u => tscF δ (X u) + E u * tscWeight δ (X u))
      (𝓝[Ioo ua us] us) (𝓝 (tscF δ (X us) + E us * tscWeight δ (X us))) :=
    ((hΦc us hus_I).tendsto).mono_left (nhdsWithin_mono _ (fun u hu =>
      ⟨hu.1.le, hu.2.le.trans hus_u1⟩))
  have hEus : E us = 0 := by
    change MD us / (|Λ| * r (us,v2)^2) = 0
    rw [hus.2, zero_div]
  have hbound : E ua ≤ tscF δ (X us) := by
    have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hstep)
    rwa [hEus, zero_mul, add_zero] at this
  have hF1 : (tscEndpoint δ) ∈ Icc (tscEndpoint δ) 1 :=
    ⟨le_rfl, (bpTsc_endpoint hδpos hδ.2).2.1.le⟩
  have hanti := tscF_antitoneOn hδpos hF1 (hXrange us hus_I) (hXlow us hus_I)
  have h48 := tscF_endpoint_le hδpos hδ.2
  exact ⟨hua_us, hXlow us hus_I, hbound, hanti, h48, by linarith⟩

/-- Graph node BP-TSC#stepD-vanishing-mass-difference (BRANCH-POSITIVE L470-L471):
the contradiction of Step D: under (H5) `η_0 > δ_0` the mass difference does not
vanish on `[u_a,u_1]`. -/
theorem bpTscStepD_contradiction
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {ua u1 ub v1 v2 : ℝ} (hu1 : u1 ∈ Ioo ua ub) (hub : ub ≤ v1) (hv12 : v1 < v2)
    (hstrip : ∀ u ∈ Icc ua u1, ∀ v ∈ Icc v1 v2,
      (u,v) ∈ D ∧ 0 < partialV D r (u,v))
    (hm1 : ∀ u ∈ Icc ua u1, 1 ≤ hawkingMass Λ D Ω r (u,v1))
    (hδ : 0 < relativeWidth r ua v1 v2 ∧ relativeWidth r ua v1 v2 ≤ 1/10)
    (hη0 : relativeWidth r ua v1 v2 < eta Λ D Ω r v1 v2 ua)
    (hthreshold : r (u1,v2) = tscEndpoint (relativeWidth r ua v1 v2)*r (ua,v2)) :
    ∀ u ∈ Icc ua u1, massDifference Λ D Ω r v1 v2 u ≠ 0 := by
  intro u hu h0
  obtain ⟨-, -, h1, h2, h3, h4⟩ := bpTscStepD_vanishingMassDifference hd hΛ hu1 hub hv12
    hstrip hm1 hδ hη0 hthreshold ⟨u, hu, h0⟩
  linarith [hδ.1]

end CriticalCollapse.SmallA150
