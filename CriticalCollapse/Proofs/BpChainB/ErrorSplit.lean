module

public import CriticalCollapse.Proofs.BpChainB.ErrorLinearisation
public import CriticalCollapse.Proofs.BpChainB.TermIAnalysis
public import CriticalCollapse.Proofs.Ext.Gronwall

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-b#terms,: the exact reciprocal
decomposition of the scalar term, with the source radius bounds. -/
theorem error_split_pointwise {L u rl r0 gl g0 tl dul du0 : ℝ}
    (hL : 0 ≤ L) (hu : u < 0) (hrl : |u| / 2 ≤ rl)
    (hr0 : |u| / 2 ≤ r0) (hr0u : r0 ≤ |u|) :
    |(L / 2) * (rl * gl - r0 * g0) * tl -
        (1 / 2 : ℝ) * ((Real.sqrt rl)⁻¹ * dul - (Real.sqrt r0)⁻¹ * du0)| ≤
      |u|⁻¹ * |Real.sqrt rl * dul - Real.sqrt r0 * du0| +
        2 * |u| ^ (-3 / 2 : ℝ) * |rl - r0| * |du0| +
        (L / 2) * |rl * gl - r0 * g0| * |tl| := by
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hl : 0 < rl := (half_pos hU).trans_le hrl
  have h0 : 0 < r0 := (half_pos hU).trans_le hr0
  have hsL : Real.sqrt rl ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have hs0 : Real.sqrt r0 ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have hli : (Real.sqrt rl)⁻¹ * dul = (Real.sqrt rl * dul) / rl := by
    calc
      _ = (Real.sqrt rl * dul) / Real.sqrt rl ^ 2 := by field_simp
      _ = _ := by rw [Real.sq_sqrt hl.le]
  have h0i : (Real.sqrt r0)⁻¹ * du0 = (Real.sqrt r0 * du0) / r0 := by
    calc
      _ = (Real.sqrt r0 * du0) / Real.sqrt r0 ^ 2 := by field_simp
      _ = _ := by rw [Real.sq_sqrt h0.le]
  have hp := reciprocal_radius_difference (A := Real.sqrt rl * dul)
    (B := Real.sqrt r0 * du0) (half_pos hU) hrl hr0
  have hs : |Real.sqrt r0 * du0| ≤ Real.sqrt |u| * |du0| := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr0u) (abs_nonneg _)
  have hsp := mul_le_mul_of_nonneg_left hs (abs_nonneg (rl-r0))
  have hsd := div_le_div_of_nonneg_right hsp (sq_nonneg (|u| / 2))
  have hh := mul_le_mul_of_nonneg_left (hp.trans (add_le_add le_rfl hsd))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hpow : Real.sqrt |u| / |u| ^ 2 = |u| ^ (-3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast |u| 2,← Real.rpow_sub hU]
    norm_num
  have halg : (1 / 2 : ℝ) *
      (|Real.sqrt rl * dul - Real.sqrt r0 * du0| / (|u| / 2) +
        |rl-r0| * (Real.sqrt |u| * |du0|) / (|u| / 2) ^ 2) =
      |u|⁻¹ * |Real.sqrt rl * dul - Real.sqrt r0 * du0| +
        2 * |u| ^ (-3 / 2 : ℝ) * |rl-r0| * |du0| := by
    rw [← hpow]
    field_simp
  rw [halg] at hh
  have he : |(1 / 2 : ℝ) * ((Real.sqrt rl)⁻¹ * dul - (Real.sqrt r0)⁻¹ * du0)| ≤
      |u|⁻¹ * |Real.sqrt rl * dul - Real.sqrt r0 * du0| +
        2 * |u| ^ (-3 / 2 : ℝ) * |rl-r0| * |du0| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),hli,h0i]
    exact hh
  calc
    _ ≤ |(L / 2) * (rl * gl-r0 * g0) * tl| +
        |(1 / 2 : ℝ) * ((Real.sqrt rl)⁻¹ * dul - (Real.sqrt r0)⁻¹ * du0)| := abs_sub _ _
    _ ≤ (L / 2) * |rl * gl-r0 * g0| * |tl| +
        (|u|⁻¹ * |Real.sqrt rl * dul - Real.sqrt r0 * du0| +
          2 * |u| ^ (-3 / 2 : ℝ) * |rl-r0| * |du0|) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ L / 2)]
      exact add_le_add le_rfl he
    _ = _ := by ring

/-- BP-PERT-b#terms,: integrating the
three nonnegative summands gives the exact factor three in the split of Q. -/
theorem integral_sq_split_three {a b v : ℝ} {F A B C : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hv : 0 ≤ v)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc 0 v))
    (hA : ContinuousOn A (Icc a b ×ˢ Icc 0 v))
    (hB : ContinuousOn B (Icc a b ×ˢ Icc 0 v))
    (hC : ContinuousOn C (Icc a b ×ˢ Icc 0 v))
    (hF0 : ∀ q ∈ Icc a b ×ˢ Icc 0 v, 0 ≤ F q)
    (hbound : ∀ q ∈ Icc a b ×ˢ Icc 0 v, F q ≤ A q + B q + C q) :
    (∫ z in (0 : ℝ)..v, (∫ t in a..b, F (t,z)) ^ 2) ≤
      3 * ((∫ z in (0 : ℝ)..v, (∫ t in a..b, A (t,z)) ^ 2) +
        (∫ z in (0 : ℝ)..v, (∫ t in a..b, B (t,z)) ^ 2) +
        (∫ z in (0 : ℝ)..v, (∫ t in a..b, C (t,z)) ^ 2)) := by
  have hcF := incoming_integral_continuous hab hF
  have hcA := incoming_integral_continuous hab hA
  have hcB := incoming_integral_continuous hab hB
  have hcC := incoming_integral_continuous hab hC
  have hpoint : ∀ z ∈ Icc 0 v, (∫ t in a..b, F (t,z)) ^ 2 ≤
      3 * ((∫ t in a..b, A (t,z)) ^ 2 +
        (∫ t in a..b, B (t,z)) ^ 2 + (∫ t in a..b, C (t,z)) ^ 2) := by
    intro z hz
    have htrace : ∀ {G : ℝ × ℝ → ℝ}, ContinuousOn G (Icc a b ×ˢ Icc 0 v) →
        IntervalIntegrable (fun t => G (t,z)) volume a b := fun h =>
      (h.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hz⟩)).intervalIntegrable_of_Icc hab
    have h := intervalIntegral.integral_mono_on hab (htrace hF)
      (((htrace hA).add (htrace hB)).add (htrace hC)) (fun t ht => hbound (t,z) ⟨ht,hz⟩)
    rw [intervalIntegral.integral_add ((htrace hA).add (htrace hB)) (htrace hC),
      intervalIntegral.integral_add (htrace hA) (htrace hB)] at h
    have hn : 0 ≤ ∫ t in a..b, F (t,z) :=
      intervalIntegral.integral_nonneg hab (fun t ht => hF0 (t,z) ⟨ht,hz⟩)
    have hs := pow_le_pow_left₀ hn h 2
    nlinarith only [hs,sq_nonneg ((∫ t in a..b, A (t,z)) - (∫ t in a..b, B (t,z))),
      sq_nonneg ((∫ t in a..b, A (t,z)) - (∫ t in a..b, C (t,z))),
      sq_nonneg ((∫ t in a..b, B (t,z)) - (∫ t in a..b, C (t,z)))]
  have h := intervalIntegral.integral_mono_on hv
    ((hcF.pow 2).intervalIntegrable_of_Icc (μ := volume) hv)
    (((((hcA.pow 2).add (hcB.pow 2)).add (hcC.pow 2)).const_mul 3).intervalIntegrable_of_Icc
      (μ := volume) hv) hpoint
  rw [intervalIntegral.integral_const_mul] at h
  dsimp only [Pi.pow_apply, Pi.add_apply] at h
  have hAi : IntervalIntegrable (fun z => (∫ t in a..b, A (t,z)) ^ 2) volume 0 v :=
    (hcA.pow 2).intervalIntegrable_of_Icc hv
  have hBi : IntervalIntegrable (fun z => (∫ t in a..b, B (t,z)) ^ 2) volume 0 v :=
    (hcB.pow 2).intervalIntegrable_of_Icc hv
  have hCi : IntervalIntegrable (fun z => (∫ t in a..b, C (t,z)) ^ 2) volume 0 v :=
    (hcC.pow 2).intervalIntegrable_of_Icc hv
  rw [intervalIntegral.integral_add (f := fun z =>
      (∫ t in a..b, A (t,z)) ^ 2 + (∫ t in a..b, B (t,z)) ^ 2)
      (g := fun z => (∫ t in a..b, C (t,z)) ^ 2) (hAi.add hBi) hCi,
    intervalIntegral.integral_add (f := fun z => (∫ t in a..b, A (t,z)) ^ 2)
      (g := fun z => (∫ t in a..b, B (t,z)) ^ 2) hAi hBi] at h
  exact h

/-- BP-PERT-b#terms,: the actual source
Err satisfies Q <= 3(I+II+III). All four double integrands are continuous
on the source rectangle; no integrability or error-splitting premise is added. -/
theorem bpPertB_error_split {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {L u0 u v : ℝ}
    (hL : 0 ≤ L) (hu : u ∈ Ico u0 0) (hv : 0 ≤ v)
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hKD : Icc u0 u ×ˢ Icc 0 v ⊆ D) (hKE : Icc u0 u ×ˢ Icc 0 v ⊆ E)
    (hrvl : ∀ q ∈ Icc u0 u ×ˢ Icc 0 v, partialV D rl q ≠ 0)
    (hrv0 : ∀ q ∈ Icc u0 u ×ˢ Icc 0 v, partialV E r0 q ≠ 0)
    (hrl : ∀ q ∈ Icc u0 u ×ˢ Icc 0 v, |q.1|/2 ≤ rl q)
    (hr0 : ∀ q ∈ Icc u0 u ×ˢ Icc 0 v, |q.1|/2 ≤ r0 q ∧ r0 q ≤ |q.1|) :
    errorIntegral L u0 E D O0 r0 phi0 Ol rl phil (u,v) ≤
      3 * (errorTermI L u0 E D O0 r0 phi0 rl phil (u,v) +
        errorTermII L u0 E O0 r0 phi0 rl (u,v) +
        errorTermIII L u0 E D O0 r0 phi0 Ol rl (u,v)) := by
  let K := Icc u0 u ×ˢ Icc 0 v
  have hn : ∀ q ∈ K, q.1 < 0 := fun q hq => hq.1.2.trans_lt hu.2
  have hrl0 : ∀ q ∈ K, 0 < rl q := fun q hq =>
    (half_pos (abs_pos.mpr (hn q hq).ne)).trans_le (hrl q hq)
  have hr00 : ∀ q ∈ K, 0 < r0 q := fun q hq =>
    (half_pos (abs_pos.mpr (hn q hq).ne)).trans_le (hr0 q hq).1
  have hrcL := hl.2.2.2.1.continuousOn.mono hKD
  have hrc0 := hb.2.2.2.1.continuousOn.mono hKE
  have hgcL := gamma_continuousOn hl hKD hrvl
  have hgc0 := gamma_continuousOn hb hKE hrv0
  have htc0 := theta_continuousOn hb hKE hrv0
  have hpcL := (DoubleNull.contDiffOn_partialU (n := 1) hl.2.2.2.2.1 hl.2.1).continuousOn.mono hKD
  have hpc0 := (DoubleNull.contDiffOn_partialU (n := 1) hb.2.2.2.2.1 hb.2.1).continuousOn.mono hKE
  have hbc : ContinuousOn (fun t => coneB L u0 E O0 r0 (t,0)) (Icc u0 u) := by
    change ContinuousOn (fun t => ∫ z in u0..t, (L/2)*r0 (z,0)*renormLapse E O0 r0 (z,0)) (Icc u0 u)
    apply Ext.continuousOn_primitive_Icc hu.1
    have hseg : ∀ t ∈ Icc u0 u, (t,(0 : ℝ)) ∈ K := fun t ht => ⟨ht,le_rfl,hv⟩
    exact (continuousOn_const.mul (hrc0.comp (continuous_id.prodMk continuous_const).continuousOn hseg)).mul
      (hgc0.comp (continuous_id.prodMk continuous_const).continuousOn hseg)
  have hweight : ContinuousOn (fun q : ℝ × ℝ => Real.exp (-coneB L u0 E O0 r0 (q.1,0))) K :=
    (hbc.comp continuous_fst.continuousOn (fun q hq => hq.1)).neg.rexp
  have hUinv : ContinuousOn (fun q : ℝ × ℝ => |q.1|⁻¹) K :=
    continuous_fst.continuousOn.abs.inv₀ (fun q hq => (abs_pos.mpr (hn q hq).ne).ne')
  have hUpow : ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ (-3/2 : ℝ)) K :=
    continuous_fst.continuousOn.abs.rpow_const (fun q hq => Or.inl (abs_pos.mpr (hn q hq).ne).ne')
  have hec : ContinuousOn (perturbationError L E D O0 r0 phi0 Ol rl phil) K :=
    (((continuousOn_const.mul ((hrcL.mul hgcL).sub (hrc0.mul hgc0))).mul htc0).sub
      (continuousOn_const.mul (((hrcL.sqrt.inv₀ (fun q hq => (Real.sqrt_pos.2 (hrl0 q hq)).ne')).mul hpcL).sub
        ((hrc0.sqrt.inv₀ (fun q hq => (Real.sqrt_pos.2 (hr00 q hq)).ne')).mul hpc0))))
  have hAc := ((hUinv.mul ((hrcL.sqrt.mul hpcL).sub (hrc0.sqrt.mul hpc0)).abs).mul hweight)
  have hBc := ((((hUpow.const_mul 2).mul (hrcL.sub hrc0).abs).mul hpc0.abs).mul hweight)
  have hCc := (((((hrcL.mul hgcL).sub (hrc0.mul hgc0)).abs.const_mul (L/2)).mul htc0.abs).mul hweight)
  apply integral_sq_split_three hu.1 hv (hec.abs.mul hweight) hAc hBc hCc
  · intro q hq
    dsimp only [Pi.mul_apply]
    positivity
  · intro q hq
    have hh := error_split_pointwise (gl := renormLapse D Ol rl q)
      (g0 := renormLapse E O0 r0 q) (tl := renormDvPhi E r0 phi0 q)
      (dul := partialU D phil q) (du0 := partialU E phi0 q)
      hL (hn q hq) (hrl q hq) (hr0 q hq).1 (hr0 q hq).2
    have hm := mul_le_mul_of_nonneg_right hh
      (Real.exp_pos (-coneB L u0 E O0 r0 (q.1,0))).le
    simpa only [perturbationError,add_mul,Pi.mul_apply,Pi.sub_apply] using hm

end CriticalCollapse.BpChainB

