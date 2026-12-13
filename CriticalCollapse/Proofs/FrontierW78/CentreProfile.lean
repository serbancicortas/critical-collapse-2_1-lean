module

public import CriticalCollapse.Proofs.B0ChainC.ConsequencesSource
public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.B0in286.B0In31
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.FrontierW75.RestrictedDerived
public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.Elem.B0Par
public import CriticalCollapse.Proofs.CovRootA.CentreGauge
public import CriticalCollapse.Proofs.CovRootA.Pointwise

@[expose] public section

namespace CriticalCollapse.FrontierW78

open Set MeasureTheory B0 B0x287 B0ChainB CovRootA Elem FrontierBP
set_option autoImplicit false

/-- Graph node COV-GAUGE#centre-profile: on the
gauge of the cone at `u1` of the fixed Prop. 5.1 background, proper time from
the centre label `s = f₁(u)` to `vStar` is `-u`. The scalar is `-c log(-u)`
and hence `-c` times the logarithm of this proper time, with the source `c(n)`.
The original background fields and coefficients are fixed before the later cone. -/
theorem covGaugeCentreProfile {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ C C_I uIn V0 : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hBG : IsB0Background n Λ κ C C_I uIn V0 Ω r φ)
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioo 0 V0) {u1 : ℝ} (hu1 : u1 ∈ Ico uIn 0) :
    let vStar := gaugeF u1 r 0
    let f := gaugef n u1 r
    ∀ s ∈ Ico 0 vStar,
      let u := Function.invFunOn f (Ico u1 0) s
      (∫ σ in s..vStar, Real.sqrt (gaugeLapse n u1 V0 Ω r (σ, σ))) = -u ∧
      gaugeScalar n u1 V0 r φ (s, s) = -b0c n * Real.log (-u) ∧
      gaugeScalar n u1 V0 r φ (s, s) = -b0c n * Real.log
        (∫ σ in s..vStar, Real.sqrt (gaugeLapse n u1 V0 Ω r (σ, σ))) ∧
      b0c n ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
  intro vStar f
  let F := gaugeF u1 r
  let I := Ico u1 0
  let J := Icc (b0VGamma n u1) V0
  let fi := Function.invFunOn f I
  have hV0 := hVflat.1.trans hVflat.2
  have hSol := covRestrictDerived_sol_of_inputs hn hu1 hV0 hBG.1
  have hExt := covRestrictDerived_extpos hu1 hV0 hBG.1.1.2.2.2.1 hBG.2.2.1
  have hFf := b0GaugeFf_fromSolution_of_inputs hn hΛ hu1.2 hSol hExt hV0
  have hCut : Vflat ∈ Ioc 0 V0 := ⟨hVflat.1, hVflat.2.le⟩
  obtain ⟨_, hfAll, hStar, _⟩ := gaugeDiffeos_of_inputs hu1.2 hCut hFf
  have hf := hfAll 2 (by norm_num)
  have hfd : ∀ u ∈ I, 1 ≤ derivWithin f I u := hFf.2.2.2.2.1
  obtain ⟨_, _, hScalar, hLapse⟩ := gaugeReparam_of_inputs hu1.2 hCut hFf hn
  have hTrace (σ : ℝ) (hσ : σ ∈ Ico 0 vStar) :
      Real.sqrt (gaugeLapse n u1 V0 Ω r (σ, σ)) = (derivWithin f I (fi σ))⁻¹ ∧
      gaugeScalar n u1 V0 r φ (σ, σ) = -b0c n * Real.log (-fi σ) := by
    have hu := hf.mapsTo_inv hσ
    let q := (fi σ, b0VGamma n (fi σ))
    have hq : q ∈ b0P n u1 Vflat :=
      ⟨hu.1, hu.2, le_rfl, (b0Vchart_neg hu.2).le.trans hVflat.1.le⟩
    have hfu : f (fi σ) = σ := hf.rightInvOn hσ
    have hFΓ : F q.2 = σ := hfu
    have hΩ := hLapse q hq
    have hφ := hScalar q hq
    change gaugeLapse n u1 V0 Ω r (f (fi σ), F q.2) =
      Ω q / (derivWithin f I (fi σ) * derivWithin F J q.2) at hΩ
    change gaugeScalar n u1 V0 r φ (f (fi σ), F q.2) = φ q at hφ
    rw [hfu, hFΓ] at hΩ hφ
    obtain ⟨hΩcentre, hFcentre⟩ := centreGaugeIdentities_of_inputs hn hV0 hSol hFf (fi σ) hu
    let jac := 2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1)
    have hjac : 0 < jac := (centreChartJacobian hn hu.2).1
    change Ω q = jac at hΩcentre
    change derivWithin F J q.2 = derivWithin f I (fi σ) * jac at hFcentre
    have hd : 0 < derivWithin f I (fi σ) := zero_lt_one.trans_le (hfd _ hu)
    rw [hΩcentre, hFcentre] at hΩ
    have hratio : jac / (derivWithin f I (fi σ) * (derivWithin f I (fi σ) * jac)) =
        ((derivWithin f I (fi σ))⁻¹) ^ 2 := by
      field_simp [hjac.ne', hd.ne']
    rw [hratio] at hΩ
    refine ⟨?_, hφ.trans (hSol.2.2 (fi σ) hu).2.2.1⟩
    rw [hΩ, Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  have hc : b0c n ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
    rw [(b0Par n hn hΛ).2.1, sub_div, div_self (by positivity : (2 * (n : ℝ)) ≠ 0)]
  intro s hs u
  let lapse : ℝ → ℝ := fun σ => Real.sqrt (gaugeLapse n u1 V0 Ω r (σ, σ))
  have hEq : EqOn (fun σ => (derivWithin f I (fi σ))⁻¹) lapse (uIoo s vStar) := by
    rw [uIoo_of_le hs.2.le]
    exact fun σ hσ => (hTrace σ ⟨hs.1.trans hσ.1.le, hσ.2⟩).1.symm
  have hTime : IntervalIntegrable lapse volume s vStar ∧
      (∫ σ in s..vStar, lapse σ) = -u := by
    obtain ⟨hInt, hValue⟩ := centreProperTime hu1.2 hStar hf hfd s hs
    exact ⟨hInt.congr_uIoo hEq, (intervalIntegral.integral_congr_uIoo hEq).symm.trans hValue⟩
  have hφ := (hTrace s hs).2
  exact ⟨hTime.2, hφ, by rw [hTime.2]; exact hφ, hc⟩

end CriticalCollapse.FrontierW78
