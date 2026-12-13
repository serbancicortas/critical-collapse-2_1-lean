module

public import CriticalCollapse.Proofs.RiiOwnerB.IncomingAsymptotic
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarEnergy
public import CriticalCollapse.Section4.RegionII

@[expose] public section

namespace CriticalCollapse.RrChainC

open Set MeasureTheory DoubleNull RiiOwnerB

/-- RR-64-B1 (RR64B-CLOSE §4.1, source L.1705): the first-strip
incoming scalar estimate on a closed negative power-chart slice.
The approximate outgoing derivative and the A1 error flux together
give the full scalar flux used in weighted wave transport. The bound
is uniform for the real index between two and the original index. -/
theorem rr64b1_firstStripIncomingScalar {n K B E T C : ℝ}
    (hK : 1 ≤ K) (hB : 0 ≤ B) (hE : 0 ≤ E) (hT : 0 ≤ T) (hC : 0 ≤ C)
    {c : ℝ} (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1)
    (hmn : 1 / (2 * (1 - c ^ 2)) ≤ n) {δ : ℝ} (hδ : 2 - alphaC c ≤ δ)
    {Λ u a b : ℝ} (hu : u < 0) (hu1 : |u| ≤ 1) (hab : a ≤ b) (hb : b ≤ 0)
    (ha : |a| ≤ K * |u| ^ (2 - alphaC c))
    {D : Set (ℝ × ℝ)} {Ω r φ φa : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hseg : ∀ v ∈ Icc a b, (u,v) ∈ D)
    (hinterior : ∀ v ∈ Icc a b, (u,v) ∈ closure (interior D))
    (hrad : ∀ v ∈ Icc a b, |u| / 4 ≤ r (u,v) ∧ r (u,v) ≤ |u|)
    (hru : ∀ v ∈ Icc a b, |partialU D r (u,v)| ≤ 1)
    (hradDiff : |r (u,a) - r (u,b)| ≤ 2 * C * |u| ^ (c ^ 2 + 2))
    (htrace : abs (partialU D φ (u,a) - c / |u|) ≤ T * |u| ^ (1 - alphaC c))
    (hφa : ContDiffOn ℝ 1 φa D)
    (hApprox : ∀ v ∈ Icc a b,
      |partialV D φa (u,v)| ≤
        B * (|u| ^ (-(1 / 2) : ℝ) * |v| ^ (1 / (2 * (1 - c ^ 2)) - 1)))
    (hFlux : (∫ v in a..b, partialV D (φ - φa) (u,v) ^ 2) ≤ E * |u| ^ δ) :
    abs (partialU D φ (u,b) - c / |u|) ≤
      2 * (Real.sqrt K * Real.sqrt (2 * (E + (B * K ^ (n - 1)) ^ 2 * K)) +
        T + 2 * C) * |u| ^ (1 - alphaC c) := by
  let X := |u|
  let β := 2 - alphaC c
  let m := 1 / (2 * (1 - c ^ 2))
  let M := B * K ^ (n - 1)
  have hX : 0 < X := abs_pos.mpr hu.ne
  have hβeq : β = (1 - c ^ 2) * (c ^ 2 + 2) := by dsimp [β,alphaC]; ring
  have hβ : 0 < β := by rw [hβeq]; positivity
  have hβ1 : β ≤ 1 := by
    dsimp [β,alphaC]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ c^2+7/4 by positivity)]
  have hm : 2 ≤ m := by
    dsimp [m]
    exact (le_div_iff₀ (by positivity : 0 < 2*(1-c^2))).2 (by linarith only [hc])
  have hβm : β * m = (c ^ 2 + 2) / 2 := by
    rw [hβeq]
    dsimp only [m]
    field_simp [sub_ne_zero.mpr hc1.ne']
  have hexp : 0 ≤ -(1 / 2 : ℝ) + β * (m - 1) := by
    rw [mul_sub, hβm, mul_one, hβeq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ c^2+9/4 by positivity)]
  have hK0 : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 1).trans hK
  have habs : ∀ v ∈ Icc a b, |v| ≤ K * X ^ β := by
    intro v hv
    rw [abs_of_nonpos (hab.trans hb)] at ha
    rw [abs_of_nonpos (hv.2.trans hb)]
    exact (neg_le_neg hv.1).trans ha
  have hLen : b - a ≤ K * X ^ β := by
    rw [abs_of_nonpos (hab.trans hb)] at ha
    linarith only [ha,hb]
  have happroxConst : ∀ v ∈ Icc a b, |partialV D φa (u,v)| ≤ M := by
    intro v hv
    refine (hApprox v hv).trans ?_
    change B * (X ^ (-(1 / 2) : ℝ) * |v| ^ (m - 1)) ≤ M
    have hp := Real.rpow_le_rpow (abs_nonneg v) (habs v hv) (by linarith only [hm] : 0 ≤ m - 1)
    rw [Real.mul_rpow hK0 (by positivity : 0 ≤ X^β), ← Real.rpow_mul hX.le] at hp
    calc
      _ ≤ B * (X ^ (-(1 / 2) : ℝ) * (K ^ (m-1) * X ^ (β*(m-1)))) := by gcongr
      _ = B * (K ^ (m-1) * X ^ (-(1 / 2 : ℝ)+β*(m-1))) := by
        rw [Real.rpow_add hX]
        ring
      _ ≤ M := by
        dsimp [M]
        have hpow := Real.rpow_le_rpow_of_exponent_le hK (show m-1 ≤ n-1 by linarith only [hmn])
        have hxpow := Real.rpow_le_one hX.le hu1 hexp
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (mul_le_mul hpow hxpow (by positivity) (by positivity)) hB
  have hmap : MapsTo (fun v : ℝ => (u,v)) (Icc a b) D := hseg
  have hline : ContinuousOn (fun v : ℝ => (u,v)) (Icc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hφ : ContDiffOn ℝ 1 φ D := hSol.2.2.2.2.1.of_le (by norm_num)
  have hFc : ContinuousOn (fun v => partialV D φ (u,v)) (Icc a b) :=
    (contDiffOn_partialV (n := 0) hφ hSol.2.1).continuousOn.comp hline hmap
  have hGc : ContinuousOn (fun v => partialV D (φ - φa) (u,v)) (Icc a b) :=
    (contDiffOn_partialV (n := 0) (hφ.sub hφa) hSol.2.1).continuousOn.comp hline hmap
  have hI := (hFc.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hJ := (hGc.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hpt : ∀ v ∈ Icc a b, partialV D φ (u,v)^2 ≤
      2 * (partialV D (φ - φa) (u,v)^2 + M^2) := by
    intro v hv
    have hdiff := (hφ.differentiableOn (by norm_num) _ (hseg v hv)).hasFDerivWithinAt
    have hdiffa := (hφa.differentiableOn (by norm_num) _ (hseg v hv)).hasFDerivWithinAt
    have hs := (hdiff.sub hdiffa).fderivWithin (hSol.2.1 (u,v) (hseg v hv))
    have heq : partialV D (φ - φa) (u,v) = partialV D φ (u,v) - partialV D φa (u,v) := by
      unfold partialV
      rw [hs]
      rfl
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hsquare := (sq_le_sq₀ (abs_nonneg _) hM).2 (happroxConst v hv)
    rw [sq_abs] at hsquare
    rw [heq]
    nlinarith only [hsquare, sq_nonneg (partialV D φ (u,v) - 2 * partialV D φa (u,v))]
  have hIntegral := intervalIntegral.integral_mono_on hab hI
    ((hJ.add intervalIntegrable_const).const_mul 2) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hJ intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hIntegral
  have hFlux' := hFlux.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hX hu1 hδ) hE)
  change (∫ v in a..b, partialV D (φ - φa) (u,v)^2) ≤ E * X^β at hFlux'
  change (∫ v in a..b, partialV D φ (u,v)^2) ≤
    2 * ((∫ v in a..b, partialV D (φ - φa) (u,v)^2) + (b-a)*M^2) at hIntegral
  have hEnergy : (∫ v in a..b, partialV D φ (u,v)^2) ≤
      (2 * (E + M ^ 2 * K)) * X ^ β := by
    nlinarith only [hIntegral,hFlux',mul_le_mul_of_nonneg_right hLen (sq_nonneg M)]
  have hOsc := incomingScalar_energy_oscillation hSol hab hX hseg hinterior
    (fun v hv => (hrad v hv).1) hru hEnergy
  have hW := incoming_energy_power hX hK0
    (show 0 ≤ 2 * (E + M^2*K) by positivity) hLen hOsc
  have hca : |c| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hc1.le
  have hβsub : β - 1 = 1 - alphaC c := by dsimp [β]; ring
  have H := incoming_asymptotic_from_weighted hX hu1 (sq_nonneg c) hβ1 hca
    (hrad a ⟨le_rfl,hab⟩).1 (hrad b ⟨hab,le_rfl⟩).1 (hrad a ⟨le_rfl,hab⟩).2
    (by positivity) hT hC hradDiff (hβsub.symm ▸ htrace) hW
  rw [hβsub] at H
  exact H

end CriticalCollapse.RrChainC
