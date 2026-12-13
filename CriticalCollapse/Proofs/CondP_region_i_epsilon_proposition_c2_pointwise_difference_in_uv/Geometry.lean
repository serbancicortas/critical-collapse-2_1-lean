module

public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap
public import CriticalCollapse.Proofs.LocRi191.A3Root

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull NCData Elem GammaCe Ri211

set_option autoImplicit false

private theorem epsilonCurve_eq {c Λ ε s : ℝ} (hc : cEps c ε ≠ 0) :
    vCurveEps c Λ ε s = -(curveCoeffEps c Λ ε * |s|^((cEps c ε)^2+2)) := by
  have hratio : alphaEps c ε/(cEps c ε)^2 = (cEps c ε)^2+1 := by
    unfold alphaEps
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)
  unfold vCurveEps curveCoeffEps
  rw [hratio, show 1 + ((cEps c ε)^2+1) = (cEps c ε)^2+2 by ring]
  ring

private theorem curveCoeff_nonneg (c Λ ε : ℝ) : 0 ≤ curveCoeffEps c Λ ε := by
  unfold curveCoeffEps
  exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- A single incoming cutoff ensures a positive-width centre tube on the
whole closed centre interval for each admissible epsilon. -/
theorem regionIEpsilon_centreTube {c Λ : ℝ} (hc : c ≠ 0) :
    ∃ U ∈ Ioc (0 : ℝ) (1/2),
      ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc (0 : ℝ) (1/2),
      ε < eps1 uIn →
      uIn < uEps ε ∧ uEps ε < 0 ∧ ∃ h > 0,
        ∀ s ∈ Icc uIn (uEps ε), ∀ t ∈ Icc 0 h,
          (s,s+t) ∈ regionIEps uIn (uEps ε) c Λ ε := by
  let K := 4^(-2 : ℝ) * max 1 (|Λ|^(4/c^2))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨U₀, hU₀, H⟩ := LocRi191.improveA3_small_rpow K 1 hK one_pos
  let U := min U₀ (1/2 : ℝ)
  refine ⟨U, ⟨lt_min hU₀ (by norm_num), min_le_right _ _⟩, ?_⟩
  intro uIn hu ε he hcut
  have hu1 : -1 < uIn := by linarith only [hu.1, min_le_right U₀ (1/2 : ℝ)]
  obtain ⟨hIn, ha⟩ := (bn01_between_iff hu.2 hu1 he.1).2 hcut
  have hhalf : (1/2 : ℝ) ≤ 1-ε := by linarith only [he.2]
  have hce : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [hhalf]) hc
  have hd := sq_pos_of_ne_zero hc
  have hde := sq_pos_of_ne_zero hce
  have hratio : 1/(cEps c ε)^2 ≤ 4/c^2 := by
    apply (div_le_div_iff₀ hde hd).2
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hhalf 2
    unfold cEps
    rw [mul_pow]
    norm_num at hpow
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpow) hd.le]
  have hz : zEps c ε ≤ -2 := by
    unfold zEps
    exact sub_le_self _ (by positivity)
  have hKε : curveCoeffEps c Λ ε ≤ K := by
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hz) (by
      by_cases hL : 1 ≤ |Λ|
      · exact (Real.rpow_le_rpow_of_exponent_le hL hratio).trans (le_max_right _ _)
      · exact (Real.rpow_le_one (abs_nonneg _) (le_of_not_ge hL) (by positivity)).trans
          (le_max_left _ _)) (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
  refine ⟨hIn, ha, -(uEps ε)/2, by linarith only [ha], ?_⟩
  intro s hs t ht
  have hs0 := hs.2.trans_lt ha
  have hsU : |s| ≤ U := by rw [abs_of_neg hs0]; linarith only [hs.1, hu.1]
  have hs1 : |s| ≤ 1 := hsU.trans ((min_le_right U₀ (1/2 : ℝ)).trans (by norm_num))
  have hpow : |s|^((cEps c ε)^2+1) ≤ |s| := by
    exact (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hs0.ne) hs1
      (show (1 : ℝ) ≤ (cEps c ε)^2+1 by linarith only [sq_nonneg (cEps c ε)])).trans_eq
      (Real.rpow_one _)
  have hsmall : curveCoeffEps c Λ ε * |s|^((cEps c ε)^2+1) ≤ 1/2 := by
    have Hs := H |s| ⟨abs_nonneg _, hsU.trans (min_le_left _ _)⟩
    rw [Real.rpow_one] at Hs
    exact (mul_le_mul hKε hpow (Real.rpow_nonneg (abs_nonneg _) _) hK).trans Hs
  have hm := mul_le_mul_of_nonneg_right hsmall (abs_nonneg s)
  refine ⟨hs.1, hs.2, le_add_of_nonneg_right ht.1, ?_⟩
  change s+t ≤ vCurveEps c Λ ε s
  rw [epsilonCurve_eq hce, show (cEps c ε)^2+2 = ((cEps c ε)^2+1)+1 by ring,
    Real.rpow_add (abs_pos.mpr hs0.ne), Real.rpow_one, ← mul_assoc]
  rw [abs_of_neg hs0] at hm ⊢
  linarith only [hm, hs.2, ht.2]

/-- The background outgoing radius derivative is at least one half on
the original Region I strip. -/
theorem regionIEpsilon_backgroundRadiusV {c Λ uIn : ℝ} {O r f : ℝ × ℝ → ℝ}
    {g : ℝ → ℝ}
    (hΛ : Λ < 0) :
    let B := regionK (c^2) (curveCoeffEps c Λ 0) uIn
    IsDoubleNullSolution 3 Λ B O r f →
    HasCenterData B g O r f →
    ∀ p ∈ B, 1/2 ≤ partialV B r p := by
  intro B hs hd p hp
  have hK : 0 < curveCoeffEps c Λ 0 := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have htri := riaEs_region_triangle (sq_nonneg c) hK hp
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (t,p.2) ∈ B :=
    htri ⟨ht.1,ht.2,le_rfl⟩
  have hs₂ : IsDoubleNullSolution 2 Λ B O r f :=
    ⟨le_rfl, hs.2.1, hs.2.2.1.of_le (by norm_num), hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num), hs.2.2.2.2.2⟩
  exact LocRi191.improveA3_partialV_lower hs₂ hΛ.le hp.2.2.1 hseg
    (fun t ht => (hd.1 _ (hseg t ht)).1)
    (hd.2 _ (hseg _ ⟨hp.2.2.1,le_rfl⟩) rfl).1

/-- The outgoing radius derivative of the epsilon solution is at least
one half by its centre and cone data and the sign of the radius equation. -/
theorem regionIEpsilon_perturbedRadiusV {c Λ ε uIn : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (hc : cEps c ε ≠ 0)
    (S : NonCollapsingSolutionData (uEps ε) (vCurveEps c Λ ε (uEps ε)) ε Λ)
    (hSE : S.domainEps = regionIEps uIn (uEps ε) c Λ ε)
    (hdatE : HasCenterData S.domainEps (phiCenterLog (cEps c ε)) S.OmegaEpsSq S.radiusEps S.phiEps)
    (hCone : ∀ v ∈ Icc (uEps ε) (vCurveEps c Λ ε (uEps ε)),
      1/2 ≤ partialV S.domain S.radius (uEps ε,v)) :
    ∀ p ∈ S.domainEps, 1/2 ≤ partialV S.domainEps S.radiusEps p := by
  let a := uEps ε
  let D := S.domainEps
  intro p hp
  have hp' : p ∈ regionIEps uIn a c Λ ε := hSE ▸ hp
  let b := min p.2 a
  have hb : p.1 ≤ b := le_min hp'.2.2.1 hp'.2.1
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 b) : (t,p.2) ∈ D := by
    change (t,p.2) ∈ S.domainEps
    rw [hSE]
    have hta := ht.2.trans (min_le_right p.2 a)
    have ht0 := hta.trans_lt (uEps_neg he)
    have hp0 := hp'.2.1.trans_lt (uEps_neg he)
    refine ⟨hp'.1.trans ht.1, hta, ht.2.trans (min_le_left _ _), hp'.2.2.2.trans ?_⟩
    change vCurveEps c Λ ε p.1 ≤ vCurveEps c Λ ε t
    rw [epsilonCurve_eq hc, epsilonCurve_eq hc]
    have habs : |t| ≤ |p.1| := by
      rw [abs_of_neg ht0, abs_of_neg hp0]
      exact neg_le_neg ht.1
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) habs (by positivity)) (curveCoeff_nonneg c Λ ε))
  have hbV : 1/2 ≤ partialV D S.radiusEps (b,p.2) := by
    rcases le_or_gt p.2 a with hv | hv
    · have hb' : b = p.2 := min_eq_left hv
      rw [hb']
      exact (hdatE.2 _ (hb' ▸ hseg b ⟨hb,le_rfl⟩) rfl).1.ge
    · have hb' : b = a := min_eq_right hv.le
      have hcurve : p.2 ≤ vCurveEps c Λ ε a := by
        have H : (a,p.2) ∈ S.domainEps := hb' ▸ hseg b ⟨hb,le_rfl⟩
        have H' : (a,p.2) ∈ regionIEps uIn a c Λ ε := hSE ▸ H
        exact H'.2.2.2
      have hmem : p.2 ∈ Icc a (vCurveEps c Λ ε a) := ⟨hv.le, hcurve⟩
      change 1/2 ≤ partialV S.domainEps S.radiusEps (b,p.2)
      rw [hb', S.dRadius_eq hmem]
      exact hCone _ hmem
  have hR : ContDiffOn ℝ 2 (partialV D S.radiusEps) D :=
    contDiffOn_partialV (S.solutionEps.2.2.2.1.of_le (by norm_num)) S.solutionEps.2.1
  let F := fun t => partialU D (partialV D S.radiusEps) (t,p.2)
  have hF : ContinuousOn F (Icc p.1 b) :=
    (contDiffOn_partialU (n := 1) hR S.solutionEps.2.1).continuousOn.comp (by fun_prop) hseg
  have hle : (∫ t in p.1..b, F t) ≤ ∫ _t in p.1..b, (0 : ℝ) := by
    apply intervalIntegral.integral_mono_on hb
      (hF.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hb) intervalIntegrable_const
    intro t ht
    have hq := hseg t ht
    have H := (S.solutionEps.2.2.2.2.2.2 (t,p.2) hq).2.1
    have hsign := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hΛ.le (S.solutionEps.2.2.2.2.2.1 _ hq).le)
      (hdatE.1 _ hq).1
    dsimp only [F]
    linarith only [H, hsign]
  have hFTC := Energy2.integral_partialU_segment S.solutionEps.2.1
    (hR.of_le (by norm_num)) (a := p.1) (b := b) (V := p.2)
    (by simpa only [uIcc_of_le hb] using hseg)
  change (∫ t in p.1..b, F t) = _ at hFTC
  rw [hFTC, intervalIntegral.integral_zero] at hle
  have hpEq : (p.1,p.2) = p := Prod.eta _
  rw [hpEq] at hle
  linarith only [hle, hbV]

end CriticalCollapse.Cond
