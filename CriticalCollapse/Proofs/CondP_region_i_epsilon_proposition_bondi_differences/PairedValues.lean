module

public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_bondi_differences
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_gamma_difference
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.BackgroundRows
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.WeightedSource
public import CriticalCollapse.Proofs.Gt36.BondiInverse
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.BackgroundChart
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData Elem B0 B0x287 GammaCe Ri211 RiEps DoubleNull

set_option autoImplicit false

/-- The value estimates for gamma, gammabar and the null scalar on the two actual Bondi
images. Both inverse chart evaluations are justified on the common
double-null source, with the three predecessor cutoffs taken together. -/
theorem bondi_value_differences_of_skel
    (hC2 : Skel.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv)
    (hExist : Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3)
    (hGamma : Skel.P_region_i_epsilon_proposition_gamma_difference) :
    ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀,
    ∃ U > 0, ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let a := uEps ε
      let D := regionIEps uIn a c Λ ε
      ∀ S : NonCollapsingSolutionData a (vCurveEps c Λ ε a) ε Λ,
      S.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      S.domainEps = D →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData D (phiCenterLog (cEps c ε)) S.OmegaEpsSq S.radiusEps S.phiEps →
      (∀ v, (a, v) ∈ D →
        S.OmegaSq (a, v) = paperLapse n Ωb (a, v) ∧
        S.radius (a, v) = rb (toUV n (a, v)) ∧ S.phi (a, v) = φb (toUV n (a, v))) →
      (∀ v, (a, v) ∈ D →
        let p := (a, v)
        Real.log (Model2.renormLapse D S.OmegaEpsSq S.radiusEps p) -
            Real.log (garfinkleGamma (cEps c ε) p) =
          (1 - ε)^2 *
            (Real.log (Model2.renormLapse S.domain S.OmegaSq S.radius p) -
              Real.log (garfinkleGamma c p))) →
      let γ := Model2.renormLapse S.domain S.OmegaSq S.radius
      let γε := Model2.renormLapse D S.OmegaEpsSq S.radiusEps
      let γbar := Gt36.bondiGammabar S.domain S.radius
      let γbarε := Gt36.bondiGammabar D S.radiusEps
      let chart := Gt36.bondiMap S.radius
      let chartε := Gt36.bondiMap S.radiusEps
      let inv := Function.invFunOn chart S.domain
      let invε := Function.invFunOn chartε D
      let B := chart '' S.domain
      let Bε := chartε '' D
      let f := S.phi ∘ inv
      let fε := S.phiEps ∘ invε
      let N := fun q => BondiConv2.bondiN B (γbar (inv q)) f q
      let Nε := fun q => BondiConv2.bondiN Bε (γbarε (invε q)) fε q
      let loss := η / (10 * (n : ℝ))
      ∀ p ∈ D,
        |γε (invε (chartε p)) - γ (inv (chart p))| ≤
          C * ε * |p.1 / p.2|^(c^2 + loss) ∧
        |γbarε (invε (chartε p)) - γbar (inv (chart p))| ≤
          C * ε * S.radius p * |p.1|^(1 - loss) ∧
        |Nε (chartε p) - (1 - ε) * N (chart p)| ≤
          C * ε * |p.1|^(1 + alphaC c / (2 * c^2) - alphaC c - loss) := by
  intro n hn Λ hΛ
  obtain ⟨ηd, hηd, Hd⟩ := hC2 n hn Λ hΛ
  obtain ⟨ηg, hηg, Hg⟩ := hGamma n hn Λ hΛ
  obtain ⟨Ub, hUb, _, _, HB⟩ := background_radius_margins hn hΛ
  obtain ⟨Us, hUs, hUs1, HS⟩ := epsilonRegion_subset_original hn hΛ
  obtain ⟨Ur, hUr, er, her, _, _, _, HR⟩ := epsilon_radial_source_rows_of_skel hExist n hn Λ hΛ
  refine ⟨min ηd ηg, lt_min hηd hηg, ?_⟩
  intro η hη
  obtain ⟨Ud, hUd, ed, hed, hedcap, Cd, hCd, HD⟩ :=
    Hd η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  obtain ⟨Ug, hUg, eg, heg, _, Cg, hCg, HG⟩ :=
    Hg η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
  let U := min (min Ub Us) (min Ur (min Ud Ug))
  let e := min (1/16 : ℝ) (min er (min ed eg))
  let C := Cg + 2 * Cd
  refine ⟨U, lt_min (lt_min hUb hUs) (lt_min hUr (lt_min hUd hUg)),
    e, lt_min (by norm_num) (lt_min her (lt_min hed heg)),
    (show e ≤ ed by simp [e, min_le_iff]).trans hedcap, C, by dsimp [C]; positivity, ?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hc ε hε c a D S hB hE hcB hcE hMatch hLog
    γ γε γbar γbarε chart chartε inv invε B Bε f fε N Nε loss p hp
  have widenU {A : ℝ} (h : U ≤ A) : uIn ∈ Ico (-A) (0 : ℝ) :=
    ⟨(neg_le_neg h).trans hu.1, hu.2⟩
  have widenE {A : ℝ} (h : e ≤ A) : ε ∈ Ioo (0 : ℝ) (min A (eps1 uIn)) :=
    ⟨hε.1, lt_min (hε.2.trans_le ((min_le_left _ _).trans h)) (hε.2.trans_le (min_le_right _ _))⟩
  have he16 : ε ∈ Ioo (0 : ℝ) (1/16) :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hsub : D ⊆ S.domain :=
    hB.symm ▸ HS uIn (widenU (by simp [U, min_le_iff])) ε he16
  have hpB := hsub hp
  have hBg := HB uIn (widenU (by simp [U, min_le_iff])) S.OmegaSq S.radius S.phi
    (hB ▸ S.solution) (hB ▸ hcB)
  have hEps := HR uIn (widenU (by simp [U, min_le_iff])) V₀ hV₀ Ωb rb φb hsol hc
    ε (widenE (by simp [e, min_le_iff])) S hE hcE (fun v hv => (hMatch v hv).2)
  have hEsol : IsDoubleNullSolution 3 Λ D S.OmegaEpsSq S.radiusEps S.phiEps :=
    hE ▸ S.solutionEps
  have vBg : ∀ q ∈ S.domain, 0 < partialV S.domain S.radius q := by
    rw [hB]
    intro q hq
    exact (by norm_num : (0 : ℝ) < 1/4).trans_le (hBg q hq).1.1
  have vEps : ∀ q ∈ D, 0 < partialV D S.radiusEps q :=
    fun q hq => (by norm_num : (0 : ℝ) < 1/4).trans_le (hEps q hq).1.1
  have hK : 0 ≤ curveCoeffEps c Λ 0 := by
    unfold curveCoeffEps
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hbChart := background_inverse_contDiffOn hK (by positivity : 0 ≤ c^2 + 2)
    (hB ▸ S.solution.2.1) (r := S.radius)
    (hB ▸ S.solution.2.2.2.1.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4))
    (hB ▸ vBg)
  have hChart : InjOn chart S.domain ∧ ContDiffOn ℝ 3 inv B := by
    simpa only [chart, inv, B, hB] using hbChart
  obtain ⟨hi, hinv⟩ := hChart
  obtain ⟨hcompact, hsections⟩ := epsilonRegion_compact_slices uIn a c Λ ε
  have hrE : ContDiffOn ℝ 3 S.radiusEps D := hEsol.2.2.2.1.of_le (by norm_num)
  have hChartε := Gt36.gt36_compact_chart hEsol.2.1 hcompact hsections hrE vEps
  have hiε := hChartε.1.injOn
  change |γε (invε (chartε p)) - γ (inv (chart p))| ≤ _ ∧
    |γbarε (invε (chartε p)) - γbar (inv (chart p))| ≤ _ ∧ _
  rw [show invε (chartε p) = p from hiε.leftInvOn_invFunOn hp,
    show inv (chart p) = p from hi.leftInvOn_invFunOn hpB]
  have hG := HG uIn (widenU (by simp [U, min_le_iff])) V₀ hV₀ Ωb rb φb hsol hc
    ε (widenE (by simp [e, min_le_iff])) S hB hE hcB hcE hMatch hLog p hp 0 (by norm_num)
  have h0 : |γε p - γ p| ≤ Cg * ε * |p.1 / p.2|^(c^2 + loss) := by simpa using hG
  have hCgC : Cg ≤ C := by dsimp [C]; linarith only [hCd]
  have hCdC : 2 * Cd ≤ C := by dsimp [C]; linarith only [hCg]
  obtain ⟨_, hScalarU, _, _, _, _, _, _, _, hdu, _⟩ :=
    HD uIn (widenU (by simp [U, min_le_iff])) V₀ hV₀ Ωb rb φb hsol hc
      ε (widenE (by simp [e, min_le_iff])) S hB hE hcB hcE hMatch hLog p hp
  refine ⟨h0.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCgC hε.1.le) (Real.rpow_nonneg (abs_nonneg _) _)), ?_, ?_⟩
  have hrd := (S.solution.2.2.2.1.differentiableOn (by norm_num)).mono hsub p hp
  have hre := hEsol.2.2.2.1.differentiableOn (by norm_num) p hp
  have hdu_eq : partialU D (radiusDifference S.radius S.radiusEps) p =
      partialU D S.radiusEps p - partialU S.domain S.radius p := by
    unfold radiusDifference
    rw [partialU_sub (hEsol.2.1 p hp) hre hrd,
      Model2.partialU_subset hsub hEsol.2.1 hp
        (S.solution.2.2.2.1.differentiableOn (by norm_num) p hpB)]
  have hbar_eq : γbarε p - γbar p = -2 * partialU D (radiusDifference S.radius S.radiusEps) p := by
    rw [hdu_eq]
    simp only [γbar, γbarε, BondiConv2.bondiGammabarConversion]
    ring
  have hpneg : p.1 < 0 := hp.2.1.trans_lt (uEps_neg hε.1)
  have hpabs : |p.1| ≤ 1 := by
    have hU1 : U ≤ 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (hUs1.trans (by norm_num))
    rw [abs_of_neg hpneg]
    linarith only [hp.1, hu.1, hU1]
  have hloss : 0 ≤ loss := by dsimp [loss]; positivity [hη.1]
  have hpPower : |p.1| ≤ |p.1|^(1-loss) := by
    conv_lhs => rw [← Real.rpow_one |p.1|]
    exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hpneg.ne) hpabs (by linarith)
  have hr0 := (hcB.1 p hpB).1
  have hdu' := hdu.trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hCd.le hε.1.le))
  · rw [hbar_eq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2 * (Cd * ε * (S.radius p * |p.1|)) := mul_le_mul_of_nonneg_left hdu' (by norm_num)
      _ = (2*Cd) * ε * S.radius p * |p.1| := by ring
      _ ≤ C * ε * S.radius p * |p.1|^(1-loss) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCdC hε.1.le) hr0)
          hpPower (abs_nonneg _) (by positivity [hCg, hCd, hε.1, hr0])
  · have hf : ContDiffOn ℝ 3 f B :=
      S.solution.2.2.2.2.1.comp hinv (surjOn_image chart S.domain).mapsTo_invFunOn
    have hfε : ContDiffOn ℝ 3 fε Bε :=
      hEsol.2.2.2.2.1.comp hChartε.2.2.2.2 (surjOn_image chartε D).mapsTo_invFunOn
    have hphi : EqOn (f ∘ chart) S.phi S.domain :=
      fun q hq => congrArg S.phi (hi.leftInvOn_invFunOn hq)
    have hphiε : EqOn (fε ∘ chartε) S.phiEps D :=
      fun q hq => congrArg S.phiEps (hiε.leftInvOn_invFunOn hq)
    have hN : N (chart p) = partialU S.domain S.phi p := by
      have hh := BondiConv2.bondiNConversion_of_inputs S.solution.2.1 hpB
        (S.solution.2.2.2.1.differentiableOn (by norm_num) p hpB)
        (hf.differentiableOn (by norm_num) _ (mem_image_of_mem chart hpB))
        (gammabar := γbar ∘ inv)
        (by
          change γbar (inv (chart p)) = _
          rw [show inv (chart p) = p from hi.leftInvOn_invFunOn hpB]
          exact BondiConv2.bondiGammabarConversion _ _ _)
      exact hh.trans (partialU_congr hphi hpB)
    have hNε : Nε (chartε p) = partialU D S.phiEps p := by
      have hh := BondiConv2.bondiNConversion_of_inputs hEsol.2.1 hp
        (hrE.differentiableOn (by norm_num) p hp)
        (hfε.differentiableOn (by norm_num) _ (mem_image_of_mem chartε hp))
        (gammabar := γbarε ∘ invε)
        (by
          change γbarε (invε (chartε p)) = _
          rw [show invε (chartε p) = p from hiε.leftInvOn_invFunOn hp]
          exact BondiConv2.bondiGammabarConversion _ _ _)
      exact hh.trans (partialU_congr hphiε hp)
    have hd := (S.solution.2.2.2.2.1.differentiableOn (by norm_num)).mono hsub p hp
    have hde := hEsol.2.2.2.2.1.differentiableOn (by norm_num) p hp
    have hEq : partialU D (scalarDifference S.phi S.phiEps ε) p =
        partialU D S.phiEps p - (1-ε)*partialU S.domain S.phi p := by
      unfold scalarDifference
      rw [partialU_sub (hEsol.2.1 p hp) hde (hd.const_mul _),
        GT03.partialU_const_mul (1 - ε) (hEsol.2.1 p hp) hd,
        Model2.partialU_subset hsub hEsol.2.1 hp
          (S.solution.2.2.2.2.1.differentiableOn (by norm_num) p hpB)]
    rw [hN, hNε, ← hEq]
    have hbase := hScalarU.trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hCd.le hε.1.le))
    have hCdC' : Cd ≤ C := by dsimp [C]; linarith only [hCd, hCg]
    exact hbase.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCdC' hε.1.le) (Real.rpow_nonneg (abs_nonneg _) _))

end CriticalCollapse.Cond
