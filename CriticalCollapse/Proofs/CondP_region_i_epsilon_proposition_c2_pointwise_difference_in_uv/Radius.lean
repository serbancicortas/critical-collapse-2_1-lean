module

public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap
public import CriticalCollapse.Proofs.LocRi191.A3Root
public import CriticalCollapse.Proofs.LocRi191.PowerIntegral
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_c2_pointwise_difference_in_uv.Centre
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_c2_pointwise_difference_in_uv.Geometry

@[expose] public section
namespace CriticalCollapse.Cond

open Set NCData Elem B0 B0x287 GammaCe Ri211 RiEps DoubleNull
open scoped Function

set_option autoImplicit false

/-- On the small initial cones the perturbed region fits inside the original
background region, with the same coefficient as in the audited statement. -/
theorem regionIEpsilon_subset_original {c Λ : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) (1/2),
      regionIEps uIn (uEps ε) c Λ ε ⊆ regionK (c^2) (curveCoeffEps c Λ 0) uIn := by
  let d := c^2
  let A := Real.log |Λ| - Real.log 4 / 2
  let U := Real.exp (- (4 * |A| / d^2))
  have hd : 0 < d := sq_pos_of_ne_zero hc
  have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
  refine ⟨U, Real.exp_pos _, ?_⟩
  intro uIn hIn ε hε p hp
  let de := (cEps c ε)^2
  have hde : d/4 ≤ de ∧ de ≤ d := by
    dsimp only [de, d, cEps]
    rw [mul_pow]
    have hlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2)
      (show 1/2 ≤ 1-ε by linarith [hε.2]) 2
    have hhi := pow_le_pow_left₀ (show 0 ≤ 1-ε by linarith [hε.2])
      (show 1-ε ≤ 1 by linarith [hε.1]) 2
    norm_num at hlo
    rw [one_pow] at hhi
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hlo (sq_nonneg c)]
    · linarith only [mul_le_mul_of_nonneg_right hhi (sq_nonneg c)]
  have hdePos : 0 < de := by linarith [hde.1]
  have hu : p.1 < 0 := hp.2.1.trans_lt (uEps_neg hε.1)
  have huAbs : 0 < |p.1| := abs_pos.mpr hu.ne
  have huCap : |p.1| ≤ U := by rw [abs_of_neg hu]; linarith [hp.1, hIn.1]
  have hlog : Real.log |p.1| ≤ -(4*|A|/d^2) := by
    exact (Real.log_le_log huAbs huCap).trans_eq (Real.log_exp _)
  have hcoef : Real.log |p.1| - A / (de*d) ≤ 0 := by
    have hdd : 0 < de*d := mul_pos hdePos hd
    have habs : |A| / (de*d) ≤ 4*|A|/d^2 := by
      apply (div_le_div_iff₀ hdd (sq_pos_of_pos hd)).2
      nlinarith only [mul_nonneg (abs_nonneg A) (mul_nonneg hd.le
        (show 0 ≤ 4*de-d by linarith [hde.1]))]
    have hlo := div_le_div_of_nonneg_right (neg_abs_le A) hdd.le
    rw [neg_div] at hlo
    linarith
  have hExponent :
      -2 * Real.log 4 + A / d + Real.log |p.1| * (d + 2) ≤
      -2 * Real.log 4 + A / de + Real.log |p.1| * (de + 2) := by
    have hid : A / d - A / de = -(d-de) * (A / (de*d)) := by
      field_simp
      ring
    linarith only [hid, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hde.2) hcoef]
  have hweight (e : ℝ) (he : 0 < (cEps c e)^2) :
      curveCoeffEps c Λ e * |p.1|^((cEps c e)^2 + 2) =
        Real.exp (-2 * Real.log 4 + A / (cEps c e)^2 +
          Real.log |p.1| * ((cEps c e)^2 + 2)) := by
    unfold curveCoeffEps zEps
    change (4 : ℝ)^(-2 - 1/(2*(cEps c e)^2)) * |Λ|^(1/(cEps c e)^2) *
      |p.1|^((cEps c e)^2 + 2) = _
    rw [Real.rpow_def_of_pos (by norm_num : 0 < (4 : ℝ)), Real.rpow_def_of_pos hΛabs,
      Real.rpow_def_of_pos huAbs, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [A]
    field_simp
    ring
  have hce0 : (cEps c 0)^2 = d := by simp [cEps, d]
  have h0 := hweight 0 (hce0.symm ▸ hd)
  rw [hce0] at h0
  have hpow := (Real.exp_le_exp.mpr hExponent)
  rw [← h0, ← hweight ε hdePos] at hpow
  have hcurve : vCurveEps c Λ ε p.1 =
      -(curveCoeffEps c Λ ε * |p.1|^(de+2)) := by
    have hr : alphaEps c ε/(cEps c ε)^2 = de+1 := by
      change de*(de+1)/de = de+1
      exact mul_div_cancel_left₀ _ hdePos.ne'
    unfold vCurveEps curveCoeffEps
    rw [hr, show 1 + (de+1) = de+2 by ring]
    ring
  exact ⟨hp.1, hu, hp.2.2.1, hp.2.2.2.trans (hcurve.trans_le (neg_le_neg hpow))⟩

private theorem pointwise_of_integrated
    {D : Set (ℝ × ℝ)} {c Λ uIn : ℝ} {O OE r rE f fE : ℝ × ℝ → ℝ}
    {g gE : ℝ → ℝ} {C ε s σ a : ℝ}
    (hΛ : Λ < 0) (hC : 0 < C) (hε : 0 < ε) (hs : 0 ≤ s) (hs1 : s < 1)
    (hsub : D ⊆ regionK (c^2) (curveCoeffEps c Λ 0) uIn)
    (horiz : ∀ p ∈ D, ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ D)
    (hB : IsDoubleNullSolution 3 Λ (regionK (c^2) (curveCoeffEps c Λ 0) uIn) O r f)
    (hE : IsDoubleNullSolution 3 Λ D OE rE fE)
    (hcB : HasCenterData (regionK (c^2) (curveCoeffEps c Λ 0) uIn) g O r f)
    (hcE : HasCenterData D gE OE rE fE)
    (hfirst : ∀ p ∈ D, |partialV D (radiusDifference r rE) p| ≤ C*ε*(r p)^2*|p.1/p.2|^s)
    (p : ℝ × ℝ) (hp : p ∈ D) :
    let df := scalarDifference f fE ε
    df (p.1,p.1) = 0 →
    p.1 ≤ a →
    RrChainB.deltaEnergy D df a p ≤ C*ε^2*r p*|p.1|^(2*σ) →
    |df p| ≤ 2*Real.sqrt C*ε*r p*|p.1|^σ ∧
    |radiusDifference r rE p| ≤ 2*C*ε*(r p)^3*|p.1/p.2|^s ∧
    |radiusDifference r rE p| ≤ (C/(1-s))*ε*(r p)^2*|p.1| := by
  intro df hf0 ha henergy
  let K := C*ε
  have hK : 0 ≤ K := mul_nonneg hC.le hε.le
  let B := regionK (c^2) (curveCoeffEps c Λ 0) uIn
  have hB2 : IsDoubleNullSolution 2 Λ B O r f :=
    ⟨le_rfl, hB.2.1, hB.2.2.1.of_le (by norm_num), hB.2.2.2.1.of_le (by norm_num),
      hB.2.2.2.2.1.of_le (by norm_num), hB.2.2.2.2.2⟩
  have hRvB : ∀ q ∈ B, 1/2 ≤ partialV B r q :=
    regionIEpsilon_backgroundRadiusV hΛ hB hcB
  have hpB := hsub hp
  have huv := hpB.2.2.1
  have hseg := horiz p hp
  have hRv (q : ℝ × ℝ) (hq : q ∈ D) : 1/2 ≤ partialV D r q := by
    rw [Model2.partialV_subset hsub hE.2.1 hq
      (hB2.2.2.2.1.differentiableOn (by norm_num) q (hsub hq))]
    exact hRvB q (hsub hq)
  have hreg : ContDiffOn ℝ 2 r D := (hB2.2.2.2.1.of_le (by norm_num)).mono hsub
  have hr0 : r (p.1,p.1) = 0 :=
    (hcB.1 _ (hsub (hseg p.1 ⟨le_rfl,huv⟩))).2.mpr rfl
  have hgap : p.2-p.1 ≤ 2*r p := by
    let seg := fun t : ℝ => (p.1,t)
    have hcont : ContinuousOn (fun t => partialV D r (seg t)) (Icc p.1 p.2) :=
      (contDiffOn_partialV (n := 1) hreg hE.2.1).continuousOn.comp (by fun_prop) hseg
    have H := intervalIntegral.integral_mono_on huv
      (intervalIntegrable_const (c := (1/2 : ℝ)))
      (hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) huv)
      (fun t ht => hRv _ (hseg t ht))
    have hFTC := Energy2.integral_partialV_segment hE.2.1 (hreg.of_le (by norm_num))
      (a := p.1) (b := p.2) (u := p.1) (by simpa only [uIcc_of_le huv] using hseg)
    rw [intervalIntegral.integral_const, smul_eq_mul, hFTC, hr0, sub_zero] at H
    linarith
  constructor
  · have hfB : ContDiffOn ℝ 2 f B := hB2.2.2.2.2.1.of_le (by norm_num)
    have hfReg : ContDiffOn ℝ 2 df D :=
      (hE.2.2.2.2.1.of_le (by norm_num)).sub
        (contDiffOn_const.mul (hfB.mono hsub))
    have hcont : ContinuousOn (fun t => partialV D df (p.1,t)) (Icc p.1 p.2) :=
      (contDiffOn_partialV (n := 1) hfReg hE.2.1).continuousOn.comp (by fun_prop) hseg
    have hFTC := Energy2.integral_partialV_segment hE.2.1 (hfReg.of_le (by norm_num))
      (a := p.1) (b := p.2) (u := p.1) (by simpa only [uIcc_of_le huv] using hseg)
    rw [hf0, sub_zero] at hFTC
    have hCS := Ri211.interval_schwarz huv (f := fun _ => (1 : ℝ))
      (g := fun t => partialV D df (p.1,t)) continuousOn_const hcont
    simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one, hFTC] at hCS
    have hIncoming : 0 ≤ ∫ t in p.1..min p.2 a, (partialU D df (t,p.2))^2 :=
      intervalIntegral.integral_nonneg (le_min huv ha) (fun _ _ => sq_nonneg _)
    have hFlux : (∫ t in p.1..p.2, (partialV D df (p.1,t))^2) ≤ C*ε^2*r p*|p.1|^(2*σ) := by
      unfold RrChainB.deltaEnergy at henergy
      linarith only [henergy, hIncoming]
    have hr := (hcB.1 _ hpB).1
    have hPower : |p.1|^(2*σ) = (|p.1|^σ)^2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg p.1), mul_comm σ]
    have hGap := mul_le_mul_of_nonneg_right
      (show p.2-p.1 ≤ 4*r p by linarith only [hgap, hr])
      (show 0 ≤ C*ε^2*r p*|p.1|^(2*σ) by positivity)
    have hSquare : (2*Real.sqrt C*ε*r p*|p.1|^σ)^2 = 4*C*ε^2*(r p)^2*|p.1|^(2*σ) := by
      rw [hPower]
      calc
        _ = 4*(Real.sqrt C)^2*ε^2*(r p)^2*(|p.1|^σ)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hC.le]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*Real.sqrt C*ε*r p*|p.1|^σ)).1
    rw [sq_abs, hSquare]
    nlinarith only [hCS, mul_le_mul_of_nonneg_left hFlux (sub_nonneg.mpr huv), hGap]
  have hrMono (t : ℝ) (ht : t ∈ Icc p.1 p.2) : r (p.1,t) ≤ r p := by
    have hseg' (v : ℝ) (hv : v ∈ uIcc t p.2) : (p.1,v) ∈ D := by
      rw [uIcc_of_le ht.2] at hv
      exact hseg v ⟨ht.1.trans hv.1,hv.2⟩
    have hFTC := Energy2.integral_partialV_segment hE.2.1 (hreg.of_le (by norm_num)) hseg'
    have hpos := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ht.2
      (fun v hv => (by linarith only [hRv _ (hseg' v (by simpa only [uIcc_of_le ht.2] using hv))] :
        0 ≤ partialV D r (p.1,v)))
    rw [hFTC] at hpos
    linarith
  have hcoeff : 0 < curveCoeffEps c Λ 0 := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hv : p.2 < 0 := hpB.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hcoeff (Real.rpow_pos_of_pos (abs_pos.mpr hpB.2.1.ne) _)))
  have hweight (t : ℝ) (ht : t ∈ Icc p.1 p.2) :
      |p.1/t|^s ≤ |p.1/p.2|^s := by
    have ht0 := ht.2.trans_lt hv
    rw [abs_div, abs_div, abs_of_neg ht0, abs_of_neg hv]
    exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (neg_pos.mpr ht0).le)
      (div_le_div_of_nonneg_left (abs_nonneg _) (neg_pos.mpr hv) (neg_le_neg ht.2)) hs
  let dr := radiusDifference r rE
  have hdr : ContDiffOn ℝ 2 dr D := (hE.2.2.2.1.of_le (by norm_num)).sub hreg
  have hdr0 : dr (p.1,p.1) = 0 := by
    have h := (hcE.1 _ (hseg p.1 ⟨le_rfl,huv⟩)).2.mpr rfl
    simp [dr, radiusDifference, hr0, h]
  have hcont := ((contDiffOn_partialV (n := 1) hdr hE.2.1).continuousOn.comp
    (by fun_prop : ContinuousOn (fun t : ℝ => (p.1,t)) (Icc p.1 p.2)) hseg).abs
  have hFTC := Energy2.integral_partialV_segment hE.2.1 (hdr.of_le (by norm_num))
    (a := p.1) (b := p.2) (u := p.1) (by simpa only [uIcc_of_le huv] using hseg)
  rw [hdr0, sub_zero] at hFTC
  have H := intervalIntegral.integral_mono_on huv
    (hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) huv)
    (intervalIntegrable_const (c := K*(r p)^2*|p.1/p.2|^s))
    (fun t ht => (hfirst _ (hseg t ht)).trans (by
      have hrpow := pow_le_pow_left₀ (hcB.1 _ (hsub (hseg t ht))).1 (hrMono t ht) 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow hK) (hweight t ht)
        (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)))
  rw [intervalIntegral.integral_const, smul_eq_mul] at H
  have hFTCabs : |dr p| ≤ ∫ t in p.1..p.2, |partialV D dr (p.1,t)| := by
    rw [← hFTC]
    exact intervalIntegral.abs_integral_le_integral_abs huv
  constructor
  · calc
      _ ≤ (p.2-p.1)*(K*(r p)^2*|p.1/p.2|^s) := hFTCabs.trans H
      _ ≤ (2*r p)*(K*(r p)^2*|p.1/p.2|^s) := mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = _ := by dsimp only [K]; ring
  · have hkernel : ContinuousOn (fun t : ℝ => (|p.1|/|t|)^s) (Icc p.1 p.2) :=
      (continuousOn_const.div continuous_abs.continuousOn
        (fun t ht => (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')).rpow_const
        (fun t ht => Or.inl (div_ne_zero (abs_pos.mpr hpB.2.1.ne).ne'
          (abs_pos.mpr (ht.2.trans_lt hv).ne).ne'))
    have hweightIntegral := LocRi191.improveA3_power_integral huv hv hs1
    have hIntegral := intervalIntegral.integral_mono_on huv
      (hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) huv)
      ((continuousOn_const.mul hkernel).intervalIntegrable_of_Icc
        (μ := MeasureTheory.volume) huv)
      (fun t ht => (hfirst _ (hseg t ht)).trans (by
        rw [abs_div]
        have hrpow := pow_le_pow_left₀ (hcB.1 _ (hsub (hseg t ht))).1 (hrMono t ht) 2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hK) (by positivity)))
    change (∫ t in p.1..p.2, |partialV D dr (p.1,t)|) ≤
      ∫ t in p.1..p.2, (K*(r p)^2)*((|p.1|/|t|)^s) at hIntegral
    rw [intervalIntegral.integral_const_mul] at hIntegral
    calc
      _ ≤ K*(r p)^2*(∫ t in p.1..p.2, (|p.1|/|t|)^s) := hFTCabs.trans hIntegral
      _ ≤ K*(r p)^2*(|p.1|/(1-s)) := mul_le_mul_of_nonneg_left hweightIntegral (by positivity)
      _ = _ := by dsimp only [K]; ring

/-- The outgoing radius bound, both radius value weights, and the first scalar
value weight follow from the audited bootstrap and its centre-jet premise. -/
theorem regionIEpsilon_pointwiseValuesAndOutgoingRadius_of_bootstrap
    (hBootstrap : Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap) :
    ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀,
    ∃ U > 0, ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ),
    ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let uE := uEps ε
      let cε := cEps c ε
      let D := regionIEps uIn uE c Λ ε
      ∀ S : NonCollapsingSolutionData uE (vCurveEps c Λ ε uE) ε Λ,
      S.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      S.domainEps = D →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData D (phiCenterLog cε) S.OmegaEpsSq S.radiusEps S.phiEps →
      (∀ v, (uE, v) ∈ D →
        S.OmegaSq (uE, v) = paperLapse n Ωb (uE, v) ∧
        S.radius (uE, v) = rb (toUV n (uE, v)) ∧
        S.phi (uE, v) = φb (toUV n (uE, v))) →
      (∀ v, (uE, v) ∈ D →
        let p := (uE, v)
        Real.log (Model2.renormLapse D S.OmegaEpsSq S.radiusEps p) -
            Real.log (garfinkleGamma cε p) =
          (1 - ε)^2 *
            (Real.log (Model2.renormLapse S.domain S.OmegaSq S.radius p) -
              Real.log (garfinkleGamma c p))) →
      let δφ := scalarDifference S.phi S.phiEps ε
      let δr := radiusDifference S.radius S.radiusEps
      let γ := Model2.renormLapse S.domain S.OmegaSq S.radius
      let γε := Model2.renormLapse D S.OmegaEpsSq S.radiusEps
      let δℓ := logarithmicGammaDifference γ γε ε
      let α := alphaC c
      let e₁ := 1 + α / (2 * c^2) - α
      let loss := η / (10 * (n : ℝ))
      (∀ u, (u, u) ∈ D →
        ∀ f ∈ ({δφ, δr, δℓ} : Set (ℝ × ℝ → ℝ)),
        ∀ i j : ℕ, i + j ≤ 2 →
          ((partialU D)^[i] ((partialV D)^[j] f)) (u, u) = 0) →
      ∀ p ∈ D,
        |δφ p| ≤ C*ε*S.radius p*|p.1|^(e₁-loss) ∧
        |δr p| ≤ C*ε*min ((S.radius p)^3*|p.1/p.2|^(c^2+loss)) ((S.radius p)^2*|p.1|) ∧
        |partialV D δr p| ≤ C*ε*(S.radius p)^2*|p.1/p.2|^(c^2+loss) := by
  intro n hn Λ hΛ
  have hc := (b0Par_c_pos n hn).ne'
  obtain ⟨Ugeom, hUgeom, hGeom⟩ := regionIEpsilon_subset_original hc hΛ
  obtain ⟨η₀, hη₀, H⟩ := hBootstrap n hn Λ hΛ
  refine ⟨min η₀ 1, lt_min hη₀ (by norm_num), ?_⟩
  intro η hη
  obtain ⟨Uboot, hUboot, eboot, heboot, hcap, C, hC, Hboot⟩ :=
    H η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  let U := min (min Ugeom Uboot) 1
  let e := min eboot (1/2 : ℝ)
  let C' := 2*(C+Real.sqrt C) + 4*(n : ℝ)*C
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨U, lt_min (lt_min hUgeom hUboot) (by norm_num),
    e, lt_min heboot (by norm_num), (min_le_left _ _).trans hcap, C', hC', ?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hcenter ε hε c uE cε D S hDB hDE hcB hcE
    hTrace hLog δφ δr γ γε δℓ α e₁ loss hJets p hp
  have liftU {V : ℝ} (h : U ≤ V) : uIn ∈ Ico (-V) (0 : ℝ) :=
    ⟨(neg_le_neg h).trans hu.1, hu.2⟩
  have heB : ε ∈ Ioo (0 : ℝ) (min eboot (eps1 uIn)) :=
    ⟨hε.1, lt_min (hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (hε.2.trans_le (min_le_right _ _))⟩
  have heHalf : ε ∈ Ioc (0 : ℝ) (1/2) :=
    ⟨hε.1, hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hsub : D ⊆ regionK (c^2) (curveCoeffEps c Λ 0) uIn :=
    hGeom uIn (liftU ((min_le_left _ _).trans (min_le_left _ _))) ε heHalf
  have horiz (q : ℝ × ℝ) (hq : q ∈ D) (t : ℝ) (ht : t ∈ Icc q.1 q.2) : (q.1,t) ∈ D :=
    ⟨hq.1, hq.2.1, ht.1, ht.2.trans hq.2.2.2⟩
  have hRows := Hboot uIn (liftU ((min_le_left _ _).trans (min_le_right _ _)))
    V₀ hV₀ Ωb rb φb hsol hcenter ε heB S hDB hDE hcB hcE hTrace hLog hJets
  have hsolB := hDB ▸ S.solution
  have hsolE := hDE ▸ S.solutionEps
  have hdatB := hDB ▸ hcB
  have hdiag := horiz p hp p.1 ⟨le_rfl,hp.2.2.1⟩
  have hz : δφ (p.1,p.1) = 0 := by
    simpa using hJets p.1 hdiag δφ (by simp) 0 0 (by decide)
  have hloss : 0 ≤ loss := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact div_nonneg hη.1.le (by positivity)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmargin : 1/(4*(n : ℝ)) ≤ 1-(c^2+loss) := by
    have hη1 : η ≤ 1 := hη.2.trans (min_le_right _ _)
    have hcSq : c^2 = 1-1/(2*(n : ℝ)) := b0Par_c_sq n hn
    rw [hcSq]
    dsimp only [loss]
    field_simp
    linarith only [hη1]
  have hs1 : c^2+loss < 1 := by linarith only [hmargin,
    (show 0 < 1/(4*(n : ℝ)) by positivity)]
  have hPow : 2 - α + α*((1-c^2)/c^2) - loss = 2*(e₁-loss/2) := by
    dsimp only [e₁]
    have hc' : c ≠ 0 := hc
    field_simp [hc']
    ring
  have henergy := (hRows p hp).1
  change RrChainB.deltaEnergy D δφ uE p ≤
    C*ε^2*S.radius p*|p.1|^(2-α+α*((1-c^2)/c^2)-loss) at henergy
  rw [hPow] at henergy
  have hRV (q : ℝ × ℝ) (hq : q ∈ D) :
      |partialV D δr q| ≤ C*ε*(S.radius q)^2*|q.1/q.2|^(c^2+loss) := (hRows q hq).2.2
  obtain ⟨hφ, hr, hr'⟩ := pointwise_of_integrated hΛ hC hε.1
    (add_nonneg (sq_nonneg c) hloss) hs1 hsub horiz hsolB hsolE hdatB hcE hRV p hp
    hz hp.2.1 henergy
  have hu0 : p.1 < 0 := (hsub hp).2.1
  have huAbs : |p.1| ≤ 1 := by
    rw [abs_of_neg hu0]
    linarith only [hp.1, (liftU (min_le_right _ _)).1]
  have hpR := (hdatB.1 p (hsub hp)).1
  have hε0 := hε.1.le
  have hφ' := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu0.ne) huAbs
    (show e₁-loss ≤ e₁-loss/2 by linarith only [hloss])
  have hnC : 0 ≤ 4*(n : ℝ)*C := by positivity
  have hCr : 2*C ≤ C' := by dsimp [C']; linarith [Real.sqrt_nonneg C]
  have hCr' : C/(1-(c^2+loss)) ≤ C' := by
    calc
      _ ≤ C/(1/(4*(n : ℝ))) := div_le_div_of_nonneg_left hC.le (by positivity) hmargin
      _ = 4*(n : ℝ)*C := by rw [div_div_eq_mul_div, div_one]; ring
      _ ≤ C' := le_add_of_nonneg_left (by positivity)
  refine ⟨hφ.trans ?_, ?_, (hRV p hp).trans ?_⟩
  · have hCφ : 2*Real.sqrt C ≤ C' := by dsimp [C']; linarith
    gcongr
  · rw [mul_min_of_nonneg _ _ (mul_nonneg hC'.le hε0)]
    refine le_min (hr.trans ?_) (hr'.trans ?_)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCr hε0) (by positivity))
        (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCr' hε0) (sq_nonneg _))
        (abs_nonneg _)
  · have hCC' : C ≤ C' := by linarith only [hC, hCr]
    gcongr

private theorem nullJets_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g D) (i j : ℕ) :
    EqOn ((partialU D)^[i] ((partialV D)^[j] f))
      ((partialU D)^[i] ((partialV D)^[j] g)) D := by
  have hV : EqOn ((partialV D)^[j] f) ((partialV D)^[j] g) D := by
    induction j with
    | zero => exact h
    | succ j ih =>
      intro p hp
      simp only [Function.iterate_succ_apply']
      exact partialV_congr ih hp
  induction i with
  | zero => exact hV
  | succ i ih =>
    intro p hp
    simp only [Function.iterate_succ_apply']
    exact partialU_congr ih hp

/-- The centre jets on the common strip, with the background gamma
renormalized on its original domain. -/
theorem regionIEpsilon_centreJetsOnRegion
    {c Λ ε uIn : ℝ}
    (S : NonCollapsingSolutionData (uEps ε) (vCurveEps c Λ ε (uEps ε)) ε Λ)
    (hΛ : Λ < 0) (hε : 0 < ε) (hcε : cEps c ε ≠ 0)
    (hDB : S.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn)
    (hdB : HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi) :
    let D := regionIEps uIn (uEps ε) c Λ ε
    S.domainEps = D →
    HasCenterData D (phiCenterLog (cEps c ε)) S.OmegaEpsSq S.radiusEps S.phiEps →
    D ⊆ S.domain →
    uIn < uEps ε → uEps ε < 0 → ∀ h > 0,
    (∀ s ∈ Icc uIn (uEps ε), ∀ t ∈ Icc 0 h, (s,s+t) ∈ D) →
    let δφ := scalarDifference S.phi S.phiEps ε
    let δr := radiusDifference S.radius S.radiusEps
    let δℓ := logarithmicGammaDifference
      (Model2.renormLapse S.domain S.OmegaSq S.radius)
      (Model2.renormLapse D S.OmegaEpsSq S.radiusEps) ε
    ∀ s, (s,s) ∈ D → ∀ f ∈ ({δφ, δr, δℓ} : Set (ℝ × ℝ → ℝ)),
      ∀ i j : ℕ, i+j ≤ 2 → ((partialU D)^[i] ((partialV D)^[j] f)) (s,s) = 0 := by
  intro D hDE hdE hsub hIn huE h hh htube δφ δr δℓ
  have hsE : IsDoubleNullSolution 3 Λ D S.OmegaEpsSq S.radiusEps S.phiEps :=
    hDE ▸ S.solutionEps
  have hsD := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have hsB₂ : IsDoubleNullSolution 2 Λ S.domain S.OmegaSq S.radius S.phi :=
    ⟨le_rfl, S.solution.2.1, S.solution.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.1.of_le (by norm_num), S.solution.2.2.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.2.2⟩
  have hdD := LocRi191.hasCenterData_restrict hsB₂ hdB hsub hsE.2.1
  have hRvB : ∀ q ∈ S.domain, 1/2 ≤ partialV S.domain S.radius q :=
    hDB.symm ▸ regionIEpsilon_backgroundRadiusV hΛ (hDB ▸ S.solution) (hDB ▸ hdB)
  have hRadiusV : EqOn (partialV D S.radius) (partialV S.domain S.radius) D :=
    fun q hq => Model2.partialV_subset hsub hsE.2.1 hq
      (S.solution.2.2.2.1.differentiableOn (by norm_num) q (hsub hq))
  have hRv : ∀ q ∈ D, 0 < partialV D S.radius q := by
    intro q hq
    rw [hRadiusV hq]
    exact (by norm_num : (0 : ℝ) < 1/2).trans_le (hRvB q (hsub hq))
  have hRvE : ∀ q ∈ D, 0 < partialV D S.radiusEps q := by
    intro q hq
    have H := regionIEpsilon_perturbedRadiusV hΛ hε hcε S hDE (hDE.symm ▸ hdE)
      (fun t ht => hRvB _ (S.cone t ht)) q (hDE.symm ▸ hq)
    rw [hDE] at H
    exact (by norm_num : (0 : ℝ) < 1/2).trans_le H
  let δℓD := logarithmicGammaDifference
    (Model2.renormLapse D S.OmegaSq S.radius)
    (Model2.renormLapse D S.OmegaEpsSq S.radiusEps) ε
  have hLogEq : EqOn δℓ δℓD D := by
    intro q hq
    simp only [δℓ, δℓD, logarithmicGammaDifference, Model2.renormLapse, hRadiusV hq]
  intro s hs f hf i j hij
  obtain ⟨hfφ, hfr, hfℓ⟩ := regionIEpsilon_centreDifferenceJets hsD hsE hdD hdE hIn huE hh
    htube hRv hRvE s ⟨hs.1, hs.2.1⟩ i j hij
  simp only [mem_insert_iff, mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl
  · exact hfφ
  · exact hfr
  · exact (nullJets_congr hLogEq i j hs).trans hfℓ

/-- Scalar value in the energy weight, both radius value weights, and the
outgoing radius derivative under the audited bootstrap hypothesis. The
centre-jet input of the bootstrap follows from the solution and centre data. -/
theorem regionIEpsilon_pointwiseValuesAndOutgoingRadius_of_skel
    (hBootstrap : Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap) :
    ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀,
    ∃ U > 0, ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ),
    ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let uE := uEps ε
      let cε := cEps c ε
      let D := regionIEps uIn uE c Λ ε
      ∀ S : NonCollapsingSolutionData uE (vCurveEps c Λ ε uE) ε Λ,
      S.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      S.domainEps = D →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData D (phiCenterLog cε) S.OmegaEpsSq S.radiusEps S.phiEps →
      (∀ v, (uE, v) ∈ D →
        S.OmegaSq (uE, v) = paperLapse n Ωb (uE, v) ∧
        S.radius (uE, v) = rb (toUV n (uE, v)) ∧
        S.phi (uE, v) = φb (toUV n (uE, v))) →
      (∀ v, (uE, v) ∈ D →
        let p := (uE, v)
        Real.log (Model2.renormLapse D S.OmegaEpsSq S.radiusEps p) -
            Real.log (garfinkleGamma cε p) =
          (1 - ε)^2 *
            (Real.log (Model2.renormLapse S.domain S.OmegaSq S.radius p) -
              Real.log (garfinkleGamma c p))) →
      let δφ := scalarDifference S.phi S.phiEps ε
      let δr := radiusDifference S.radius S.radiusEps
      let α := alphaC c
      let e₁ := 1 + α / (2 * c^2) - α
      let loss := η / (10 * (n : ℝ))
      ∀ p ∈ D,
        |δφ p| ≤ C*ε*S.radius p*|p.1|^(e₁-loss) ∧
        |δr p| ≤ C*ε*min ((S.radius p)^3*|p.1/p.2|^(c^2+loss)) ((S.radius p)^2*|p.1|) ∧
        |partialV D δr p| ≤ C*ε*(S.radius p)^2*|p.1/p.2|^(c^2+loss) := by
  intro n hn Λ hΛ
  have hc := (b0Par_c_pos n hn).ne'
  obtain ⟨Ugeom, hUgeom, hGeom⟩ := regionIEpsilon_subset_original hc hΛ
  obtain ⟨Ujet, hUjet, hTube⟩ := regionIEpsilon_centreTube (Λ := Λ) hc
  obtain ⟨η₀, hη₀, H⟩ := regionIEpsilon_pointwiseValuesAndOutgoingRadius_of_bootstrap
    hBootstrap n hn Λ hΛ
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη
  obtain ⟨Uval, hUval, eval, heval, hcap, C, hC, Hval⟩ := H η hη
  let U := min Uval (min Ugeom Ujet)
  let e := min eval (1/2 : ℝ)
  refine ⟨U, lt_min hUval (lt_min hUgeom hUjet.1), e, lt_min heval (by norm_num),
    (min_le_left _ _).trans hcap, C, hC, ?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hcenter ε hε c uE cε D S hDB hDE hdB hdE
    hTrace hLog δφ δr α e₁ loss p hp
  have liftU {V : ℝ} (h : U ≤ V) : uIn ∈ Ico (-V) 0 :=
    ⟨(neg_le_neg h).trans hu.1, hu.2⟩
  have heval' : ε ∈ Ioo (0 : ℝ) (min eval (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have heHalf : ε ∈ Ioc (0 : ℝ) (1/2) :=
    ⟨hε.1, hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hsub : D ⊆ S.domain := hDB.symm ▸
    hGeom uIn (liftU ((min_le_right _ _).trans (min_le_left _ _))) ε heHalf
  obtain ⟨hIn, huE, h, hh, htube⟩ :=
    hTube uIn (liftU ((min_le_right _ _).trans (min_le_right _ _))) ε heHalf
      (hε.2.trans_le (min_le_right _ _))
  have hcε : cEps c ε ≠ 0 :=
    mul_ne_zero (by linarith only [heHalf.2]) hc
  have hJets := regionIEpsilon_centreJetsOnRegion S hΛ hε.1 hcε hDB hdB
    hDE hdE hsub hIn huE h hh htube
  exact Hval uIn (liftU (min_le_left _ _)) V₀ hV₀ Ωb rb φb hsol hcenter ε heval' S hDB hDE
    hdB hdE hTrace hLog hJets p hp

end CriticalCollapse.Cond
