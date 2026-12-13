module

public import CriticalCollapse.Proofs.CondO2_D2.Assembly
public import CriticalCollapse.Proofs.CondO2_D2.Background
public import CriticalCollapse.Proofs.CondO2_D2.Boundary
public import CriticalCollapse.Proofs.CondO2_D2.Chart
public import CriticalCollapse.Proofs.CondO2_D2.PhysicalRows
public import CriticalCollapse.Proofs.CondO2_D2.Source

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set B0 B0x287 Elem Geom NCData O2Chain Rrx294 MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The first-strip estimates of RR-O2 §8 with the incoming derivative taken
on the closed characteristic. The bootstrap estimates are used along that
characteristic and at its matching endpoint. -/
theorem firstStripD2Estimates (hBTheta : Skel.BTHETA) :
  ∀ (n : ℕ), 4 ≤ n →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ (Λ : ℝ), Λ < 0 →
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ B > 0,
    ∃ C > 0, ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let cε := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let T := EpsChainB.firstStripV n c Λ uIn ε
      let DB := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
        S ⊆ D → IsDoubleNullSolution 3 Λ D Ωε rε φε →
      ∀ S' : Set (ℝ × ℝ), IsBPast S S' →
      let γ := Model2.renormLapse DB Ω r
      let γε := Model2.renormLapse D Ωε rε
      let V := fun p : ℝ × ℝ => |b0Vchart n p.2|
      let dv := chartVPartial (n : ℝ) (c^2) DB
      let dvε := chartVPartial (RrChainC.firstStripIndex c ε) (cε^2) D
      let ℓ := fun x : ℝ => 1 + Real.log (1 / x)
      let X := fun x : ℝ => x^(c^2 + 2)
      let Y := fun p => (V p)^(2 * (n : ℝ) - 1)
      let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
      let R := rε ∘ inv
      let Φ := φε ∘ inv
      let scaled := fun z => (1 - ε) * φb z
      let P := differenceV T n ε Φ scaled
      let Q := differenceU T Φ scaled
      let δm := fun p => Real.log (dvε rε p) - Real.log (dv r p)
      let uc := uCurve cε Λ
      let Θ := bondiRadial DB r (bondiRadial DB r φ)
      let Θε := bondiRadial D rε (bondiRadial D rε φε)
      let Ψ := fun p => Θε p - (1 - ε) * Θ p
      let kernel := fun (p : ℝ × ℝ) (t : ℝ) =>
        Real.sqrt (rε (t, p.2) / rε p) * (partialV D rε (t, p.2) / partialV D rε p)^2
      ∀ p ∈ S',
        let b := uc p.2
        let x := |p.1|
        (∀ t ∈ Icc p.1 b,
          let p := (t, p.2)
          let x := |t|
          let b := |uc p.2|
          let RII := (X x)^(-2 : ℝ) * b^(-(1/2 : ℝ)) * (V p)^((n : ℝ) - 1) *
            (x^(c^2 + 1) + x^(-(1/2 : ℝ)) * (V p)^((n : ℝ) - 1))
          x / B ≤ r p ∧ r p ≤ B * x ∧ x / B ≤ rε p ∧ rε p ≤ B * x ∧
          partialU D rε p ≤ 0 ∧ |partialU DB r p| ≤ B ∧
          0 < dv r p ∧ 0 < dvε rε p ∧
          (X x + Y p) / B ≤ dv r p ∧
          0 < γ p ∧ γ p ≤ B * x^(c^2) / (X x + Y p) ∧
          |partialU DB φ p| ≤ B * x^(-1 : ℝ) ∧
          |dv φ p| ≤ B * ((V p)^((n : ℝ) - 1) * x^(-(1/2 : ℝ)) + x^(c^2 + 1)) ∧
          |Θ p| ≤ B * (x^(-2 : ℝ) + x^(-(1/2 : ℝ)) * |p.2|^(-(3/2 : ℝ)) *
            min 1 ((Y p / X x)^2) + (if Y p < X x then RII else 0)) ∧
          |Real.log (γε p / γ p)| ≤ B * ε * ℓ x ∧
          |δm p| ≤ B * ε * ℓ x) →
        (∀ t ∈ Icc p.1 b,
          let z := toUV n (t, p.2)
          let x := |t|
          |R z - rb z| ≤ B * θ⁻¹ * ε * x^(c^2 + 2 - θ) ∧
          |differenceU T R rb z| ≤ B * θ⁻¹ * ε * x^(2 - θ) ∧
          |Q z| ≤ B * θ⁻¹^2 * ε * x^((c^2 - 1) / 2 - 2 * θ) ∧
          |P z| ≤ B * θ⁻¹^2 * ε *
            (x^(c^2 + 1 - 2 * θ) + ℓ |z.2| * |z.2|^((n : ℝ) - 1) * x^(-(1/2 : ℝ)))) →
        let Yv := Y p
        (|Ψ (b, p.2)| ≤ B * ε * |b|^(-(c^4 + 5*c^2/2 + 3/2 + 4*(c^2+1)*θ)) ∧
          partialV D rε (b, p.2) / partialV D rε p ≤ B * Yv / (X x + Yv) ∧
          (∀ t ∈ Icc p.1 b,
            let z := (t, p.2)
            let s := |t|
            (partialV D rε z / partialV D rε p)^2 * |Λ| * γ z * r z ≤
              B * (X s + Yv) * X s / ((X x + Yv)^2 * s) ∧
            kernel p t ≤ B * Real.sqrt (s / x) * ((X s + Yv) / (X x + Yv))^2)) →
        let K := kernel p
        let Pe := bondiSecondCoefficient Λ D Ωε rε
        let Pb := bondiSecondCoefficient Λ DB Ω r
        let F := fun z => bondiSecondSource Λ D Ωε rε φε z -
          (1 - ε) * bondiSecondSource Λ DB Ω r φ z
        let A := fun z => (1 - ε) * Λ * γ z * r z *
          (γε z / γ z - 1) * Θ z
        let M := fun z =>
          partialU D rε z / (2 * rε z) - partialU DB r z / (2 * r z)
        let G := fun z => (1 - ε) * (M z + Λ * γε z * (rε z - r z)) * Θ z
        let eV := 4 * (n : ℝ) - 2 -
          (c^4 + 5*c^2/2 + 1 + 4*(c^2+1)*θ) / (2 - α)
        HasDerivWithinAt (fun t => Ψ (t, p.2))
          (-Pe p * Ψ p + F p - (1 - ε) * (Pe p - Pb p) * Θ p) (Icc p.1 b) p.1 ∧
        (∀ t ∈ Icc p.1 b, K t = Real.exp (∫ s in p.1..t, Pe (s, p.2)) ∧ K t ∈ Icc 0 1) ∧
        Ψ p = K b * Ψ (b, p.2) -
          (∫ t in p.1..b, K t * (F (t, p.2) - A (t, p.2) - G (t, p.2))) ∧
        (29 / 10 : ℝ) ≤ eV ∧
        K b * |Ψ (b, p.2)| ≤ C * ε * V p * x^(-10 : ℝ) ∧
        (∫ t in p.1..b, K t * |A (t, p.2)|) ≤
          C * ε * (ℓ x * x^(-2 : ℝ) + V p * x^(-9 : ℝ)) ∧
        (∫ t in p.1..b, K t * (|F (t, p.2)| + |M (t, p.2)| * |Θ (t, p.2)|)) ≤
          C * ε * (x^(-2 - η) + V p * x^(-9 : ℝ)) ∧
        |Ψ p| ≤ C * ε * (x^(-2 - η) + V p * x^(-10 : ℝ)) := by
  intro n hn c α
  have hc : c^2 = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := o2J2_positiveGap n hn c hc
  have hα : α = c^2 * (c^2 + 1) := rfl
  refine ⟨(2 - α) / 40, by rw [hα]; linarith only [hq.2.2], le_rfl, ?_⟩
  intro Λ hΛ η hη θ B hB
  have hη' : η ∈ Ioc 0 ((2 - c^2 * (c^2 + 1)) / 40) := hη
  have hη1 : η ≤ 1 / 16 := by
    have hnon : 0 ≤ c^2 * (c^2 + 1) := by positivity
    linarith only [hη'.2, hnon]
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  have hθη : 2 * θ ≤ η := by
    dsimp only [θ]
    have h := div_le_div_of_nonneg_left hη.1.le (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ 40 * n by linarith only [hnR])
    linarith
  have hθ1 : θ ≤ 1 / 3 := by linarith only [hθη, hη1]
  obtain ⟨UG, hUG, k, hk, geometry⟩ := characteristicGeometry n hn c Λ hΛ hc
  obtain ⟨UD, hUD, domains⟩ := characteristicDomains n hn Λ hΛ
  obtain ⟨UM, hUM, _, _, matching⟩ := o2D2_matchingSegment n hn c Λ hΛ hc
  obtain ⟨UV, hUV, EV, hEV, hEV16, BV, hBV, outgoingUpper⟩ :=
    backgroundOutgoingUpper hn hΛ
  obtain ⟨hExp, CB, hCB, boundary⟩ := boundaryEstimate n hn c η k B hc hη' hk hB
  obtain ⟨UA, hUA, CA, hCA, lapse⟩ := lapseContribution_of_BTHETA hBTheta
    n hn Λ hΛ B η hB hη.1 hθ1
  obtain ⟨Cφ, hCφ, profile⟩ := outgoingScalarProfile hn hΛ hc hη' hk hB hBV
  let H := B + BV + Cφ + B * θ⁻¹
  have hH : 0 < H := by dsimp only [H]; positivity
  have hBH : B ≤ H := by dsimp only [H]; linarith [show 0 ≤ B * θ⁻¹ by positivity]
  have hBVH : BV ≤ H := by dsimp only [H]; linarith [show 0 ≤ B * θ⁻¹ by positivity]
  have hCφH : Cφ ≤ H := by dsimp only [H]; linarith [show 0 ≤ B * θ⁻¹ by positivity]
  have hDiffH : B * θ⁻¹ ≤ H := le_add_of_nonneg_left (by positivity)
  obtain ⟨CS, hCS, scalar⟩ := scalarSourceRows (n := n) (q := c^2)
    (L := B⁻¹) (H := H) (sq_nonneg c) hθ hθη (hη1.trans (by norm_num))
    (inv_pos.mpr hB) hH
  obtain ⟨CG, hCG, lapseRows⟩ := lapseSourceRows (q := c^2) (θ := θ) (H := H)
    (by linarith only [sq_nonneg c, hθ1]) hη.1 (hη1.trans (by norm_num)) hB hH
  let J := H + CS + CG
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hHJ : H ≤ J := by dsimp only [J]; linarith
  have hCSJ : CS ≤ J := by dsimp only [J]; linarith
  have hCGJ : CG ≤ J := by dsimp only [J]; linarith
  obtain ⟨CQ, hCQ, source⟩ := quotientSourceIntegral (n : ℝ) (c^2) θ η k Λ
    B⁻¹ J B hnR hq.1 hq.2.1.le (by linarith only [hθ, hθη]) hη.1 hη1 hk
    (inv_pos.mpr hB) hJ hB
  let EΓ := Real.exp (B * (1 + Real.log 2))
  let Ca := EΓ * B
  let CJ' := (max B (B * H))^2 * Real.exp (max B (B * H) * (1 + Real.log 2)) * (CA / (B * Ca))
  have hCJ : 0 ≤ CJ' := by dsimp only [CJ', Ca, EΓ]; positivity
  let C := CB + CA + CQ + CJ'
  let U := min (min UG UD) (min (min UM UV) (min UA (1 / 2)))
  let E := min EV (min (1 / 20) (1 / (200 * (n : ℝ)^2)))
  have hE16 : E ≤ 1 / 16 := (min_le_left _ _).trans hEV16
  refine ⟨C, by dsimp only [C]; positivity, U, by
    simp [U, lt_min_iff, hUG, hUD, hUM, hUV, hUA], E, by
    dsimp only [E]; positivity, (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hBg hCenter ε hε cε S T DB Ω r φ D Ωε rε φε
    hSub hSol S' hPast γ γε V dv dvε ℓ X Y inv R Φ scaled P Q δm uc Θ Θε Ψ kernel
    p hp b x hRows hDifferences Yv hWeights K Pe Pb F A M G eV
  have hu {z : ℝ} (hz : U ≤ z) : uIn ∈ Ico (-z) 0 :=
    ⟨(neg_le_neg hz).trans huIn.1, huIn.2⟩
  have huG := hu ((min_le_left _ _).trans (min_le_left UG UD))
  have huD := hu ((min_le_left _ _).trans (min_le_right UG UD))
  have huM := hu ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left UM UV)))
  have huV := hu ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right UM UV)))
  have huA := hu ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left UA (1 / 2))))
  have hu1 : -1 < uIn := (show (-1 : ℝ) < -(1 / 2) by norm_num).trans_le
    (hu ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right UA (1 / 2))))).1
  have he16 : ε ≤ 1 / 16 := (hε.2.le.trans (min_le_left _ _)).trans hE16
  have heHalf : ε ∈ Ioc 0 (1 / 2 : ℝ) := ⟨hε.1, he16.trans (by norm_num)⟩
  have he1 : ε ≤ 1 := he16.trans (by norm_num)
  have hε0 : 0 ≤ ε := hε.1.le
  have heI : ε ∈ Icc 0 1 := ⟨hε0, he1⟩
  have heV : ε ∈ Ioc 0 EV := ⟨hε.1, hε.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have heA : ε ∈ Ioc 0 (1 / 20 : ℝ) := ⟨hε.1, hε.2.le.trans
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have heD : ε ∈ Ioo 0 (min (1 / 2 : ℝ) (eps1 uIn)) := ⟨hε.1,
    hε.2.trans_le (min_le_min (hE16.trans (by norm_num)) le_rfl)⟩
  have hstart : uIn < uEps ε := ((bn01_between_iff huIn.2 hu1 hε.1).mpr
    (hε.2.trans_le (min_le_right _ _))).1
  obtain ⟨hBgSol, domain⟩ := domains uIn huD V₀ hV₀ Ωb rb φb hBg hCenter
  have hBgMem : S ⊆ DB := fun q hq' => (domain ε heD D hSub q hq').1.1
  obtain ⟨hp0, hx1, hv, hbI, hb0, hChar, hy, hy1, hMatch⟩ :=
    geometry uIn huG ε heHalf S' hPast p hp
  have hRp := hRows p.1 ⟨le_rfl, hbI.1⟩
  have hxp : x ∈ Ioc 0 1 := ⟨abs_pos.mpr hp0.ne, hx1⟩
  have hpa : (p.1, p.2) = p := rfl
  have hx : x = -p.1 := abs_of_neg hp0
  have hbabs : |b| = -b := abs_of_neg hb0
  have hba : |b| ≤ x := by rw [hx, hbabs]; exact neg_le_neg hbI.1
  have hY (q : ℝ × ℝ) : 0 ≤ Y q := Real.rpow_nonneg (abs_nonneg _) _
  have hCe : 0 < cε^2 := by
    change 0 < ((1 - ε) * c)^2
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith only [he16]))
      (by linarith only [hq.1])
  have hCe1 : cε^2 < 1 := by
    change ((1 - ε) * c)^2 < 1
    rw [mul_pow]
    have hscale : (1 - ε)^2 ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr he1) (sub_le_self 1 hε.1.le)
    exact (mul_le_of_le_one_left (sq_nonneg c) hscale).trans_lt hq.2.1
  have hSeam : vCurve cε Λ (uEps ε) < 0 := by
    rw [Riid288.vCurve_eq hCe]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos _ hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr (uEps_neg hε.1).ne) _))
  have hStrip := firstStrip_eq (uIn := uIn) hε.1 hΛ hCe hSeam
  have hvc : vCurve cε Λ b = p.2 :=
    (matching uIn huM ε heHalf p (hStrip ▸ hPast.1 hp)).2.2.1
  have hQ0 (t : ℝ) (ht : t ∈ Icc p.1 b) := hRows t ht
  have hS0 (t : ℝ) (ht : t ∈ Icc p.1 b) := hPast.1 (hChar t ht)
  have hS2 : IsDoubleNullSolution 2 Λ D Ωε rε φε :=
    Trans.isDoubleNullSolution_of_le hSol (by decide) (by decide)
  have hdiff (t : ℝ) (ht : t ∈ Icc p.1 b) :
      let z := (t,p.2)
      let s := |t|
      |rε z - r z| ≤ B * θ⁻¹ * ε * s^(c^2 + 2 - θ) ∧
      |partialU D rε z - partialU DB r z| ≤ B * θ⁻¹ * ε * s^(2 - θ) ∧
      |partialU D φε z - (1 - ε) * partialU DB φ z| ≤
        B * θ⁻¹^2 * ε * s^((c^2 - 1) / 2 - 2 * θ) ∧
      |dvε φε z - (1 - ε) * dv φ z| ≤ B * θ⁻¹^2 * ε *
        (s^(c^2 + 1 - 2 * θ) + ℓ (V p) * (V p)^((n : ℝ) - 1) * s^(-(1/2 : ℝ))) := by
    obtain ⟨_, _, hr, hu, hq, hv'⟩ := stripDifferences hn hΛ hε.1 he16 hstart hBgSol hSol
      (rb := rb) (φb := φb) rfl rfl hBgMem hSub (t,p.2) (hS0 t ht)
    let z := toUV n (t,p.2)
    have hr' : R z - rb z = rε (t,p.2) - r (t,p.2) := hr
    have hu' : differenceU T R rb z = partialU D rε (t,p.2) - partialU DB r (t,p.2) := hu
    have hq' : Q z = partialU D φε (t,p.2) - (1 - ε) * partialU DB φ (t,p.2) := hq
    have hp' : P z = dvε φε (t,p.2) - (1 - ε) * dv φ (t,p.2) := hv'
    have h := hDifferences t ht
    change |R z - rb z| ≤ _ ∧ |differenceU T R rb z| ≤ _ ∧ |Q z| ≤ _ ∧ |P z| ≤ _ at h
    rw [hr', hu', hq', hp'] at h
    exact h
  have hbgV (t : ℝ) (ht : t ∈ Icc p.1 b) := outgoingUpper uIn huV ε heV Ω r φ
    hBgSol hCenter (t,p.2) (hS0 t ht) (hBgMem (hS0 t ht))
  have hreg (t : ℝ) (ht : t ∈ Icc p.1 b) :
      let z := (t,p.2)
      z ∈ DB ∩ closure (interior DB) ∧ 0 < r z ∧ 0 < partialV DB r z ∧ 0 < γ z := by
    have h := domain ε heD D hSub (t,p.2) (hS0 t ht)
    exact ⟨h.1, h.2.2.1, h.2.2.2, (hQ0 t ht).2.2.2.2.2.2.2.2.2.1⟩
  have hregE (t : ℝ) (ht : t ∈ Icc p.1 b) :
      let z := (t,p.2)
      z ∈ D ∩ closure (interior D) ∧ 0 < rε z ∧ 0 < partialV D rε z ∧ partialU D rε z ≤ 0 := by
    obtain ⟨_, _, hlo, _, hsign, _, _, hd, _⟩ := hQ0 t ht
    have hs : 0 < |t| := abs_pos.mpr (ht.2.trans_lt hb0).ne
    have hidx : 0 < RrChainC.firstStripIndex c ε := by
      unfold RrChainC.firstStripIndex
      exact one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr hCe1))
    have hJac : 0 ≤ 2 * RrChainC.firstStripIndex c ε * |p.2|^(cε^2) := by positivity
    have hvpos : 0 < partialV D rε (t,p.2) := pos_of_mul_pos_right hd hJac
    exact ⟨(domain ε heD D hSub (t,p.2) (hS0 t ht)).2.1,
      (div_pos hs hB).trans_le hlo, hvpos, hsign⟩
  have hReg (t : ℝ) (ht : t ∈ Icc p.1 b) :
      (t,p.2) ∈ DB ∧ 0 < r (t,p.2) ∧ 0 < partialV DB r (t,p.2) :=
    ⟨(hreg t ht).1.1, (hreg t ht).2.1, (hreg t ht).2.2.1⟩
  have hRegE (t : ℝ) (ht : t ∈ Icc p.1 b) :
      (t,p.2) ∈ D ∧ 0 < rε (t,p.2) ∧ 0 < partialV D rε (t,p.2) :=
    ⟨(hregE t ht).1.1, (hregE t ht).2.1, (hregE t ht).2.2.1⟩
  have hRadiusRatio (t : ℝ) (ht : t ∈ Icc p.1 b) :
      rε (t,p.2) / rε p ≤ B^2 * (|t| / x) := by
    calc
      _ ≤ (B * |t|) / (x / B) := div_le_div₀
        (by positivity) (hQ0 t ht).2.2.2.1 (div_pos hxp.1 hB) hRp.2.2.1
      _ = _ := by rw [div_div_eq_mul_div]; ring
  have hεU (t : ℝ) (ht : t ∈ Icc p.1 b) : |uEps ε| ≤ |t| := by
    rw [abs_of_neg (uEps_neg hε.1), abs_of_neg (ht.2.trans_lt hb0)]
    exact neg_le_neg (ht.2.trans hbI.2)
  have hSpos (t : ℝ) (ht : t ∈ Icc p.1 b) : |t| ∈ Ioc 0 1 := by
    have ht0 := ht.2.trans_lt hb0
    refine ⟨abs_pos.mpr ht0.ne, ?_⟩
    rw [abs_of_neg ht0]
    exact (neg_le_neg ht.1).trans (by simpa only [abs_of_neg hp0] using hx1)
  have hW := hWeights
  have hBnd : K b * |Ψ (b,p.2)| ≤ CB * ε * V p * x^(-10 : ℝ) := by
    apply boundary |b| x (V p) ε (rε (b,p.2) / rε p)
      (partialV D rε (b,p.2) / partialV D rε p) (Ψ (b,p.2))
      (abs_pos.mpr hb0.ne) hxp.1 hx1 hy hy1 hε.1.le hMatch
    · exact div_nonneg (hregE b ⟨hbI.1,le_rfl⟩).2.2.1.le
        (by simpa only [hpa] using (hregE p.1 ⟨le_rfl,hbI.1⟩).2.2.1.le)
    · exact hRadiusRatio b ⟨hbI.1,le_rfl⟩
    · simpa only [mul_div_assoc] using hW.2.1
    · exact hW.1
  obtain ⟨_, hKernel, hDuhamel⟩ := characteristicTransport (ε := ε) hBgSol hSol hΛ hbI.1
    hreg hregE
  have hFlip (s : ℝ) (hs : s ∈ Icc |b| x) : -s ∈ Icc p.1 b := by
    rw [hx, hbabs] at hs
    exact ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩
  have hAbs (s : ℝ) (hs : s ∈ Icc |b| x) : |-s| = s := by
    rw [abs_neg, abs_of_pos ((abs_pos.mpr hb0.ne).trans_le hs.1)]
  have hΓe (t : ℝ) (ht : t ∈ Icc p.1 b) : 0 < γε (t,p.2) :=
    div_pos (hSol.2.2.2.2.2.1 _ (hSub (hS0 t ht))) (hregE t ht).2.2.1
  have hRowsE (t : ℝ) (ht : t ∈ Icc p.1 b) :
      |dvε φε (t,p.2)| ≤ Cφ * (|t|^(c^2 + 1) + (V p)^((n : ℝ) - 1) * |t|^(-(1/2 : ℝ))) := by
    apply profile (a := t) (b := b) (v := p.2) ht.2 hbI.2 (hSpos t ht).2 hv hvc
      hy1 heHalf hSol hMatch DB r φ
    intro s hs
    have hts : s ∈ Icc p.1 b := ⟨ht.1.trans hs.1, hs.2⟩
    obtain ⟨_, _, hlo, hup, _, _, hd, hde, _, _, _, hphi, hf, _, _, hlog⟩ := hQ0 s hts
    exact ⟨hSub (hS0 s hts), hlo, hup, hde, hd, hbgV s hts, hlog, hphi,
      (hdiff s hts).2.2.1, by simpa only [add_comm] using hf, (hdiff s hts).2.2.2⟩
  have hPseg (t : ℝ) (ht : t ∈ Icc p.1 b) :
      (t,p.2) ∈ DB ∧ 0 < r (t,p.2) ∧ 0 < partialV DB r (t,p.2) := hReg t ht
  have hPeseg (t : ℝ) (ht : t ∈ Icc p.1 b) :
      (t,p.2) ∈ D ∧ 0 < rε (t,p.2) ∧ 0 < partialV D rε (t,p.2) := hRegE t ht
  obtain ⟨hKr, hFr, hAr, hMr, hJr⟩ := rayForcingContinuous (ε := ε) hBgSol hSol hPseg hPeseg
  obtain ⟨hRc, _, _, hΓc, hΘc, _⟩ := rayContinuous hBgSol hPseg
  obtain ⟨_, hdec, _, _, _, _⟩ := rayContinuous hSol hPeseg
  let W := fun s : ℝ => (partialV D rε (-s,p.2) / partialV D rε p)^2 *
    |Λ| * γ (-s,p.2) * r (-s,p.2)
  have hneg : ContinuousOn (fun s : ℝ => -s) (Icc |b| x) := continuous_neg.continuousOn
  have hmaps : MapsTo (fun s : ℝ => -s) (Icc |b| x) (Icc p.1 b) := hFlip
  have hWc : ContinuousOn W (Icc |b| x) :=
    (((((hdec.div_const (partialV D rε p)).pow 2).mul_const |Λ|).mul hΓc).mul hRc).comp
      hneg hmaps
  have hlogc : ContinuousOn ℓ (Icc |b| x) := by
    have hs (s : ℝ) (hs : s ∈ Icc |b| x) : 0 < s := (abs_pos.mpr hb0.ne).trans_le hs.1
    exact ((continuousOn_const.div continuousOn_id (fun s ht => (hs s ht).ne')).log
      (fun s ht => one_div_ne_zero (hs s ht).ne')).const_add 1
  have hWint : IntervalIntegrable (fun s => Real.sqrt (s / x) * W s * ℓ s * |Θ (-s,p.2)|)
      volume |b| x :=
    ((((continuousOn_id.div_const x).sqrt.mul hWc).mul hlogc).mul
      ((hΘc.comp hneg hmaps).abs)).intervalIntegrable_of_Icc hba
  have hKA : IntervalIntegrable (fun t => K t * |A (t,p.2)|) volume p.1 b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hbI.1
    apply (hKr.mul hAr.abs).congr
    intro t _
    rfl
  obtain ⟨hA, hAη, hWB⟩ :=
    lapse uIn huA V₀ hV₀ Ωb rb φb hBg hCenter ε heA D Ωε rε φε hSub hS2 p (hPast.1 hp)
      hbI.1 hb0 (fun t ht => hS0 t ht) (by
        intro s hs
        have ht := hFlip s hs
        have h := hQ0 (-s) ht
        refine ⟨(hreg (-s) ht).2.2.2, hΓe (-s) ht, (hreg (-s) ht).2.1.le,
          ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [hAbs s hs] using hRadiusRatio (-s) ht
        · simpa only [hAbs s hs] using hεU (-s) ht
        · simpa only [hAbs s hs] using h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        · simpa only [hAbs s hs] using h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        · change W s ≤ B * ((X s + Y p) * X s / ((X x + Y p)^2 * s))
          calc
            _ ≤ B * (X s + Y p) * X s / ((X x + Y p)^2 * s) := by
              simpa only [W, hAbs s hs] using (hW.2.2 (-s) ht).1
            _ = _ := by ring)
      hWint hKA
  let B' := max B (B * H)
  have hB' : 0 < B' := hB.trans_le (le_max_left _ _)
  have hEΓ' : EΓ ≤ Real.exp (B' * (1 + Real.log 2)) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg zero_le_one (Real.log_nonneg (by norm_num))))
  have hBJ : ∀ t ∈ Icc p.1 b,
      rε (t,p.2) / rε p ≤ B'^2 * ((-t) / (-p.1)) ∧
      |(rε (t,p.2) - r (t,p.2)) / r (t,p.2)| ≤ B' * ε ∧
      γε (t,p.2) / γ (t,p.2) ≤ Real.exp (B' * (1 + Real.log 2)) := by
    intro t ht
    have hts := hSpos t ht
    have ht0 := ht.2.trans_lt hb0
    have hratio := hRadiusRatio t ht
    rw [abs_of_neg ht0, hx] at hratio
    refine ⟨hratio.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hB.le (le_max_left _ _) 2)
      (div_nonneg (neg_nonneg.mpr ht0.le) (neg_nonneg.mpr hp0.le))), ?_, ?_⟩
    · have hr := (hreg t ht).2.1
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
      have hpow := Real.rpow_le_rpow_of_exponent_ge hts.1 hts.2
        (show 1 ≤ c^2 + 2 - θ by linarith only [sq_nonneg c, hθ1])
      rw [Real.rpow_one] at hpow
      calc
        _ ≤ B * θ⁻¹ * ε * |t|^(c^2 + 2 - θ) := (hdiff t ht).1
        _ ≤ H * ε * |t| := mul_le_mul
          (mul_le_mul_of_nonneg_right hDiffH hε.1.le) hpow
          (Real.rpow_nonneg (abs_nonneg t) _) (mul_nonneg hH.le hε.1.le)
        _ = (B * H) * ε * (|t| / B) := by field_simp
        _ ≤ B' * ε * r (t,p.2) := mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le) (hQ0 t ht).1
          (div_nonneg (abs_nonneg _) hB.le) (mul_nonneg hB'.le hε.1.le)
    · exact (relativeLapse (hreg t ht).2.2.2 (hΓe t ht) hB.le hε.1 he1
        (hεU t ht) (hQ0 t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1.trans hEΓ'
  have hJBound :=
    lapseRadiusContribution (ε := ε) (B := B') (C := CA / (B * Ca)) (η := η)
      (y := V p) hbI.1 hb0 (hx ▸ hx1) heI hB' hBgSol hSol hPseg hPeseg
      (fun t ht => hBJ t ht) (by rw [← hx, ← hbabs]; exact hWB)
  have hVpow : (V p)^(-3 * (n : ℝ)) = |p.2|^(-(3 / 2 : ℝ)) := by
    have he : (1 / (2 * (n : ℝ))) * (-3 * (n : ℝ)) = -(3 / 2 : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith only [hnR]
      field_simp
    simp only [V, b0Vchart, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg p.2) _),
      ← Real.rpow_mul (abs_nonneg p.2), he]
  have hQuot : (∫ t in p.1..b, K t * (|F (t,p.2)| + |M (t,p.2)| * |Θ (t,p.2)|)) ≤
      CQ * ε * (x^(-2 - η) + V p * x^(-9 : ℝ)) := by
    have hBound := source (a := |b|) (x := x) (y := V p) (v := p.2)
      (abs_pos.mpr hb0.ne) hba hx1 hy hy1 hMatch heI hBgSol hSol
    have hXneg : -x = p.1 := by rw [hx, neg_neg]
    have hBneg : -|b| = b := by rw [hbabs, neg_neg]
    rw [hXneg, hBneg] at hBound
    apply hBound
    intro s hs
    have ht := hFlip s hs
    have hs0 : 0 < s := (abs_pos.mpr hb0.ne).trans_le hs.1
    have hs1 : s ≤ 1 := hs.2.trans hx1
    obtain ⟨hr, hru, hre, hreu, hsign, hdu, hd, hde, hdL, hg, hgU, hφu, hf, hΘ, hlog, hmd⟩ :=
      hQ0 (-s) ht
    have hE := hRowsE (-s) ht
    have hD := hdiff (-s) ht
    have he' : ε ∈ Ioc 0 1 := ⟨hε.1, he1⟩
    have hcap := hεU (-s) ht
    have hgl := hΓe (-s) ht
    have hpos := hreg (-s) ht
    have hpose := hregE (-s) ht
    let profileWeight := s^(c^2 + 1) + (V p)^((n : ℝ) - 1) * s^(-(1 / 2 : ℝ))
    have hφbg₀ : |dv φ (-s,p.2)| ≤ B * profileWeight := by
      simpa only [profileWeight, hAbs s hs, add_comm] using hf
    have hφe₀ : |dvε φε (-s,p.2)| ≤ Cφ * profileWeight := by
      simpa only [profileWeight, hAbs s hs] using hE
    have hφbg : |dv φ (-s,p.2)| ≤ H * profileWeight :=
      hφbg₀.trans (mul_le_mul_of_nonneg_right hBH (by dsimp only [profileWeight]; positivity))
    have hφe : |dvε φε (-s,p.2)| ≤ H * profileWeight :=
      hφe₀.trans (mul_le_mul_of_nonneg_right hCφH (by dsimp only [profileWeight]; positivity))
    have hdL' : B⁻¹ * (X s + Y p) ≤ dv r (-s,p.2) := by
      simpa only [hAbs s hs, div_eq_mul_inv, mul_comm] using hdL
    have hdU' : dv r (-s,p.2) ≤ H * (X s + Y p) := by
      have h := hbgV (-s) ht
      change dv r (-s,p.2) ≤ BV * (X |-s| + Y p) at h
      rw [hAbs s hs] at h
      exact h.trans (mul_le_mul_of_nonneg_right hBVH
        (add_nonneg (Real.rpow_nonneg hs0.le _) (hY p)))
    have hℓ : 0 ≤ ℓ (V p) :=
      add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hy).mpr hy1))
    have hℓs : 0 ≤ ℓ s :=
      add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hs0).mpr hs1))
    have hPmul : 0 ≤ s^(c^2 + 1 - 2 * θ) + ℓ (V p) * (V p)^((n : ℝ) - 1) *
        s^(-(1 / 2 : ℝ)) := by positivity
    have hmd' : |δm (-s,p.2)| ≤ H * ε * ℓ s := by
      have hm : |δm (-s,p.2)| ≤ B * ε * ℓ s := by simpa only [hAbs s hs] using hmd
      exact hm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBH hε0) hℓs)
    have hcut : |uEps ε| ≤ s := by simpa only [hAbs s hs] using hcap
    have hQb : |partialU D φε (-s,p.2) - (1 - ε) * partialU DB φ (-s,p.2)| ≤
        B * θ⁻¹^2 * ε * s^((c^2 - 1) / 2 - 2 * θ) := by
      simpa only [hAbs s hs] using hD.2.2.1
    have hPb : |dvε φε (-s,p.2) - (1 - ε) * dv φ (-s,p.2)| ≤ B * θ⁻¹^2 * ε *
        (s^(c^2 + 1 - 2 * θ) + ℓ (V p) * (V p)^((n : ℝ) - 1) * s^(-(1 / 2 : ℝ))) := by
      simpa only [hAbs s hs] using hD.2.2.2
    have hscalarCoeff : B * θ⁻¹^2 * ε ≤ H * θ⁻¹^2 * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBH (sq_nonneg _)) hε0
    obtain ⟨hQ, htb, hte, htd⟩ := scalar
      (ψ := partialU DB φ (-s,p.2)) (ψe := partialU D φε (-s,p.2))
      ⟨hs0, hs1⟩ ⟨hy, hy1⟩ he' hcut hdL' hdU' hde
      hmd' hφbg hφe (hQb.trans (mul_le_mul_of_nonneg_right hscalarCoeff
        (Real.rpow_nonneg hs0.le _))) (hPb.trans (mul_le_mul_of_nonneg_right hscalarCoeff hPmul))
    have hdr' : |rε (-s,p.2) - r (-s,p.2)| ≤ H * ε * s^(c^2 + 2 - θ) := by
      have hdr : |rε (-s,p.2) - r (-s,p.2)| ≤ B * θ⁻¹ * ε * s^(c^2 + 2 - θ) := by
        simpa only [hAbs s hs] using hD.1
      exact hdr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDiffH hε0)
        (Real.rpow_nonneg hs0.le _))
    obtain ⟨hGb, hGe, hGd⟩ := lapseRows ⟨hs0, hs1⟩ (hY p) he'
      hcut hg hgl hpos.2.1 hpose.2.1
      (by simpa only [hAbs s hs] using hru) (by simpa only [hAbs s hs] using hreu)
      (by simpa only [hAbs s hs] using hgU) hdr'
      (by simpa only [hAbs s hs] using hlog)
    have hv0 : 0 < |p.2| := abs_pos.mpr hv.ne
    have hJacB : (2 * (n : ℝ) * |p.2|^(c^2)) ≠ 0 :=
      (mul_pos (by positivity) (Real.rpow_pos_of_pos hv0 _)).ne'
    have hJacE : (2 * RrChainC.firstStripIndex c ε * |p.2|^(cε^2)) ≠ 0 := by
      have hidx : 0 < RrChainC.firstStripIndex c ε := by
        exact one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr hCe1))
      exact (mul_pos (mul_pos (by norm_num) hidx) (Real.rpow_pos_of_pos hv0 _)).ne'
    have hTb : dv φ (-s,p.2) / dv r (-s,p.2) = bondiRadial DB r φ (-s,p.2) := by
      exact mul_div_mul_left _ _ hJacB
    have hTe : dvε φε (-s,p.2) / dvε rε (-s,p.2) = bondiRadial D rε φε (-s,p.2) := by
      exact mul_div_mul_left _ _ hJacE
    rw [hTb] at htb htd
    rw [hTe] at hte htd
    have hJL : B ≤ J := hBH.trans hHJ
    have hRH : B * θ⁻¹ ≤ J := hDiffH.trans hHJ
    have hUe : |partialU D rε (-s,p.2)| ≤ J := by
      have hpart := abs_add_le
        (partialU D rε (-s,p.2) - partialU DB r (-s,p.2)) (partialU DB r (-s,p.2))
      rw [sub_add_cancel] at hpart
      have hsmall : |partialU D rε (-s,p.2) - partialU DB r (-s,p.2)| ≤ B * θ⁻¹ := by
        have hsPow := Real.rpow_le_one hs0.le hs1 (show 0 ≤ 2 - θ by linarith only [hθ1])
        calc
          _ ≤ B * θ⁻¹ * ε * s^(2 - θ) := by simpa only [hAbs s hs] using hD.2.1
          _ ≤ _ := by
            simpa only [mul_one] using
              (mul_le_mul (mul_le_of_le_one_right (by positivity) he1) hsPow
                (Real.rpow_nonneg hs0.le _) (by positivity))
      exact hpart.trans ((add_le_add hsmall hdu).trans (by
        dsimp only [H, J]
        linarith only [hBV.le, hCφ.le, hCS.le, hCG.le]))
    have hΘ' : |Θ (-s,p.2)| ≤ B * (s^(-2 : ℝ) +
        s^(-(1 / 2 : ℝ)) * |p.2|^(-(3 / 2 : ℝ)) * min 1 ((Y p / X s)^2) +
        (if Y p < X s then (X s)^(-2 : ℝ) * |b|^(-(1 / 2 : ℝ)) *
          (V p)^((n : ℝ) - 1) * (s^(c^2 + 1) +
            s^(-(1 / 2 : ℝ)) * (V p)^((n : ℝ) - 1)) else 0)) := by
      simpa only [hAbs s hs] using hΘ
    have hXp : 0 < X s := Real.rpow_pos_of_pos hs0 _
    have hYp : 0 ≤ Y p := hY p
    have hInv : (X s)⁻¹ ^ 2 = (X s)^(-2 : ℝ) := by
      rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_two, inv_pow]
    let outgoingWeight := s^(-(1 / 2 : ℝ)) * (V p)^(-(n : ℝ)) * min 1 (Y p / X s)
    have hOutgoingWeight : 0 ≤ outgoingWeight :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg hy.le _))
        (le_min zero_le_one (div_nonneg hYp hXp.le))
    have hsInv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
    have hScalarWeight : 0 ≤ s⁻¹ + outgoingWeight := add_nonneg hsInv hOutgoingWeight
    have hLoss : 0 ≤ s^(-η) := Real.rpow_nonneg hs0.le _
    have hScalarDiffWeight :
        0 ≤ s^(-η) * s⁻¹ + (s^(-η) + (V p)^(-η)) * outgoingWeight :=
      add_nonneg (mul_nonneg hLoss hsInv)
        (mul_nonneg (add_nonneg hLoss (Real.rpow_nonneg hy.le _)) hOutgoingWeight)
    have hShare : 0 ≤ X s / (X s + Y p) := div_nonneg hXp.le (add_nonneg hXp.le hYp)
    have hScalarScale := mul_le_mul_of_nonneg_right hCSJ hε0
    have hLapseScale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCGJ hShare) hsInv
    have hLapseDiffScale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCGJ hε0) hLoss) hShare) hsInv
    refine ⟨hpos.1.1, hpose.1.1, hpos.2.2.1, hpose.2.2.1,
      ?_, ?_, ?_, ?_, ?_, hdu.trans hJL, hUe, ?_, ?_, ?_,
      htb.trans (mul_le_mul_of_nonneg_right hCSJ hScalarWeight),
      hte.trans (mul_le_mul_of_nonneg_right hCSJ hScalarWeight),
      htd.trans (mul_le_mul_of_nonneg_right hScalarScale hScalarDiffWeight),
      hGb.trans hLapseScale, hGe.trans hLapseScale, hGd.trans hLapseDiffScale, ?_, ?_⟩
    · simpa only [hAbs s hs, div_eq_mul_inv, mul_comm] using hr
    · simpa only [hAbs s hs, div_eq_mul_inv, mul_comm] using hre
    · have h : r (-s,p.2) ≤ B * s := by simpa only [hAbs s hs] using hru
      exact h.trans (mul_le_mul_of_nonneg_right hJL hs0.le)
    · have h : rε (-s,p.2) ≤ B * s := by simpa only [hAbs s hs] using hreu
      exact h.trans (mul_le_mul_of_nonneg_right hJL hs0.le)
    · exact hdr'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHJ hε0)
        (Real.rpow_nonneg hs0.le _))
    · have h : |partialU D rε (-s,p.2) - partialU DB r (-s,p.2)| ≤ B * θ⁻¹ * ε *
          s^(2 - θ) := by simpa only [hAbs s hs] using hD.2.1
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRH hε0)
        (Real.rpow_nonneg hs0.le _))
    · have h : |partialU DB φ (-s,p.2)| ≤ B * s⁻¹ := by
        simpa only [hAbs s hs, Real.rpow_neg_one] using hφu
      exact h.trans (mul_le_mul_of_nonneg_right hJL (inv_nonneg.mpr hs0.le))
    · exact hQ.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hScalarScale hLoss) hsInv)
    · simpa only [hAbs s hs, mul_assoc] using (hW.2.2 (-s) ht).2
    · change |Θ (-s,p.2)| ≤ J * (s^(-2 : ℝ) +
        s^(-(1 / 2 : ℝ)) * (V p)^(-3 * (n : ℝ)) * min 1 ((Y p / X s)^2) +
        (if Y p < X s then (X s)⁻¹ ^ 2 * |b|^(-(1 / 2 : ℝ)) *
          (V p)^((n : ℝ) - 1) * (s^(c^2 + 1) +
            s^(-(1 / 2 : ℝ)) * (V p)^((n : ℝ) - 1)) else 0))
      rw [hVpow, hInv]
      exact hΘ'.trans (mul_le_mul_of_nonneg_right hJL (by split_ifs <;> positivity))
  have hMQ : (∫ t in p.1..b, K t * (|F (t,p.2)| + |M (t,p.2) * Θ (t,p.2)|)) ≤
      CQ * ε * (x^(-2 - η) + V p * x^(-9 : ℝ)) := by
    simpa only [abs_mul] using hQuot
  have hFinal := rayD2Final (ε := ε) (y := V p) (η := η) (Cj := CJ')
    hBgSol hSol hΛ hbI.1 hxp heI hy.le hCB.le hCQ.le hreg hregE
    hBnd hAη hMQ
    (by rw [← hx] at hJBound; exact hJBound)
  refine ⟨?_, ?_, ?_, hExp, hBnd.trans ?_, hA.trans ?_, hQuot.trans ?_, ?_⟩
  · exact differenceTransport_within_ray hBgSol hSol
      (fun t ht => ⟨(hreg t ht).1, (hreg t ht).2.1, (hreg t ht).2.2.1⟩)
      (fun t ht => ⟨(hregE t ht).1, (hregE t ht).2.1, (hregE t ht).2.2.1⟩)
      ⟨le_rfl, hbI.1⟩
  · simpa only [hpa] using hKernel
  · simpa only [hpa] using hDuhamel
  · have hCC : CB ≤ C := by dsimp only [C]; linarith only [hCB.le, hCA.le, hCQ.le, hCJ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC hε.1.le) hy.le) (Real.rpow_nonneg hxp.1.le _)
  · have : CA ≤ C := by dsimp only [C]; linarith only [hCB.le, hCA.le, hCQ.le, hCJ]
    have hℓ : 0 ≤ ℓ x :=
      add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hxp.1).mpr hxp.2))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hε.1.le) (by positivity)
  · have hCC : CQ ≤ C := by dsimp only [C]; linarith only [hCB.le, hCA.le, hCQ.le, hCJ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hε.1.le) (by positivity)
  · exact hFinal

end CriticalCollapse.Cond.O2D2
