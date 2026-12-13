module

public import CriticalCollapse.Proofs.CondO2_D2.Integrability
public import CriticalCollapse.Proofs.CondO2_D2.Lapse
public import CriticalCollapse.Proofs.O2Chain.D2ForceComparison

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set MeasureTheory O2Chain

set_option autoImplicit false

/-- The radius part of the lapse source is controlled by the same reflected
weight as the relative lapse source. The radius error is a relative
O(ε) error on the ray, so the logarithmic weight already pays for it. -/
theorem weightedLapseRadius
    {Λ ε B x s r re R γ γe Θ d : ℝ} (hε : ε ∈ Icc 0 1) (hB : 0 < B)
    (hs : s ∈ Ioc 0 1) (hr : 0 < r) (hg : 0 < γ)
    (hge : 0 < γe) (hR : R ≤ B^2 * (s / x))
    (hrel : |(re - r) / r| ≤ B * ε)
    (hCap : γe / γ ≤ Real.exp (B * (1 + Real.log 2))) :
    let K := Real.sqrt R * d^2
    let W := Real.sqrt (s / x) * (d^2 * |Λ| * γ * r)
    K * |(1 - ε) * Λ * γe * (re - r) * Θ| ≤
      B^2 * Real.exp (B * (1 + Real.log 2)) * ε *
        (W * (1 + Real.log (1 / s)) * |Θ|) := by
  intro K W
  have hδ : |re - r| ≤ B * ε * r := by
    rw [abs_div, abs_of_pos hr] at hrel
    exact (div_le_iff₀ hr).mp hrel
  have hE : 0 < Real.exp (B * (1 + Real.log 2)) := Real.exp_pos _
  have hγ : γe ≤ Real.exp (B * (1 + Real.log 2)) * γ := (div_le_iff₀ hg).mp hCap
  have hroot : Real.sqrt R ≤ B * Real.sqrt (s / x) := by
    rw [← Real.sqrt_sq hB.le, ← Real.sqrt_mul (sq_nonneg B)]
    exact Real.sqrt_le_sqrt hR
  have hscale : 0 ≤ (1 - ε) := sub_nonneg.mpr hε.2
  have hlog : 1 ≤ 1 + Real.log (1 / s) :=
    le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hs.1).mpr hs.2))
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hε₀ : 0 ≤ ε := hε.1
  dsimp only [K]
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hscale, abs_of_pos hge]
  calc
    _ ≤ (B * Real.sqrt (s / x) * d^2) *
        (1 * |Λ| * (Real.exp (B * (1 + Real.log 2)) * γ) * (B * ε * r) * |Θ|) := by
      gcongr
      linarith only [hε.1]
    _ = B^2 * Real.exp (B * (1 + Real.log 2)) * ε * (W * 1 * |Θ|) := by
      dsimp only [W]
      ring
    _ ≤ _ := by gcongr

/-- Transfer the reflected background weight bound to the radius term
in the split Duhamel formula. -/
theorem lapseRadiusContribution
    {a b v Λ ε B C y η : ℝ} {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (ha : -a ≤ 1) (hε : ε ∈ Icc 0 1) (hB : 0 < B)
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSole : IsDoubleNullSolution 3 Λ De Ωe re φe)
    (hseg : ∀ t ∈ Icc a b, (t, v) ∈ D ∧ 0 < r (t, v) ∧ 0 < partialV D r (t, v))
    (hsege : ∀ t ∈ Icc a b, (t, v) ∈ De ∧ 0 < re (t, v) ∧ 0 < partialV De re (t, v)) :
    let p := fun t : ℝ => (t, v)
    let γ := Model2.renormLapse D Ω r ∘ p
    let γe := Model2.renormLapse De Ωe re ∘ p
    let Θ := bondiRadial D r (bondiRadial D r φ) ∘ p
    let d := fun t => partialV De re (p t) / partialV De re (p a)
    let K := fun t => Real.sqrt (re (p t) / re (p a)) * (d t)^2
    let W := fun s => Real.sqrt (s / (-a)) * ((d (-s))^2 * |Λ| * γ (-s) * r (p (-s))) *
      (1 + Real.log (1 / s)) * |Θ (-s)|
    let J := fun t => (1 - ε) * Λ * γe t * (re (p t) - r (p t)) * Θ t
    (∀ t ∈ Icc a b, re (p t) / re (p a) ≤ B^2 * ((-t) / (-a)) ∧
      |(re (p t) - r (p t)) / r (p t)| ≤ B * ε ∧
      γe t / γ t ≤ Real.exp (B * (1 + Real.log 2))) →
    (∫ s in -b..-a, W s) ≤ C * ((-a)^(-2 - η) + y * (-a)^(-10 : ℝ)) →
    (∫ t in a..b, K t * |J t|) ≤
      (B^2 * Real.exp (B * (1 + Real.log 2)) * C) * ε *
        ((-a)^(-2 - η) + y * (-a)^(-10 : ℝ)) := by
  intro p γ γe Θ d K W J hrows hWBound
  have hba : -b ≤ -a := neg_le_neg hab
  have hneg : ContinuousOn (fun s : ℝ => -s) (Icc (-b) (-a)) := continuous_neg.continuousOn
  have hFlip (s : ℝ) (hs : s ∈ Icc (-b) (-a)) : -s ∈ Icc a b :=
    ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩
  have hmaps : MapsTo (fun s : ℝ => -s) (Icc (-b) (-a)) (Icc a b) := hFlip
  obtain ⟨hr, _, _, hg, hΘ, _⟩ := rayContinuous hSol hseg
  obtain ⟨_, hve, _, _, _, _⟩ := rayContinuous hSole hsege
  obtain ⟨hK, _, _, _, hJ⟩ := rayForcingContinuous (ε := ε) hSol hSole hseg hsege
  have hdc : ContinuousOn d (Icc a b) := hve.div_const _
  have hW : ContinuousOn W (Icc (-b) (-a)) := by
    have hlog : ContinuousOn (fun s : ℝ => Real.log (1 / s)) (Icc (-b) (-a)) :=
      (continuousOn_const.div continuousOn_id (fun s hs => ((neg_pos.mpr hb).trans_le hs.1).ne')).log
        (fun s hs => one_div_ne_zero ((neg_pos.mpr hb).trans_le hs.1).ne')
    exact (((continuousOn_id.div_const (-a)).sqrt.mul
      (((((hdc.comp hneg hmaps).pow 2).mul_const |Λ|).mul (hg.comp hneg hmaps)).mul
        (hr.comp hneg hmaps))).mul (hlog.const_add 1)).mul ((hΘ.comp hneg hmaps).abs)
  let L := B^2 * Real.exp (B * (1 + Real.log 2)) * ε
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hε.1
  have hreflect := intervalIntegral.integral_comp_neg (a := a) (b := b)
    (fun s => K (-s) * |J (-s)|)
  simp only [neg_neg] at hreflect
  rw [hreflect]
  calc
    _ ≤ ∫ s in -b..-a, L * W s := by
      apply intervalIntegral.integral_mono_on hba
        (((hK.mul hJ.abs).comp hneg hmaps).intervalIntegrable_of_Icc hba)
        ((hW.const_mul L).intervalIntegrable_of_Icc hba)
      intro s hs
      have ht := hFlip s hs
      obtain ⟨hR, hrel, hCap⟩ := hrows (-s) ht
      have hg₀ : 0 < γ (-s) := div_pos (hSol.2.2.2.2.2.1 _ (hseg _ ht).1) (hseg _ ht).2.2
      have hge₀ : 0 < γe (-s) := div_pos (hSole.2.2.2.2.2.1 _ (hsege _ ht).1) (hsege _ ht).2.2
      have h := weightedLapseRadius (Λ := Λ) (d := d (-s)) (Θ := Θ (-s))
        hε hB ⟨(neg_pos.mpr hb).trans_le hs.1, hs.2.trans ha⟩ (hseg _ ht).2.1 hg₀ hge₀
        (by simpa only [neg_neg] using hR) hrel hCap
      change K (-s) * |J (-s)| ≤ L * W s
      simpa only [J, W, L, K, ← mul_assoc] using h
    _ = L * (∫ s in -b..-a, W s) := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hWBound hL).trans_eq (by dsimp only [L]; ring)

/-- Read the absolute bound off the exact Duhamel difference, using a
single integral for the genuine source and the ingoing quotient. -/
theorem finalBound_of_integrals
    {a b ψ ψb Kb x y ε η Cb Ca Cq Cj : ℝ} {K F A M J : ℝ → ℝ}
    (hab : a ≤ b) (hx : x ∈ Ioc 0 1) (hy : 0 ≤ y) (hε : ε ∈ Icc 0 1)
    (hCb : 0 ≤ Cb) (hCq : 0 ≤ Cq)
    (hK : ∀ t ∈ Icc a b, 0 ≤ K t)
    (hF : ContinuousOn F (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hM : ContinuousOn M (Icc a b)) (hJ : ContinuousOn J (Icc a b))
    (hKc : ContinuousOn K (Icc a b))
    (hE : ψ = Kb * ψb - ∫ t in a..b, K t * (F t - A t - ((1 - ε) * M t + J t)))
    (hB : Kb * |ψb| ≤ Cb * ε * y * x^(-10 : ℝ))
    (hKb : 0 ≤ Kb)
    (hAI : (∫ t in a..b, K t * |A t|) ≤
      Ca * ε * (x^(-2 - η) + y * x^(-10 : ℝ)))
    (hQ : (∫ t in a..b, K t * (|F t| + |M t|)) ≤
      Cq * ε * (x^(-2 - η) + y * x^(-9 : ℝ)))
    (hJI : (∫ t in a..b, K t * |J t|) ≤
      Cj * ε * (x^(-2 - η) + y * x^(-10 : ℝ))) :
    |ψ| ≤ (Cb + Ca + Cq + Cj) * ε * (x^(-2 - η) + y * x^(-10 : ℝ)) := by
  let L := fun t => K t * (F t - A t - ((1 - ε) * M t + J t))
  let Q := fun t => K t * (|F t| + |M t|)
  let IA := fun t => K t * |A t|
  let IJ := fun t => K t * |J t|
  have hLc : ContinuousOn L (Icc a b) := hKc.mul ((hF.sub hA).sub
    ((hM.const_mul _).add hJ))
  have hQi : IntervalIntegrable Q volume a b :=
    (hKc.mul (hF.abs.add hM.abs)).intervalIntegrable_of_Icc hab
  have hAi : IntervalIntegrable IA volume a b :=
    (hKc.mul hA.abs).intervalIntegrable_of_Icc hab
  have hJi : IntervalIntegrable IJ volume a b :=
    (hKc.mul hJ.abs).intervalIntegrable_of_Icc hab
  have hInt : |∫ t in a..b, L t| ≤
      (∫ t in a..b, Q t) + (∫ t in a..b, IA t) + (∫ t in a..b, IJ t) := by
    calc
      _ ≤ ∫ t in a..b, |L t| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
          (f := L) hab
      _ ≤ ∫ t in a..b, Q t + IA t + IJ t := by
        apply intervalIntegral.integral_mono_on hab
          (hLc.abs.intervalIntegrable_of_Icc hab) ((hQi.add hAi).add hJi)
        intro t ht
        have hm : |(1 - ε) * M t| ≤ |M t| := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hε.2)]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hε.1])
        have htri : |F t - A t - ((1 - ε) * M t + J t)| ≤
            |F t| + |M t| + |A t| + |J t| := by
          have h₁ := abs_sub (F t - A t) ((1 - ε) * M t + J t)
          have h₂ := abs_sub (F t) (A t)
          have h₃ := abs_add_le ((1 - ε) * M t) (J t)
          linarith
        simpa only [L, Q, IA, IJ, abs_mul, abs_of_nonneg (hK t ht), mul_add]
          using mul_le_mul_of_nonneg_left htri (hK t ht)
      _ = _ := by rw [intervalIntegral.integral_add (hQi.add hAi) hJi,
                       intervalIntegral.integral_add hQi hAi]
  have hPow := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2
    (show (-10 : ℝ) ≤ -9 by norm_num)
  let W := x^(-2 - η) + y * x^(-10 : ℝ)
  have hQ' : (∫ t in a..b, Q t) ≤ Cq * ε * W :=
    hQ.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hPow hy) _) (mul_nonneg hCq hε.1))
  have hB' : Kb * |ψb| ≤ Cb * ε * W := by
    calc
      _ ≤ Cb * ε * (y * x^(-10 : ℝ)) := by simpa only [mul_assoc] using hB
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg hx.1.le _)) (mul_nonneg hCb hε.1)
  have hT : |ψ| ≤ Kb * |ψb| + |∫ t in a..b, L t| := by
    rw [hE]
    simpa only [L, abs_mul, abs_of_nonneg hKb] using abs_sub (Kb * ψb) (∫ t in a..b, L t)
  change _ ≤ (Cb + Ca + Cq + Cj) * ε * W
  calc
    _ ≤ Kb * |ψb| + ((∫ t in a..b, Q t) + (∫ t in a..b, IA t) +
        (∫ t in a..b, IJ t)) := hT.trans (add_le_add_right hInt _)
    _ ≤ Cb * ε * W + (Cq * ε * W + Ca * ε * W + Cj * ε * W) :=
      add_le_add hB' (add_le_add (add_le_add hQ' hAI) hJI)
    _ = _ := by ring

/-- The final O2-D2 norm bound on a single characteristic follows
from the endpoint and the three integral estimates in the original domains. -/
theorem rayD2Final
    {a b v Λ ε y η Cb Ca Cq Cj : ℝ} {D De : Set (ℝ × ℝ)}
    {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSole : IsDoubleNullSolution 3 Λ De Ωe re φe)
    (hΛ : Λ < 0) (hab : a ≤ b) (hx : |a| ∈ Ioc 0 1)
    (hε : ε ∈ Icc 0 1) (hy : 0 ≤ y) (hCb : 0 ≤ Cb) (hCq : 0 ≤ Cq)
    (hseg : ∀ t ∈ Icc a b, (t, v) ∈ D ∩ closure (interior D) ∧
      0 < r (t, v) ∧ 0 < partialV D r (t, v) ∧ 0 < Model2.renormLapse D Ω r (t, v))
    (hsege : ∀ t ∈ Icc a b, (t, v) ∈ De ∩ closure (interior De) ∧
      0 < re (t, v) ∧ 0 < partialV De re (t, v) ∧ partialU De re (t, v) ≤ 0) :
    let p := fun t : ℝ => (t, v)
    let Θ := bondiRadial D r (bondiRadial D r φ) ∘ p
    let Θe := bondiRadial De re (bondiRadial De re φe) ∘ p
    let Ψ := fun t => Θe t - (1 - ε) * Θ t
    let γ := Model2.renormLapse D Ω r ∘ p
    let γe := Model2.renormLapse De Ωe re ∘ p
    let K := fun t => Real.sqrt (re (p t) / re (p a)) *
      (partialV De re (p t) / partialV De re (p a)) ^ 2
    let F := fun t => bondiSecondSource Λ De Ωe re φe (p t) -
      (1 - ε) * bondiSecondSource Λ D Ω r φ (p t)
    let A := fun t => (1 - ε) * Λ * γ t * r (p t) * (γe t / γ t - 1) * Θ t
    let M := fun t => (partialU De re (p t) / (2 * re (p t)) -
      partialU D r (p t) / (2 * r (p t))) * Θ t
    let J := fun t => (1 - ε) * Λ * γe t * (re (p t) - r (p t)) * Θ t
    K b * |Ψ b| ≤ Cb * ε * y * |a|^(-10 : ℝ) →
    (∫ t in a..b, K t * |A t|) ≤ Ca * ε * (|a|^(-2 - η) + y * |a|^(-10 : ℝ)) →
    (∫ t in a..b, K t * (|F t| + |M t|)) ≤ Cq * ε * (|a|^(-2 - η) + y * |a|^(-9 : ℝ)) →
    (∫ t in a..b, K t * |J t|) ≤ Cj * ε * (|a|^(-2 - η) + y * |a|^(-10 : ℝ)) →
    |Ψ a| ≤ (Cb + Ca + Cq + Cj) * ε * (|a|^(-2 - η) + y * |a|^(-10 : ℝ)) := by
  intro p Θ Θe Ψ γ γe K F A M J hB hA hQ hJ
  obtain ⟨_, hK, hDuhamel⟩ := characteristicTransport (ε := ε) hSol hSole hΛ hab hseg hsege
  obtain ⟨hKc, hFc, hAc, hMc, hJc⟩ := rayForcingContinuous (ε := ε) hSol hSole
    (fun t ht => ⟨(hseg t ht).1.1, (hseg t ht).2.1, (hseg t ht).2.2.1⟩)
    (fun t ht => ⟨(hsege t ht).1.1, (hsege t ht).2.1, (hsege t ht).2.2.1⟩)
  have hD : Ψ a = K b * Ψ b - ∫ t in a..b, K t * (F t - A t - ((1 - ε) * M t + J t)) := by
    refine hDuhamel.trans ?_
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [p, K, F, A, M, J, Θ, γ, γe, Function.comp_apply]
    ring
  exact finalBound_of_integrals hab hx hy hε hCb hCq (fun t ht => (hK t ht).2.1)
    hFc hAc hMc hJc hKc hD hB ((hK b ⟨hab, le_rfl⟩).2.1) hA hQ hJ

end CriticalCollapse.Cond.O2D2
