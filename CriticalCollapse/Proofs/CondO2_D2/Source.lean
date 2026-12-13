module

public import CriticalCollapse.Proofs.CondO2_D2.Integrability
public import CriticalCollapse.Proofs.O2Chain.D2SourceFromRows
public import CriticalCollapse.Proofs.O2Chain.D2QuotientEnvelope
public import CriticalCollapse.Proofs.O2Chain.D2ForceComparison

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set MeasureTheory O2Chain

set_option autoImplicit false

/-- Integrate the source difference and ingoing quotient in the original
null domains. The parameter `y` is the magnitude of the common power
chart, while the ray itself has original outgoing coordinate `v`. -/
theorem quotientSourceIntegral (N q θ η k Λ L H B : ℝ)
    (hN : 4 ≤ N) (hq : (7 / 8 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (hθη : θ ≤ η) (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hk : 0 < k)
    (hL : 0 < L) (hH : 0 < H) (hB : 0 < B) :
    ∃ C > 0, ∀ {a x y v ε : ℝ} {D De : Set (ℝ × ℝ)}
      {Ω r φ Ωe re φe : ℝ × ℝ → ℝ},
      0 < a → a ≤ x → x ≤ 1 → 0 < y → y ≤ 1 →
      k * y ^ (2 * N / (q + 2)) ≤ a → ε ∈ Icc 0 1 →
      IsDoubleNullSolution 3 Λ D Ω r φ → IsDoubleNullSolution 3 Λ De Ωe re φe →
      let p := fun s : ℝ => (-s, v)
      let Y := y ^ (2 * N - 1)
      let X := fun s : ℝ => s ^ (q + 2)
      let K := fun t => Real.sqrt (re (t, v) / re (-x, v)) *
        (partialV De re (t, v) / partialV De re (-x, v)) ^ 2
      let W := fun s => Real.sqrt (s / x) * ((X s + Y) / (X x + Y)) ^ 2
      let Θ := bondiRadial D r (bondiRadial D r φ)
      let F := fun z => bondiSecondSource Λ De Ωe re φe z -
        (1 - ε) * bondiSecondSource Λ D Ω r φ z
      let M := fun z => partialU De re z / (2 * re z) - partialU D r z / (2 * r z)
      (∀ s ∈ Icc a x,
        let z := p s
        let b := s ^ (-(1 / 2 : ℝ)) * y ^ (-N) * min 1 (Y / X s)
        let l := s ^ (-η)
        let m := l + y ^ (-η)
        let T := X s / (X s + Y)
        let t := bondiRadial D r φ z
        let te := bondiRadial De re φe z
        let g := Model2.renormLapse D Ω r z * r z
        let ge := Model2.renormLapse De Ωe re z * re z
        z ∈ D ∧ z ∈ De ∧ 0 < partialV D r z ∧ 0 < partialV De re z ∧
        L * s ≤ r z ∧ L * s ≤ re z ∧ r z ≤ H * s ∧ re z ≤ H * s ∧
        |re z - r z| ≤ H * ε * s ^ (q + 2 - θ) ∧
        |partialU D r z| ≤ H ∧ |partialU De re z| ≤ H ∧
        |partialU De re z - partialU D r z| ≤ H * ε * s ^ (2 - θ) ∧
        |partialU D φ z| ≤ H * s⁻¹ ∧
        |partialU De φe z - (1 - ε) * partialU D φ z| ≤ H * ε * l * s⁻¹ ∧
        |t| ≤ H * (s⁻¹ + b) ∧ |te| ≤ H * (s⁻¹ + b) ∧
        |te - (1 - ε) * t| ≤ H * ε * (l * s⁻¹ + m * b) ∧
        |g| ≤ H * T * s⁻¹ ∧ |ge| ≤ H * T * s⁻¹ ∧
        |ge - g| ≤ H * ε * l * T * s⁻¹ ∧ K (-s) ≤ B * W s ∧
        |Θ z| ≤ H * (s ^ (-2 : ℝ) +
          s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N) * min 1 ((Y / X s) ^ 2) +
          (if Y < X s then (X s)⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
             (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0))) →
      (∫ t in -x..-a, K t * (|F (t, v)| + |M (t, v)| * |Θ (t, v)|)) ≤
        C * ε * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ))) := by
  obtain ⟨C₁, hC₁, hsource⟩ := o2D2_refinedSource_from_rows Λ L H hL hH
  obtain ⟨C₂, hC₂, hintegral⟩ := o2D2_quotientIntegral_of_sourceEnvelope N q η k
    hN hq hq1 hη hη1 hk
  let J := H / (2 * L) + H ^ 2 / (2 * L ^ 2)
  let G := B * (C₁ + J * H)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hG : 0 < G := mul_pos hB (add_pos_of_pos_of_nonneg hC₁ (mul_nonneg hJ hH.le))
  refine ⟨C₂ * G, mul_pos hC₂ hG, ?_⟩
  intro a x y v ε D De Ω r φ Ωe re φe ha hax hx1 hy hy1 hmatch hε hSol hSole
    p Y X K W Θ F M hrows
  have hε₀ : 0 ≤ ε := hε.1
  have hFlip (t : ℝ) (ht : t ∈ Icc (-x) (-a)) : -t ∈ Icc a x :=
    ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
  have hseg (t : ℝ) (ht : t ∈ Icc (-x) (-a)) :
      (t, v) ∈ D ∧ 0 < r (t, v) ∧ 0 < partialV D r (t, v) := by
    obtain ⟨hD, _, hv, _, hr, _⟩ := hrows (-t) (hFlip t ht)
    have ht' : p (-t) = (t, v) := by simp [p]
    rw [← ht']
    exact ⟨hD, (mul_pos hL (ha.trans_le (hFlip t ht).1)).trans_le hr, hv⟩
  have hsege (t : ℝ) (ht : t ∈ Icc (-x) (-a)) :
      (t, v) ∈ De ∧ 0 < re (t, v) ∧ 0 < partialV De re (t, v) := by
    obtain ⟨_, hD, _, hv, _, hr, _⟩ := hrows (-t) (hFlip t ht)
    have ht' : p (-t) = (t, v) := by simp [p]
    rw [← ht']
    exact ⟨hD, (mul_pos hL (ha.trans_le (hFlip t ht).1)).trans_le hr, hv⟩
  obtain ⟨hKc, hFc, _, hMc, _⟩ :=
    rayForcingContinuous (ε := ε) hSol hSole hseg hsege
  let f := fun s => K (-s) * F (p s)
  let g := fun s => K (-s) * (M (p s) * Θ (p s))
  have hneg : ContinuousOn (fun s : ℝ => -s) (Icc a x) := continuous_neg.continuousOn
  have hmaps : MapsTo (fun s : ℝ => -s) (Icc a x) (Icc (-x) (-a)) :=
    fun _ hs => ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
  have hf : ContinuousOn f (Icc a x) := (hKc.mul hFc).comp hneg hmaps
  have hg : ContinuousOn g (Icc a x) := (hKc.mul hMc).comp hneg hmaps
  have hBound := hintegral a x y (G * ε) ha hax hx1 hy hy1 hmatch
    (mul_nonneg hG.le hε.1) f g hf hg
  calc
    _ = ∫ s in a..x, |f s| + |g s| := by
      have hReflect := intervalIntegral.integral_comp_neg (a := -x) (b := -a)
        (fun s => K (-s) * (|F (p s)| + |M (p s)| * |Θ (p s)|))
      simp only [p, neg_neg] at hReflect
      rw [hReflect]
      apply intervalIntegral.integral_congr
      intro s _
      have hK : 0 ≤ K (-s) := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
      change K (-s) * (|F (p s)| + |M (p s)| * |Θ (p s)|) = |f s| + |g s|
      rw [show |f s| = K (-s) * |F (p s)| by dsimp only [f]; rw [abs_mul, abs_of_nonneg hK],
        show |g s| = K (-s) * (|M (p s)| * |Θ (p s)|) by
          dsimp only [g]; rw [abs_mul, abs_of_nonneg hK, abs_mul], mul_add]
    _ ≤ _ := by
      rw [mul_assoc C₂]
      apply hBound
      intro s hs
      have hs0 := ha.trans_le hs.1
      have hs1 := hs.2.trans hx1
      have hX : 0 < X s := Real.rpow_pos_of_pos hs0 _
      have hY : 0 ≤ Y := Real.rpow_nonneg hy.le _
      have hT : X s / (X s + Y) ∈ Icc 0 1 :=
        ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hY)⟩
      have hP : 0 ≤ min 1 (Y / X s) := le_min zero_le_one (div_nonneg hY hX.le)
      have hl : 1 ≤ s ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs0 hs1
        (neg_nonpos.mpr hη.le)
      have hb : 0 ≤ s ^ (-(1 / 2 : ℝ)) * y ^ (-N) * min 1 (Y / X s) := by positivity
      have hm : s ^ (-η) ≤ s ^ (-η) + y ^ (-η) :=
        le_add_of_nonneg_right (Real.rpow_nonneg hy.le _)
      have hl₀ := zero_le_one.trans hl
      obtain ⟨_, _, _, _, hrlo, hrelo, hrhi, hrehi, hdr, hru, hrue, hdru, hphi, hdphi,
        ht, hte, hdt, hg, hge, hdg, hK, hΘ⟩ := hrows s hs
      have hdr' : |re (p s) - r (p s)| ≤ H * ε * s ^ (-η) * s := by
        calc
          _ ≤ H * ε * s ^ (q + 2 - θ) := hdr
          _ ≤ H * ε * s ^ (-η + 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith))
              (mul_nonneg hH.le hε.1)
          _ = _ := by rw [Real.rpow_add hs0, Real.rpow_one]; ring
      have hdru' : |partialU De re (p s) - partialU D r (p s)| ≤ H * ε * s ^ (-η) :=
        hdru.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)) (mul_nonneg hH.le hε.1))
      have hbound := hsource hε hs0 hb hl hm hT hrlo hrelo hrhi hrehi hdr' hru hrue hdru'
        hphi hdphi ht hte hdt hg hge hdg
      have hK0 : 0 ≤ K (-s) := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
      have hW : 0 ≤ W s := by dsimp only [W]; positivity
      constructor
      · dsimp only [f]
        rw [abs_mul, abs_of_nonneg hK0]
        refine (mul_le_mul hK hbound (abs_nonneg _) (mul_nonneg hB.le hW)).trans ?_
        have hsq : s⁻¹ ^ 2 = s ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_two]
        have hcube : s⁻¹ ^ 3 = s ^ (-(3 : ℝ)) := by
          rw [Real.rpow_neg_eq_inv_rpow]
          exact (Real.rpow_natCast s⁻¹ 3).symm
        have hfirst : s ^ (-η) * s ^ (-(3 : ℝ)) = s ^ (-3 - η) := by
          rw [← Real.rpow_add hs0]; congr 1; ring
        have hsecond : s ^ (-(2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) = s ^ (-(5 / 2 : ℝ)) := by
          rw [← Real.rpow_add hs0]; congr 1; norm_num
        have hthird : (s ^ (-(1 / 2 : ℝ))) ^ 3 = s ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; congr 1; norm_num
        have hvthird : (y ^ (-N)) ^ 3 = y ^ (-3 * N) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; congr 1; ring
        rw [hsq, hcube, hfirst]
        simp only [mul_pow]
        rw [hthird, hvthird]
        rw [show B * W s * (C₁ * ε * (s ^ (-3 - η) +
            (s ^ (-η) + y ^ (-η)) * s ^ (-2 : ℝ) *
               (s ^ (-(1 / 2 : ℝ)) * y ^ (-N) * min 1 (Y / X s)) +
            (s ^ (-η) + y ^ (-η)) * (X s / (X s + Y)) *
               (s ^ (-(3 / 2 : ℝ)) * y ^ (-3 * N) * min 1 (Y / X s) ^ 3))) =
            (B * C₁ * ε) * (W s * s ^ (-3 - η) +
              W s * s ^ (-(5 / 2 : ℝ)) * y ^ (-N) * min 1 (Y / X s) * (s ^ (-η) + y ^ (-η)) +
              W s * (X s / (X s + Y)) * s ^ (-(3 / 2 : ℝ)) * y ^ (-3 * N) *
                min 1 (Y / X s) ^ 3 * (s ^ (-η) + y ^ (-η))) by rw [← hsecond]; ring]
        have hBC : B * C₁ ≤ G :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hJ hH.le)) hB.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hε.1)
          (by positivity)
      · dsimp only [g]
        rw [abs_mul, abs_of_nonneg hK0, abs_mul]
        have hM : |M (p s)| ≤ J * ε * s ^ (q - θ) :=
          o2D2_ingoingQuotientEnvelope hs0 hs1 hq1 hε.1 hL hH.le hrlo hrelo hru hdr hdru
        have hsPow : s ^ (q - θ) ≤ s ^ q * s ^ (-η) := by
          rw [← Real.rpow_add hs0]
          exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
        have hbase : s ^ (-(2 : ℝ)) * s ^ (-η) = s ^ (-2 - η) := by
          rw [← Real.rpow_add hs0, sub_eq_add_neg]
        let V := s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N) * min 1 ((Y / X s) ^ 2) +
          (if Y < X s then (X s)⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
               (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0)
        have hV : 0 ≤ V := by dsimp only [V]; split_ifs <;> positivity
        have hΘ' : |Θ (p s)| ≤ H * (s ^ (-2 : ℝ) + V) := by
          simpa only [V, add_assoc] using hΘ
        change _ ≤ (G * ε) * W s * s ^ q * (s ^ (-2 - η) + V * (s ^ (-η) + y ^ (-η)))
        calc
          _ ≤ B * W s * ((J * ε * (s ^ q * s ^ (-η))) *
              (H * (s ^ (-2 : ℝ) + V))) := by
            have hM' := hM.trans (mul_le_mul_of_nonneg_left hsPow (mul_nonneg hJ hε₀))
            exact mul_le_mul hK (mul_le_mul hM' hΘ' (abs_nonneg _) (by positivity))
              (by positivity) (mul_nonneg hB.le hW)
          _ = (B * J * H * ε) * W s * s ^ q * (s ^ (-2 - η) + V * s ^ (-η)) := by
            rw [← hbase]
            ring
          _ ≤ _ := by
            have hBJ : B * J * H ≤ G := by
              rw [mul_assoc B]
              exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hC₁.le) hB.le
            gcongr

end CriticalCollapse.Cond.O2D2
