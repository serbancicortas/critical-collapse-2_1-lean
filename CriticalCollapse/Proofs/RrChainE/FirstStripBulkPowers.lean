module

public import CriticalCollapse.Proofs.RiiX2.IntegralBounds

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.8).
The landed power-integral estimate bounds the singular part of (b3)
and the two square-root integrals in (q2) and (q3). The incoming
and outgoing positive scales are the absolute values of the negative
coordinates. One constant works for every admissible truncated triangle. -/
theorem rr64c1_singularBulkPowers {n : ℕ} (hn : 4 ≤ n)
    {a eta K k : ℝ} (ha : a = 1-1/(2*(n : ℝ)))
    (hEta : 0 < eta) (hEta1 : eta ≤ 1) (hK : 0 < K) (hk : 0 < k) :
    let theta := eta/(40*(n : ℝ))
    let beta := (a+2)*(1-a)
    ∃ C > 0, ∀ (X Y Z : ℝ) (s : ℝ → ℝ),
      0 < X → 0 < Y → Y ≤ Z → Z ≤ K*X^beta →
      ContinuousOn s (Icc Y Z) →
      (∀ y ∈ Icc Y Z, k*y^(1/beta) ≤ s y ∧ s y ≤ X) →
      (∫ y in Y..Z, y^(4*(n : ℝ)-2)*(∫ x in s y..X, x^(-3-2*theta))) ≤
        C*X^(a^2+3*a-2*theta) ∧
      (∫ y in Y..Z, y^(2*(n : ℝ)-1-2*(n : ℝ)*theta)*
        (∫ x in s y..X, x^(a-4-2*theta))^(1/2 : ℝ)) ≤
        C*X^((3*a+1)/2-(a+3)*theta) ∧
      (∫ y in Y..Z, y^((n : ℝ)-1-2*(n : ℝ)*theta)*
        (∫ x in s y..X, x^(a-3-2*theta))^(1/2 : ℝ)) ≤
        C*X^(a-(a+3)*theta) := by
  intro theta beta
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have haLt : a < 1 := by rw [ha]; linarith [show 0 < 1/(2*(n : ℝ)) by positivity]
  have haLo : 7/8 ≤ a := by
    rw [ha]
    have h := (div_le_iff₀ (by positivity : 0 < 2*(n : ℝ))).2
      (show (1 : ℝ) ≤ (1/8)*(2*(n : ℝ)) by linarith)
    linarith
  have hBeta : 0 < beta := mul_pos (by linarith) (by linarith)
  have htheta : 0 ≤ theta := by dsimp [theta]; positivity
  have hthetaUpper : theta ≤ 1/160 :=
    (div_le_iff₀ (by positivity : 0 < 40*(n : ℝ))).mpr (by linarith)
  have hScaledTheta : 2*(n : ℝ)*theta = eta/20 := by
    dsimp [theta]
    field_simp
    ring
  have hScale : 2*(n : ℝ)*(1-a) = 1 := by
    rw [ha]
    field_simp
    ring
  have hB : (-3-2*theta+1)*1 + beta*(4*(n : ℝ)-2+1) =
      a^2+3*a-2*theta := by
    dsimp only [beta]
    linear_combination 2*(a+2)*hScale
  have hQ2 : (a-4-2*theta+1)*(1/2) + beta*(2*(n : ℝ)-1-2*(n : ℝ)*theta+1) =
      (3*a+1)/2-(a+3)*theta := by
    dsimp only [beta]
    linear_combination (a+2)*(1-theta)*hScale
  have hQ3 : (a-3-2*theta+1)*(1/2) + beta*((n : ℝ)-1-2*(n : ℝ)*theta+1) =
      a-(a+3)*theta := by
    dsimp only [beta]
    linear_combination (a+2)*(1/2-theta)*hScale
  obtain ⟨B,hBpos,HB⟩ := RiiX2.l94K_outerBound (b := 4*(n : ℝ)-2)
    hBeta (by linarith) (show 0 < (1 : ℝ) by norm_num) hK hk
    (show 0 < (-3-2*theta+1)*1+beta*(4*(n : ℝ)-2+1) by
      rw [hB]
      nlinarith only [haLo,hthetaUpper,sq_nonneg a])
  obtain ⟨Q2,hQ2pos,HQ2⟩ := RiiX2.l94K_outerBound
    (b := 2*(n : ℝ)-1-2*(n : ℝ)*theta)
    hBeta (by linarith) (show 0 < (1/2 : ℝ) by norm_num) hK hk
    (show 0 < (a-4-2*theta+1)*(1/2)+beta*(2*(n : ℝ)-1-2*(n : ℝ)*theta+1) by
      rw [hQ2]
      nlinarith only [haLo,hthetaUpper,mul_nonneg
        (show 0 ≤ 1-a by linarith) htheta])
  obtain ⟨Q3,hQ3pos,HQ3⟩ := RiiX2.l94K_outerBound
    (b := (n : ℝ)-1-2*(n : ℝ)*theta)
    hBeta (by linarith) (show 0 < (1/2 : ℝ) by norm_num) hK hk
    (show 0 < (a-3-2*theta+1)*(1/2)+beta*((n : ℝ)-1-2*(n : ℝ)*theta+1) by
      rw [hQ3]
      nlinarith only [haLo,hthetaUpper,mul_nonneg
        (show 0 ≤ 1-a by linarith) htheta])
  let C := max B (max Q2 Q3)
  refine ⟨C,hBpos.trans_le (le_max_left _ _),?_⟩
  intro X Y Z s hX hY hYZ hZ hsc hs
  have hBoundB := (HB X Y Z s hX hY hYZ hZ hsc hs).2
  have hBound2 := (HQ2 X Y Z s hX hY hYZ hZ hsc hs).2
  have hBound3 := (HQ3 X Y Z s hX hY hYZ hZ hsc hs).2
  rw [hB] at hBoundB
  rw [hQ2] at hBound2
  rw [hQ3] at hBound3
  simp only [Real.rpow_one] at hBoundB
  exact ⟨hBoundB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hBound2.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)),
    hBound3.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))⟩

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.9).
After the bulk bounds are written as positive power gains, a single
incoming cone threshold improves the two energy constants. The leading
constants are chosen from the curve fluxes alone. -/
theorem rr64c1_bulkAbsorption {B1 B2 K1 K2 : ℝ}
    (hB1 : 0 < B1) (hB2 : 0 < B2) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) :
    let M1 := 8*B1
    let M2 := 4*B2
    ∃ U0 ∈ Ioc (0:ℝ) 1,
      ∀ {U W1 W2 gap1 gap2 E1 E2 : ℝ},
        U ∈ Ioc 0 U0 → 0 ≤ W1 → 0 ≤ W2 →
        (1/2 : ℝ) ≤ gap1 → (1/2 : ℝ) ≤ gap2 →
        E1 ≤ B1*W1+K1*W1*U^gap1 →
        E2 ≤ B2*W2+K2*W2*U^gap2 →
        E1 ≤ (M1/2)*W1 ∧ E2 ≤ (M2/2)*W2 := by
  intro M1 M2
  let t := min 1 (min (3*B1/(1+K1)) (B2/(1+K2)))
  have ht : 0 < t := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htB1 : t ≤ 3*B1/(1+K1) := (min_le_right _ _).trans (min_le_left _ _)
  have htB2 : t ≤ B2/(1+K2) := (min_le_right _ _).trans (min_le_right _ _)
  have h01 : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.le ht1 2
  refine ⟨t^2,⟨by positivity,h01⟩,?_⟩
  intro U W1 W2 gap1 gap2 E1 E2 hU hW1 hW2 hGap1 hGap2 hE1 hE2
  have hGain (gap : ℝ) (hgap : (1/2 : ℝ) ≤ gap) : U^gap ≤ t := by
    calc
      _ ≤ U^(1/2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hU.1 (hU.2.trans h01) hgap
      _ = Real.sqrt U := (Real.sqrt_eq_rpow U).symm
      _ ≤ Real.sqrt (t^2) := Real.sqrt_le_sqrt hU.2
      _ = t := Real.sqrt_sq ht.le
  have hT1 : K1*t ≤ 3*B1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1+K1)).mp htB1
    nlinarith only [h,ht]
  have hT2 : K2*t ≤ B2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1+K2)).mp htB2
    nlinarith only [h,ht]
  have hL1 := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hGain gap1 hGap1) hK1).trans hT1) hW1
  have hL2 := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hGain gap2 hGap2) hK2).trans hT2) hW2
  dsimp only [M1,M2]
  constructor
  · nlinarith only [hL1,hE1]
  · nlinarith only [hL2,hE2]

end CriticalCollapse.RrChainE
