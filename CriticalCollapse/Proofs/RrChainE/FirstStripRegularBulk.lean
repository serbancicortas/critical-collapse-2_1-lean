module

public import CriticalCollapse.Proofs.RiiX2.IntegralBounds

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.8).
The three regular terms in (b3) and the common regular term in (q2)
and (q3) integrate to their stated powers. The outgoing variable is
the positive magnitude of the background outgoing coordinate. -/
theorem rr64c1_regularBulkPowers {n : ℕ} (hn : 4 ≤ n)
    {a eta K k : ℝ} (ha : a = 1-1/(2*(n : ℝ)))
    (hEta : 0 < eta) (hEta1 : eta ≤ 1) (hK : 0 < K) (hk : 0 < k) :
    let theta := eta/(40*(n : ℝ))
    let beta := (a+2)*(1-a)
    ∃ C > 0, ∀ (X Y Z : ℝ) (s : ℝ → ℝ),
      0 < X → 0 < Y → Y ≤ Z → Z ≤ K*X^beta →
      ContinuousOn s (Icc Y Z) →
      (∀ y ∈ Icc Y Z, k*y^(1/beta) ≤ s y ∧ s y ≤ X) →
      (∫ y in Y..Z, y^(2*(n : ℝ)-2)*(∫ x in s y..X, x^(2*a-2*theta))) ≤
        C*X^(a^2+4*a+1-2*theta) ∧
      (∫ y in Y..Z, ∫ x in s y..X, x^(4*a+3-2*theta)) ≤
        C*X^(beta+4*a+4-2*theta) ∧
      (∫ y in Y..Z, ∫ x in s y..X, x^(2*a+1-2*theta)) ≤
        C*X^(beta+2*a+2-2*theta) ∧
      (∫ y in Y..Z, y^(-2*(n : ℝ)*theta)*
        (∫ x in s y..X, x^(3*a-2*theta))^(1/2 : ℝ)) ≤
        C*X^((3*a+1)/2-theta+beta*(1-2*(n : ℝ)*theta)) := by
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
  have hThetaUpper : theta ≤ 1/160 :=
    (div_le_iff₀ (by positivity : 0 < 40*(n : ℝ))).mpr (by linarith)
  have hScaledTheta : 2*(n : ℝ)*theta = eta/20 := by
    dsimp [theta]
    field_simp
    ring
  have hScale : 2*(n : ℝ)*(1-a) = 1 := by
    rw [ha]
    field_simp
    ring
  have hExp1 : (2*a-2*theta+1)*1 + beta*(2*(n : ℝ)-2+1) =
      a^2+4*a+1-2*theta := by
    dsimp only [beta]
    linear_combination (a+2)*hScale
  have hB1 : 0 < (2*a-2*theta+1)*1 + beta*(2*(n : ℝ)-2+1) := by
    rw [hExp1]
    nlinarith only [haLo,hThetaUpper,sq_nonneg a]
  have hB2 : 0 < (4*a+3-2*theta+1)*1 + beta*(0+1) := by linarith
  have hB4 : 0 < (2*a+1-2*theta+1)*1 + beta*(0+1) := by linarith
  have hQ : 0 < (3*a-2*theta+1)*(1/2) + beta*(-2*(n : ℝ)*theta+1) := by
    apply add_pos (by linarith) (mul_pos hBeta _)
    linarith
  obtain ⟨C1, hC1, H1⟩ :=
    RiiX2.l94K_outerBound hBeta (by linarith : -1 < 2*(n : ℝ)-2)
      (by norm_num : 0 < (1 : ℝ)) hK hk hB1
  obtain ⟨C2, hC2, H2⟩ :=
    RiiX2.l94K_outerBound hBeta (by norm_num : -1 < (0 : ℝ))
      (by norm_num : 0 < (1 : ℝ)) hK hk hB2
  obtain ⟨C4, hC4, H4⟩ :=
    RiiX2.l94K_outerBound hBeta (by norm_num : -1 < (0 : ℝ))
      (by norm_num : 0 < (1 : ℝ)) hK hk hB4
  obtain ⟨CQ, hCQ, HQ⟩ :=
    RiiX2.l94K_outerBound hBeta (by linarith : -1 < -2*(n : ℝ)*theta)
      (by norm_num : 0 < (1/2 : ℝ)) hK hk hQ
  let C := max C1 (max C2 (max C4 CQ))
  refine ⟨C,hC1.trans_le (le_max_left _ _),?_⟩
  intro X Y Z s hX hY hYZ hZ hsc hs
  have h1 := (H1 X Y Z s hX hY hYZ hZ hsc hs).2
  have h2 := (H2 X Y Z s hX hY hYZ hZ hsc hs).2
  have h4 := (H4 X Y Z s hX hY hYZ hZ hsc hs).2
  have hq := (HQ X Y Z s hX hY hYZ hZ hsc hs).2
  rw [hExp1] at h1
  simp only [Real.rpow_one] at h1
  simp only [Real.rpow_zero, Real.rpow_one, one_mul, zero_add, mul_one] at h2 h4
  rw [show 4*a+3-2*theta+1+beta = beta+4*a+4-2*theta by ring] at h2
  rw [show 2*a+1-2*theta+1+beta = beta+2*a+2-2*theta by ring] at h4
  rw [show (3*a-2*theta+1)*(1/2) + beta*(-2*(n : ℝ)*theta+1) =
    (3*a+1)/2-theta+beta*(1-2*(n : ℝ)*theta) by ring] at hq
  have hLift {B p : ℝ} (hB : B ≤ C) : B*X^p ≤ C*X^p :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  exact ⟨h1.trans (hLift (le_max_left _ _)),
    h2.trans (hLift ((le_max_left _ _).trans (le_max_right _ _))),
    h4.trans (hLift ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    hq.trans (hLift ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))⟩

end CriticalCollapse.RrChainE
