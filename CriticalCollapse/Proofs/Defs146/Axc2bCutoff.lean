module

public import CriticalCollapse.Proofs.Defs146.Axc2bKernels

@[expose] public section

namespace CriticalCollapse.Defs146

open Real Bnc04d

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.803): the sharp flat
factor is strictly below one third, which leaves a fixed perturbation margin. -/
theorem gtCtAxc2b_flatFactor_lt_third : Ready141.gtCtAxc2bFlatFactor < 1/3 := by
  have hs := sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  have hsq := sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hu : sqrt 2 < 3/2 := by nlinarith
  unfold Ready141.gtCtAxc2bFlatFactor
  have hinv : (2/3:ℝ) < 1/sqrt 2 := by
    rw [lt_div_iff₀ hs]
    linarith
  linarith

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.806): the slope-ratio
comparison is an explicit 1+O(theta) perturbation, uniformly for theta≤1/2. -/
theorem gtCtAxc2b_ratio_perturbation {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ ≤ 1/2) :
    ((1+θ)/(1-θ))^3 ≤ 1+52*θ := by
  have hd : 0 < 1-θ := by linarith
  rw [div_pow,div_le_iff₀ (pow_pos hd 3)]
  have hpoly : 0 ≤ 23-32*θ+13*θ^2 := by nlinarith [sq_nonneg θ]
  have hprod := mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ 1-2*θ)) hpoly
  nlinarith only [hprod]

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.806): actual operator
norm bound kappa_2(1+52 theta) from relative slope oscillation theta. -/
theorem gtCtAxc2b_twoStep_perturbation {uEdge η a θ : ℝ} (hη : 0 < η) (ha : 0 < a)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r (a*(1-θ)) (a*(1+θ)))
    (h0 : 0 ≤ θ) (hθ : θ ≤ 1/2) :
    ‖(geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num)).comp
      (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num))‖ ≤
      Ready141.gtCtAxc2bFlatFactor*(1+52*θ) := by
  have hratio : (a*(1+θ))/(a*(1-θ)) = (1+θ)/(1-θ) := by field_simp
  have h := gtCtAxc2b_twoStep_norm hη g
  rw [hratio] at h
  exact h.trans (mul_le_mul_of_nonneg_left (gtCtAxc2b_ratio_perturbation h0 hθ)
    Ready141.gtCtAxc2bFlatFactor_bounds.1.le)

/-- An explicit admissible size from the radius slope a and its derivative
bound K, GT-CENTRE-THEOREM L.806. It is independent of second scalar jets. -/
noncomputable def axc2bEta2 (a K : ℝ) : ℝ := a/(104*(K+1))

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.806): the explicit
cutoff is positive and gives a contraction with a fixed margin when the
relative slope oscillation is K eta/a. -/
theorem gtCtAxc2b_cutoff {a K η : ℝ} (ha : 0 < a) (hK : 0 ≤ K)
    (hη : 0 ≤ η) (hη2 : η ≤ axc2bEta2 a K) :
    0 < axc2bEta2 a K ∧ 0 ≤ K*η/a ∧ K*η/a ≤ 1/104 ∧
      Ready141.gtCtAxc2bFlatFactor*(1+52*(K*η/a)) < 1/2 := by
  have hd : 0 < 104*(K+1) := by positivity
  have hp : 0 < axc2bEta2 a K := div_pos ha hd
  have hn : 0 ≤ K*η/a := div_nonneg (mul_nonneg hK hη) ha.le
  have ht : K*η/a ≤ 1/104 := by
    have hb := (le_div_iff₀ hd).mp hη2
    have hh : K*η ≤ a/104 := by nlinarith
    rw [div_le_iff₀ ha]
    linarith
  have hg : (1+52*(K*η/a)) ≤ 3/2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hg Ready141.gtCtAxc2bFlatFactor_bounds.1.le
  have hstrict := mul_lt_mul_of_pos_right gtCtAxc2b_flatFactor_lt_third
    (by norm_num : (0:ℝ)<3/2)
  refine ⟨hp,hn,ht,?_⟩
  linarith

end CriticalCollapse.Defs146
