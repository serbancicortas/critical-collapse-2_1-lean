module

public import CriticalCollapse.Proofs.RrChainA.ClippedRadiusRows

@[expose] public section
namespace CriticalCollapse.RrChainA
open GarfExact Ria279

/-- R63B-3, RR-63B-STEPS L144–153: one coefficient converts all
three gap-weighted radius transport bounds to the physical-radius
weights used by the scalar energy and gamma estimates. -/
theorem r63b3_clippedRadiusPhysical
    {g x X d r V U Λ F N : ℝ}
    (hg : 0 ≤ g) (hx : 0 ≤ x) (hX : 0 ≤ X) (hd : d < 1)
    (hr : g/4 ≤ r) (hF : 0 ≤ F) (hN : 1 ≤ N)
    (hInv : (1-d)⁻¹ ≤ N)
    (hV : |V-1/2| ≤ (F+3*|Λ|)*(g^2*X^d))
    (hU : |U+1/2| ≤ (3*|Λ|)*min (g^2*X^d) (g*x/(1-d)))
    (hrErr : |r-g/2| ≤ (F+3*|Λ|)*min (g^3*X^d) (g^2*x/(1-d))) :
    let C := 64*(1+F+3*|Λ|)*N
    1 ≤ C ∧
    |V-1/2| ≤ C*(r^2*X^d) ∧
    |U+1/2| ≤ C*min (r^2*X^d) (r*x) ∧
    |r-g/2| ≤ C*min (r^3*X^d) (r^2*x) := by
  intro C
  let B := 1+F+3*|Λ|
  have hB : 1 ≤ B := by dsimp [B]; linarith only [abs_nonneg Λ,hF]
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hBN : B ≤ B*N := by nlinarith only [mul_nonneg (show 0 ≤ B by linarith only [hB]) (show 0 ≤ N-1 by linarith only [hN])]
  have hC1 : 1 ≤ C := by change 1 ≤ 64*B*N; linarith only [hBN,hB]
  have hr0 : 0 ≤ r := by linarith only [hr,hg]
  have hg4 : g ≤ 4*r := by linarith only [hr]
  have h2 : g^2 ≤ 16*r^2 := by nlinarith only [sq_le_sq₀ hg (by positivity : 0 ≤ 4*r) |>.2 hg4]
  have h3 : g^3 ≤ 64*r^3 := by nlinarith only [pow_le_pow_left₀ hg hg4 3]
  have hdiv : 0 ≤ (1-d)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hd.le)
  have hXP : 0 ≤ X^d := Real.rpow_nonneg hX _
  have hF0 : 0 ≤ F+3*|Λ| := by positivity
  have hΛ0 : 0 ≤ 3*|Λ| := by positivity
  have hCoefG (k : ℝ) (hk : k ≤ 64) : k*(F+3*|Λ|) ≤ C := by
    have hh := mul_le_mul_of_nonneg_right hk hF0
    change k*(F+3*|Λ|) ≤ 64*B*N
    dsimp only [B] at hBN
    linarith only [hh,hBN]
  have hCoefN (k : ℝ) (hk : k ≤ 64) :
      k*(F+3*|Λ|)*N ≤ C := by
    have hh := mul_le_mul_of_nonneg_right hk hF0
    have hle : k*(F+3*|Λ|) ≤ 64*B := by dsimp [B]; linarith only [hh]
    exact mul_le_mul_of_nonneg_right hle hN0
  have hVaux {a m : ℝ} (hm : 0 ≤ m) (k : ℝ)
      (hk : k ≤ 64) (hA : a ≤ k*m) :
      (F+3*|Λ|)*(a*X^d) ≤ C*(m*X^d) := by
    calc
      _ ≤ ((F+3*|Λ|)*k)*(m*X^d) := by
        rw [mul_assoc,← mul_assoc k m]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hXP) hF0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact hCoefG k hk)
        (mul_nonneg hm hXP)
  have hV2 := hVaux (sq_nonneg r) 16 (by norm_num) h2
  have hV3 := hVaux (by positivity : 0 ≤ r^3) 64 (by norm_num) h3
  have hLinear {a m : ℝ} (hm : 0 ≤ m)
      (k : ℝ) (hk0 : 0 ≤ k) (hk : k ≤ 64) (hA : a ≤ k*m) :
      (F+3*|Λ|)*(a*x/(1-d)) ≤ C*(m*x) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (F+3*|Λ|)*((k*m)*x*N) := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_right hA hx) hInv hdiv (by positivity)) hF0
      _ = k*(F+3*|Λ|)*N*(m*x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hCoefN k hk) (by positivity)
  have hU1 := hU.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hΛ0)
  have hU2 := hU.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hΛ0)
  have hweight (w : ℝ) (hw : 0 ≤ w) : (3*|Λ|)*w ≤ (F+3*|Λ|)*w :=
    mul_le_mul_of_nonneg_right (by linarith only [hF]) hw
  have hR1 := hrErr.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hF0)
  have hR2 := hrErr.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hF0)
  refine ⟨hC1,hV.trans hV2,?_,?_⟩
  · rw [mul_min_of_nonneg _ _ (zero_le_one.trans hC1)]
    exact le_min (hU1.trans ((hweight _ (by positivity)).trans hV2))
      (hU2.trans ((hweight _ (div_nonneg (mul_nonneg hg hx) (sub_nonneg.mpr hd.le))).trans
        (hLinear hr0 4 (by norm_num) (by norm_num) hg4)))
  · rw [mul_min_of_nonneg _ _ (zero_le_one.trans hC1)]
    exact le_min (hR1.trans hV3)
      (hR2.trans (hLinear (sq_nonneg r) 16 (by norm_num) (by norm_num) h2))

end CriticalCollapse.RrChainA
