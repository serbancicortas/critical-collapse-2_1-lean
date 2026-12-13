module

public import CriticalCollapse.Proofs.RrChainB.CurveGarfinkleChartBounds

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set GarfExact

/-- RR-64-A (C1), RR-64A-CLOSE §2.3. The Garfinkle chart bound
and the matched scalar error bound give the scalar jet size,
including at the closed matching endpoint. -/
theorem rr64A_scalarChartBoundOfRemainder {c m N u b A μ : ℝ} {k : ℕ}
    {f : ℝ → ℝ} (hc : |c| ≤ 1) (hm : 1 ≤ m) (hmN : m ≤ N)
    (hub : u < b) (hb : b < 0) (hu1 : |u| ≤ 1) (hA : 0 ≤ A) (hμ : 0 ≤ μ)
    (hk : 1 ≤ k) (hk3 : k ≤ 3) :
    let V := -|b|^(1/(2*m))
    let J := Icc (-|u|^(1/(2*m))) V
    let g := fun W => phi c (u,outgoingPowerInverse m W)
    let X := |u|
    let W := |V|
    ContDiffOn ℝ 3 f J →
    |iteratedDerivWithin k (f-g) J V| ≤ A*(X^(-1/2:ℝ)*W^(m-k))*X^μ →
    |iteratedDerivWithin k f J V| ≤ (A+5*(2*N)^3)*X^(-1/2:ℝ)*W^(m-k) := by
  intro V J g X W hf hErr
  have hu := hub.trans hb
  have hm0 : 0 < m := by linarith only [hm]
  have hV0 : V < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have hA0 : -|u|^(1/(2*m)) < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)
  have hAB : -|u|^(1/(2*m)) < V := by
    dsimp only [V]
    apply neg_lt_neg
    rw [abs_of_neg hu,abs_of_neg hb]
    exact Real.rpow_lt_rpow (by linarith only [hb]) (by linarith only [hub]) (by positivity)
  have hV : V ∈ J := ⟨hAB.le,le_rfl⟩
  have hSlice v (hv : v ∈ Icc u b) : (u,v) ∈ D0 :=
    ⟨hv.1,hv.2.trans_lt hb⟩
  obtain ⟨_,hg,_⟩ := rr64A_physicalChartJets hub hb hm0 garfExact_uniqueDiff
    ((garfExact_smooth c).2.of_le (by norm_num)) hSlice
  have hO := rr64A_garfinkleChartScalarBounds hc hm hmN hub hb V hV
  have hN : 1 ≤ 2*N := by linarith only [hm,hmN]
  have hN1 : 2*N ≤ 5*(2*N)^3 := calc
    _ ≤ (2*N)*(2*N)^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hN)
    _ ≤ _ := by rw [show (2*N)*(2*N)^2 = (2*N)^3 by ring]; linarith only [show 0 ≤ (2*N)^3 by positivity]
  have hN2 : 2*(2*N)^2 ≤ 5*(2*N)^3 := calc
    _ ≤ 2*(2*N)^2*(2*N) := le_mul_of_one_le_right (by positivity) hN
    _ ≤ _ := by rw [show 2*(2*N)^2*(2*N) = 2*(2*N)^3 by ring]; linarith only [show 0 ≤ (2*N)^3 by positivity]
  have hG : |iteratedDerivWithin k g J V| ≤ 5*(2*N)^3*(X^(-1/2:ℝ)*W^(m-k)) := by
    have hW : W = -V := abs_of_neg hV0
    have hExpand {t q : ℝ} (ht : t ≤ 5*(2*N)^3) :
        t*X^(-1/2:ℝ)*W^q ≤ 5*(2*N)^3*(X^(-1/2:ℝ)*W^q) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (by positivity)
    interval_cases k
    · rw [iteratedDerivWithin_one,Nat.cast_one]
      exact (by simpa only [hW] using hO.1 : |derivWithin g J V| ≤ 2*N*X^(-1/2:ℝ)*W^(m-1)) |>.trans
        (hExpand hN1)
    · norm_num only [Nat.cast_ofNat]
      have h2 : |iteratedDerivWithin 2 g J V| ≤ 2*(2*N)^2*X^(-1/2:ℝ)*W^(m-2) := by
        simpa only [hW] using hO.2.1
      simpa only [neg_div] using h2.trans (hExpand hN2)
    · simpa only [hW,mul_assoc,Nat.cast_ofNat] using hO.2.2
  have hk' : (k : ℕ∞) ≤ 3 := by exact_mod_cast hk3
  have hDiff : iteratedDerivWithin k (f-g) J V =
      iteratedDerivWithin k f J V-iteratedDerivWithin k g J V :=
    iteratedDerivWithin_sub hV (uniqueDiffOn_Icc hAB)
      ((hf.of_le (by exact_mod_cast hk')).contDiffWithinAt hV)
      ((hg.of_le (by exact_mod_cast hk')).contDiffWithinAt hV)
  rw [hDiff] at hErr
  let w := X^(-1/2:ℝ)*W^(m-k)
  have hErr' : |iteratedDerivWithin k f J V-iteratedDerivWithin k g J V| ≤ A*w :=
    hErr.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (abs_nonneg u) hu1 hμ))
  have hTriangle := abs_sub_le (iteratedDerivWithin k f J V) (iteratedDerivWithin k g J V) 0
  simp only [sub_zero] at hTriangle
  exact hTriangle.trans ((add_le_add hErr' hG).trans_eq (by dsimp [w]; ring))


/-- RR-64-A (C1). On a matching fibre the two-sided radius comparison
removes the square-root weight in the scalar remainder and then gives
the weighted scalar size as well. -/
theorem rr64A_scalarChartBoundsOfWeightedRemainder
    {c m N u b A μ R : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hc : |c| ≤ 1) (hm : 1 ≤ m) (hmN : m ≤ N)
    (hub : u < b) (hb : b < 0) (hu1 : |u| ≤ 1) (hA : 0 ≤ A) (hμ : 0 ≤ μ)
    (hk : 1 ≤ k) (hk3 : k ≤ 3) (hRlo : |u|/8 ≤ R) (hRhi : R ≤ |u|) :
    let V := -|b|^(1/(2*m))
    let J := Icc (-|u|^(1/(2*m))) V
    let g := fun W => phi c (u,outgoingPowerInverse m W)
    let X := |u|
    let W := |V|
    let C := Real.sqrt 8*A+5*(2*N)^3
    ContDiffOn ℝ 3 f J →
    Real.sqrt R*|iteratedDerivWithin k (f-g) J V| ≤ A*W^(m-k)*X^μ →
    |iteratedDerivWithin k f J V| ≤ C*X^(-1/2:ℝ)*W^(m-k) ∧
    Real.sqrt R*|iteratedDerivWithin k f J V| ≤ C*W^(m-k) := by
  intro V J g X W C hf hErr
  have hu := hub.trans hb
  have hX : 0 < X := abs_pos.mpr hu.ne
  have hInv : X^(-1/2:ℝ) = (Real.sqrt X)⁻¹ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hX.le,neg_div]
  have hLower : Real.sqrt X ≤ Real.sqrt 8*Real.sqrt R := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
    exact Real.sqrt_le_sqrt (by linarith only [hRlo])
  have hA' : 0 ≤ Real.sqrt 8*A := by positivity
  have hUnweighted : |iteratedDerivWithin k (f-g) J V| ≤
      (Real.sqrt 8*A)*(X^(-1/2:ℝ)*W^(m-k))*X^μ := by
    have hUpper : Real.sqrt X*|iteratedDerivWithin k (f-g) J V| ≤
        Real.sqrt 8*(A*W^(m-k)*X^μ) := calc
      _ ≤ (Real.sqrt 8*Real.sqrt R)*|iteratedDerivWithin k (f-g) J V| :=
        mul_le_mul_of_nonneg_right hLower (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hErr (Real.sqrt_nonneg _)
    rw [mul_comm (Real.sqrt X)] at hUpper
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hX)).2 at hUpper
    refine hUpper.trans_eq ?_
    rw [hInv,div_eq_mul_inv]
    ring
  have hValue := rr64A_scalarChartBoundOfRemainder hc hm hmN hub hb hu1 hA' hμ hk hk3 hf hUnweighted
  refine ⟨hValue,?_⟩
  calc
    _ ≤ Real.sqrt X*(C*X^(-1/2:ℝ)*W^(m-k)) :=
      mul_le_mul (Real.sqrt_le_sqrt hRhi) hValue (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [hInv]
      field_simp [Real.sqrt_ne_zero'.2 hX]

end CriticalCollapse.RrChainB
