module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripBondiCurveWeight

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set Elem NCData RrChainA RrChainC Rrx294

/-- RIIE1-E (E4), RR-64-B-C23 §6.2. The inverse matching time absorbs
the negative half power in the third outgoing rows while retaining a
half power of the corrected outgoing coordinate. -/
theorem firstStrip_bondiSharpCurveWeight {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ K ≥ 1, ∀ eps ∈ Ioc (0 : ℝ) (1/3184), ∀ uIn ∈ Ico (-1) (0 : ℝ),
      let c := b0c n
      let a := (cEps c eps)^2
      let m := firstStripIndex c eps
      0 ≤ a ∧ a < 1 ∧ (7/2:ℝ) ≤ m ∧ m ≤ n ∧
      ∀ p ∈ firstStrip c Λ uIn eps, ∀ W ∈ Ioc (0:ℝ) 1,
        W ≤ 2*|firstStripPowerV c eps p.2| →
        let T := |inverseEpsilonCurve c Λ eps p.2|
        0 < T ∧ W^(m-2)*T^(-(1/2):ℝ) ≤ K*W^(1/2:ℝ) := by
  obtain ⟨_,_,H₀⟩ := firstStrip_bondiCurveWeight hn hΛ
  obtain ⟨lo,hlo,hi,hhi,hCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  let K := (2:ℝ)^(n:ℝ)*max 1 hi
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg n)) (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro eps he uIn hu c a m
  have heWide : eps ∈ Ioc (0:ℝ) (1/128) := ⟨he.1,he.2.trans (by norm_num)⟩
  obtain ⟨ha,ha₁,_,hmN,hCurve⟩ := H₀ eps heWide uIn hu
  have hc := b0c_sq_eq n hn
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hcLow : (7/8:ℝ) ≤ c^2 := by
    change c^2 = _ at hc
    rw [hc]
    apply (le_div_iff₀ (by positivity : 0 < 2*(n:ℝ))).2
    linarith only [hnR]
  have hE : (3183/3184:ℝ) ≤ 1-eps := by linarith only [he.2]
  have haLow : (87/100:ℝ) ≤ a := calc
    _ ≤ (3183/3184:ℝ)^2*(7/8) := by norm_num
    _ ≤ (1-eps)^2*c^2 := mul_le_mul (pow_le_pow_left₀ (by norm_num) hE 2)
      hcLow (by norm_num) (sq_nonneg _)
    _ = a := by simp only [a,cEps,mul_pow]
  have hm : m = 1/(2*(1-a)) := rfl
  have hgap : 0 < 1-a := sub_pos.mpr ha₁
  have hmLo : (7/2:ℝ) ≤ m := by
    rw [hm,le_div_iff₀ (by positivity)]
    linarith only [haLow]
  refine ⟨ha,ha₁,hmLo,hmN,?_⟩
  intro p hp W hW hLabel T
  obtain ⟨hT,hT₁,_⟩ := hCurve p hp W hW.1.le hLabel
  refine ⟨hT,?_⟩
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 87/100).trans_le haLow)
  have hv : p.2 < 0 := hp.2.trans_lt (vCurveEps_neg c Λ eps _ hΛ hce (uEps_neg he.1))
  obtain ⟨_,hInv⟩ := rr64bW_inverseCurve hΛ hce hv
  let k := curveCoeffEps c Λ eps
  let s := 5*a-4
  have hs : 0 ≤ s := by dsimp [s]; linarith only [haLow]
  have hs₁ : s ≤ 1 := by dsimp [s]; linarith only [ha₁]
  have hExp : 1/(2*m)*(2*m-5) = s := by
    rw [hm]
    dsimp [s]
    field_simp [hgap.ne']
    ring
  have hV : |p.2| = k*T^(a+2) := by
    have hEq := rrP_curveFormula (Λ := Λ) hce (inverseEpsilonCurve c Λ eps p.2)
    rw [hInv] at hEq
    rw [abs_of_neg hv,hEq,neg_neg]
  have hPow : |firstStripPowerV c eps p.2|^(2*m-5) = |p.2|^s := by
    unfold firstStripPowerV
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _),hExp]
  obtain ⟨hkLo,hkHi⟩ := hCoeff c eps hc he.1.le (he.2.trans (by norm_num))
  have hk : 0 ≤ k := hlo.le.trans hkLo
  have hkPow : k^s ≤ max 1 hi := calc
    _ ≤ (max 1 hi)^s := Real.rpow_le_rpow hk (hkHi.trans (le_max_right _ _)) hs
    _ ≤ (max 1 hi)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hs₁
    _ = _ := Real.rpow_one _
  have hExponent : 1 ≤ (a+2)*s := by
    have hprod := mul_le_mul (show (87/100:ℝ)+2 ≤ a+2 by linarith only [haLow])
      (show 5*(87/100:ℝ)-4 ≤ s by dsimp [s]; linarith only [haLow])
      (by norm_num) (by linarith only [haLow])
    linarith only [hprod]
  have hTPow : T^((a+2)*s) ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hT hT₁ hExponent
  have hBound : W^(2*m-5) ≤ K^2*T := calc
    _ ≤ (2*|firstStripPowerV c eps p.2|)^(2*m-5) :=
      Real.rpow_le_rpow hW.1.le hLabel (by linarith only [hmLo])
    _ = (2:ℝ)^(2*m-5)*(k^s*T^((a+2)*s)) := by
      rw [Real.mul_rpow (by norm_num) (abs_nonneg _),hPow,hV,Real.mul_rpow hk (by positivity),
        Real.rpow_mul hT.le]
    _ ≤ K^2*T := by
      have h2 : (2:ℝ)^(2*m-5) ≤ ((2:ℝ)^(n:ℝ))^2 := by
        rw [← Real.rpow_two,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hmN])
      have hmHi : max 1 hi ≤ (max 1 hi)^2 := by
        nlinarith only [le_max_left (1:ℝ) hi, sq_nonneg (max 1 hi-1)]
      dsimp only [K]
      rw [mul_pow,mul_assoc]
      exact mul_le_mul h2 (mul_le_mul (hkPow.trans hmHi) hTPow (by positivity) (by positivity))
        (by positivity) (by positivity)
  have hSquare : (W^(m-5/2)*T^(-(1/2):ℝ))^2 ≤ K^2 := by
    rw [mul_pow,← Real.rpow_two,← Real.rpow_mul hW.1.le,← Real.rpow_two (T^(-(1/2):ℝ)),
      ← Real.rpow_mul hT.le]
    rw [show (m-5/2)*2 = 2*m-5 by ring,show (-(1/2):ℝ)*2 = -1 by norm_num,
      Real.rpow_neg_one]
    exact (mul_inv_le_iff₀ hT).mpr hBound
  have hRoot : W^(m-5/2)*T^(-(1/2):ℝ) ≤ K :=
    (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg hW.1.le _) (Real.rpow_nonneg hT.le _))
      (zero_le_one.trans hK)).mp hSquare
  calc
    _ = (W^(m-5/2)*T^(-(1/2):ℝ))*W^(1/2:ℝ) := by
      rw [mul_right_comm,← Real.rpow_add hW.1,show m-5/2+1/2 = m-2 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right hRoot (Real.rpow_nonneg hW.1.le _)

end CriticalCollapse.EpsChainB
