module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RrChainC.WeightGeometry

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set Elem NCData RrChainA RrChainC Rrx294

/-- RIIE1-E (E4). For the actual real strip index, the corrected power
weight is bounded by a uniform multiple of the size of the inverse
matching label. The bound holds down to the terminal fibre. -/
theorem firstStrip_bondiCurveWeight {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ K ≥ 1, ∀ eps ∈ Ioc (0 : ℝ) (1/128), ∀ uIn ∈ Ico (-1) (0 : ℝ),
      let c := b0c n
      let a := (cEps c eps)^2
      let m := firstStripIndex c eps
      0 ≤ a ∧ a < 1 ∧ 3 ≤ m ∧ m ≤ n ∧
      ∀ p ∈ firstStrip c Λ uIn eps, ∀ W ≥ 0,
        W ≤ 2*|firstStripPowerV c eps p.2| →
        let T := |inverseEpsilonCurve c Λ eps p.2|
        0 < T ∧ T ≤ 1 ∧ W^(m-1) ≤ K*T := by
  obtain ⟨lo,hlo,hi,hhi,hCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  let K := (2:ℝ)^(n:ℝ)*max 1 hi
  have hK : 1 ≤ K := by
    apply one_le_mul_of_one_le_of_one_le
    · exact Real.one_le_rpow (by norm_num) (Nat.cast_nonneg n)
    · exact le_max_left _ _
  refine ⟨K,hK,?_⟩
  intro eps he uIn hu c a m
  have hc0 : c ≠ 0 := (b0Par_c_pos n hn).ne'
  have hce : cEps c eps ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by linarith only [he.2] : (1:ℝ) ≠ eps)) hc0
  have hc := b0c_sq_eq n hn
  obtain ⟨hcLo,hcHi⟩ := (b0Par_c_sq_mem n hn).1
  have haHi : a ≤ c^2 := (rrP_parameterShifts hcLo hcHi he.1.le
    (he.2.trans (by norm_num))).2.2.2.2.1
  have ha₁ : a < 1 := haHi.trans_lt hcHi
  have haLo : (6/7 : ℝ) ≤ a := by
    have hcLower : (7/8 : ℝ) ≤ c^2 := by
      have hx : (4:ℝ) ≤ n := by exact_mod_cast hn
      have hpos : 0 < 2*(n:ℝ) := by positivity
      have hInv : 1/(2*(n:ℝ)) ≤ 1/8 := by
        apply (div_le_div_iff₀ hpos (by norm_num : (0:ℝ) < 8)).2
        linarith
      have hSq := b0Par_c_sq n hn
      change c^2 = 1-1/(2*(n:ℝ)) at hSq
      linarith only [hInv,hSq]
    have hE : (127/128 : ℝ) ≤ 1-eps := by linarith only [he.2]
    have hSq : (127/128 : ℝ)^2 ≤ (1-eps)^2 :=
      pow_le_pow_left₀ (by norm_num) hE 2
    calc
      (6/7 : ℝ) ≤ (127/128 : ℝ)^2*(7/8) := by norm_num
      _ ≤ (1-eps)^2*c^2 := mul_le_mul hSq hcLower (by norm_num) (sq_nonneg _)
      _ = a := by simp only [a,cEps,mul_pow]
  have hd : 0 < 2*(1-a) := by linarith only [ha₁]
  have hm : m = 1/(2*(1-a)) := rfl
  have hm₃ : 3 ≤ m := by
    rw [hm,le_div_iff₀ hd]
    linarith only [haLo]
  have hmN : m ≤ n := by
    rw [hm,div_le_iff₀ hd]
    have hSq := b0Par_c_sq n hn
    have hn₀ : 0 < (n:ℝ) := zero_lt_three.trans_le (by exact_mod_cast (by omega : 3 ≤ n))
    have hInv : (n:ℝ)*(2*(1-c^2)) = 1 := by
      change c^2 = 1-1/(2*(n:ℝ)) at hSq
      rw [hSq]
      field_simp; ring
    linarith only [hInv,mul_le_mul_of_nonneg_left (show 2*(1-c^2) ≤ 2*(1-a) by linarith only [haHi]) hn₀.le]
  refine ⟨(by linarith only [haLo]),ha₁,hm₃,hmN,?_⟩
  intro p hp W hW hWPower T
  have huEnd := uEps_neg he.1
  have hpNeg : p.2 < 0 := hp.2.trans_lt (vCurveEps_neg c Λ eps _ hΛ hce huEnd)
  obtain ⟨hTN,hInv⟩ := rr64bW_inverseCurve hΛ hce hpNeg
  have hT : 0 < T := abs_pos.mpr hTN.ne
  have hT₁ : T ≤ 1 := by
    have hMono := rr64bW_curveStrictMono hΛ hce
    have hpTime : p.1 < 0 := hp.1.2.1.trans_lt huEnd
    have ht : p.1 ≤ inverseEpsilonCurve c Λ eps p.2 :=
      (hMono.le_iff_le hpTime.le hTN.le).mp (by rw [hInv]; exact hp.1.2.2.1)
    have ht' := hu.1.trans (hp.1.1.trans ht)
    dsimp only [T]
    rw [abs_of_neg hTN]
    linarith only [ht']
  refine ⟨hT,hT₁,?_⟩
  let k := curveCoeffEps c Λ eps
  let d := a-1/2
  have hd₀ : 0 ≤ d := by dsimp [d]; linarith only [haLo]
  have hd₁ : d ≤ 1 := by dsimp [d]; linarith only [ha₁]
  have hV : |p.2| = k*T^(a+2) := by
    have hCurve := (rrP_curveFormula (Λ := Λ) hce (inverseEpsilonCurve c Λ eps p.2))
    rw [hInv] at hCurve
    rw [abs_of_neg hpNeg,hCurve,neg_neg]
  have hExp : 1/(2*m)*(m-1) = d := by
    rw [hm]
    dsimp [d]
    have hne : 1-a ≠ 0 := by linarith only [ha₁]
    field_simp [hne]; ring
  have hPw : |firstStripPowerV c eps p.2|^(m-1) = |p.2|^d := by
    unfold firstStripPowerV
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),← Real.rpow_mul
      (abs_nonneg _),hExp]
  obtain ⟨hkLo,hkHi⟩ := hCoeff c eps hc he.1.le (he.2.trans (by norm_num))
  have hk : 0 ≤ k := hlo.le.trans hkLo
  have hkBound : k^d ≤ max 1 hi := by
    have hmax : 1 ≤ max 1 hi := le_max_left _ _
    calc
      k^d ≤ (max 1 hi)^d := Real.rpow_le_rpow hk (hkHi.trans (le_max_right _ _)) hd₀
      _ ≤ (max 1 hi)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hmax hd₁
      _ = max 1 hi := Real.rpow_one _
  have hExpT : 1 ≤ (a+2)*d := by
    have hProd := mul_le_mul (show (6/7 : ℝ)+2 ≤ a+2 by linarith only [haLo])
      (show (6/7 : ℝ)-1/2 ≤ d by dsimp [d]; linarith only [haLo])
      (by norm_num) (by linarith only [haLo])
    linarith only [hProd]
  have hTBound : T^((a+2)*d) ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hT hT₁ hExpT
  calc
    W^(m-1) ≤ (2*|firstStripPowerV c eps p.2|)^(m-1) :=
      Real.rpow_le_rpow hW hWPower (by linarith only [hm₃])
    _ = (2:ℝ)^(m-1)*(k^d*T^((a+2)*d)) := by
      rw [Real.mul_rpow (by norm_num) (abs_nonneg _),hPw,hV,Real.mul_rpow hk (by positivity),
        Real.rpow_mul hT.le]
    _ ≤ K*T := by
      unfold K
      rw [mul_assoc]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [hmN])) (mul_le_mul hkBound hTBound (by positivity)
        (by positivity)) (by positivity) (by positivity)

end CriticalCollapse.EpsChainB
