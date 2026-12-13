module

public import CriticalCollapse.Proofs.RrChainE.FirstStripCoefficientBounds

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.5).
The radius and scalar estimates bound the drift and each of the three
forcing terms used in the first-strip energy argument. The outgoing
weight is converted from the original label to the common chart. -/
theorem rr64c1_pointwiseBulk
    {a n theta w y eps A r rE ru ruE rv rvE delta mu p q : ℝ}
    (hw : 0 < w) (hw₁ : w ≤ 1) (hy : 0 < y) (hyw : y^(2*n) ≤ w)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (ht : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (hA : 1 ≤ A) (he : eps ∈ Set.Icc (0 : ℝ) 1)
    (hr : 0 < r) (hrE : 0 < rE)
    (hR : r⁻¹ ≤ A*w^(-1 : ℝ)) (hRE : rE⁻¹ ≤ A*w^(-1 : ℝ))
    (hR₀ : |r-w/2| ≤ A*w^(a+2)) (hU₀ : |ru+1/2| ≤ A*w^2)
    (hRU : |ru| ≤ A)
    (hDR : |rE-r| ≤ A*eps*w^(a+2-theta))
    (hDU : |ruE-ru| ≤ A*eps*w^(2-theta))
    (hV : |rv| ≤ A*(y^(2*n-1)+w^(a+2)))
    (hExp : Real.exp delta ≤ A) (hLog : |Real.exp delta-1| ≤ A*eps*w^(-theta))
    (hMu : |mu⁻¹| ≤ A) (hMuDiff : |mu⁻¹-1| ≤ A*eps*(y^(2*n))^(-theta))
    (hMu₀ : 0 < mu) (hChart : mu*rvE = Real.exp delta*rv)
    (hp : |p| ≤ A*(y^(n-1)*w^(-1/2 : ℝ)+w^(a+1)))
    (hq : |q| ≤ A*w^(-1 : ℝ)) :
    let L := 8*A^6
    let au := ru/r
    let auE := ruE/rE
    let bv := rv/r
    let bvE := mu*(rvE/rE)
    let bu := rvE/rE
    let G := -(1-eps)*((auE-au)*p+(bvE-bv)*q)
    let F₂ := -(1-eps)*((bu-bv)*q)
    let F₃ := -(1-eps)*((auE*mu⁻¹-au)*p)
    (|-auE-1/w| ≤ L*w^(a-theta) ∧
     |bvE| ≤ L*(y^(2*n-1)+w^(a+2))/w ∧
     |auE*mu⁻¹| ≤ L*w^(-1 : ℝ)) ∧
    (|G| ≤ L*|eps| *(w^(a-theta)*(y^(n-1)*w^(-1/2 : ℝ)+w^(a+1))+
          w^(-2-theta)*(y^(2*n-1)+w^(a+2))) ∧
     |F₂| ≤ L*|eps| *y^(-2*n*theta)*(y^(2*n-1)*w^(-2-theta)+w^(a-theta)) ∧
     |F₃| ≤ L*|eps| *y^(-2*n*theta)*(y^(n-1)*w^(-3/2-theta)+w^(a-theta))) := by
  intro L au auE bv bvE bu G F₂ F₃
  let C := 4*A^5
  let S := y^(2*n-1)+w^(a+2)
  let f := y^(n-1)*w^(-1/2 : ℝ)+w^(a+1)
  let z := y^(-2*n*theta)
  have hA₀ : 0 ≤ A := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hz : 0 ≤ z := Real.rpow_nonneg hy.le _
  have hPow {b c : ℝ} (h : b ≤ c) : w^c ≤ w^b :=
    Real.rpow_le_rpow_of_exponent_ge hw hw₁ h
  have hzEq : (y^(2*n))^(-theta) = z := by
    rw [← Real.rpow_mul hy.le]
    congr 1
    ring
  have hwz : w^(-theta) ≤ z := by
    rw [← hzEq]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hy _) hyw (neg_nonpos.mpr ht)
  have hzOne : 1 ≤ z := (show 1 ≤ w^(-theta) by simpa only [Real.rpow_zero] using
    (hPow (b := -theta) (c := 0) (neg_nonpos.mpr ht))).trans hwz
  have he₀ : 0 ≤ eps := he.1
  have hAbsE := abs_of_nonneg he.1
  have hBv : bvE = Real.exp delta*rv/rE := by
    dsimp only [bvE]
    rw [← mul_div_assoc, hChart]
  have hBu : mu⁻¹*bvE = bu := by
    dsimp only [bvE,bu]
    rw [← mul_assoc, inv_mul_cancel₀ hMu₀.ne', one_mul]
  have hCoeffs :=
    rr64c1_coefficientBounds (eps := eps) (ruE := ruE) (mu := mu) (S := S) (v := y^(2*n))
      hw hw₁ (Real.rpow_pos_of_pos hy _) (show -1 ≤ a by linarith)
      ha₁ ht hS hA (by simpa only [hAbsE] using he.2) hr hrE hR hRE hR₀ hU₀ hRU
      (by simpa only [hAbsE] using hDR) (by simpa only [hAbsE] using hDU)
      hV hExp (by simpa only [hAbsE] using hLog) hMu
      (by simpa only [hAbsE] using hMuDiff)
  obtain ⟨hd,hb,hbd,hbu,hu,hud⟩ := hCoeffs
  change |-auE-1/w| ≤ _ at hd
  rw [← hBv] at hb hbd hbu
  rw [hBu, hzEq, hAbsE] at hbu
  rw [hzEq,hAbsE] at hu
  rw [hAbsE] at hbd hud
  have hPowers : 2*A^3 ≤ L ∧ C ≤ L ∧ 2*C*A = L := by
    have hp₃₆ : A^3 ≤ A^6 := pow_le_pow_right₀ hA (by decide)
    have hp₅₆ : A^5 ≤ A^6 := pow_le_pow_right₀ hA (by decide)
    dsimp [C,L]
    refine ⟨by linarith [pow_nonneg hA₀ 6],by linarith [pow_nonneg hA₀ 6],by ring⟩
  have hLead : |auE*mu⁻¹| ≤ (2*A^3)*w^(-1 : ℝ) := by
    have hDiff : |ruE-ru| ≤ A := by
      refine hDU.trans ?_
      have h := mul_le_mul ((mul_le_mul_of_nonneg_left he.2 hA₀))
        (by simpa only [Real.rpow_zero] using (hPow (b := 0) (c := 2-theta) (by linarith)))
        (Real.rpow_nonneg hw.le _) (by positivity)
      simpa only [mul_one] using h
    have hRuE : |ruE| ≤ 2*A := by
      have h := (abs_add_le (ruE-ru) ru).trans (add_le_add hDiff hRU)
      rwa [sub_add_cancel, ← two_mul] at h
    dsimp only [auE]
    rw [abs_mul,abs_div,abs_of_pos hrE,div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul hRuE hRE (inv_nonneg.mpr hrE.le) (by positivity))
      hMu (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hG := (rr64c1_forcingWithRadiusWeight (n := n) (w := w)
    (v := y^(2*n)) (y := y) (A := C) (B := A) (M := 2*A^3) (P := 0)
    hw hw₁ (Real.rpow_pos_of_pos hy _) hy (show -1 ≤ a by linarith) he hC
    hud hbd (by rw [hzEq]; exact hu) (by rw [hzEq,hBu]; exact hbu)
    hLead hp hq).1
  have hCA : C*A ≤ L := by linarith [mul_nonneg hC hA₀, hPowers.2.2]
  have hScale : |-(1-eps)| ≤ 1 := by rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr he.2)]; linarith [he.1]
  have hMul {g x gBound xBound : ℝ} (hg : |g| ≤ gBound) (hx : |x| ≤ xBound) :
      |-(1-eps)*(g*x)| ≤ gBound*xBound := by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right hScale (by positivity)).trans
      ((one_mul _).trans_le (mul_le_mul hg hx (abs_nonneg _) ((abs_nonneg _).trans hg)))
  have hAdd : w^(-theta)+z ≤ 2*z := by linarith
  have hF₂ : |F₂| ≤ L*eps*z*(y^(2*n-1)*w^(-2-theta)+w^(a-theta)) := by
    refine (hMul hbu hq).trans ?_
    calc
      _ ≤ (C*eps*(2*z)*S*w^(-1 : ℝ))*(A*w^(-1 : ℝ)) := by
        gcongr
      _ = L*eps*z*(S*w^(-2 : ℝ)) := by
        rw [← hPowers.2.2, show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hw]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp only [S]
        rw [add_mul, ← Real.rpow_add hw, show a+2+(-2)=a by ring]
        exact add_le_add (mul_le_mul_of_nonneg_left (hPow (by linarith)) (by positivity))
          (hPow (by linarith))
  have hSum : w^(a-theta)+w^(-1 : ℝ)*z ≤ 2*z*w^(-3/2+1/2-theta) := by
    rw [show (-3/2+1/2-theta : ℝ) = -1-theta by ring]
    have hFirst : w^(a-theta) ≤ z*w^(-1-theta) :=
      (hPow (by linarith)).trans (le_mul_of_one_le_left (by positivity) hzOne)
    have hSecond : w^(-1 : ℝ)*z ≤ z*w^(-1-theta) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hPow (by linarith)) hz
    linarith only [hFirst,hSecond]
  have hF₃ : |F₃| ≤ L*eps*z*(y^(n-1)*w^(-3/2-theta)+w^(a-theta)) := by
    refine (hMul hu hp).trans ?_
    calc
      _ ≤ C*eps*(2*z*w^(-3/2+1/2-theta))*(A*f) := by
        gcongr
      _ = L*eps*z*(y^(n-1)*w^(-3/2-theta)+w^(a-theta)) := by
        rw [← hPowers.2.2]
        dsimp only [f]
        rw [show (-3/2-theta : ℝ) = (-3/2+1/2-theta)+(-1/2) by ring,
            show a-theta = (-3/2+1/2-theta)+(a+1) by ring,
            Real.rpow_add hw (-3/2+1/2-theta) (-1/2),
            Real.rpow_add hw (-3/2+1/2-theta) (a+1)]
        ring
  rw [hAbsE]
  refine ⟨⟨hd.trans (mul_le_mul_of_nonneg_right hPowers.2.1 (by positivity)), ?_,
    hLead.trans (mul_le_mul_of_nonneg_right hPowers.1 (by positivity))⟩, ?_,hF₂,hF₃⟩
  · rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPowers.2.1 hS)
      (by positivity))
  · exact hG.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA he.1)
      (by positivity))

end CriticalCollapse.RrChainE
