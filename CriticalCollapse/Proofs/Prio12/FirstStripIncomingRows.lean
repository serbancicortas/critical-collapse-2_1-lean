module

public import CriticalCollapse.Proofs.Prio12.FirstStripIncomingLinear

@[expose] public section

namespace CriticalCollapse.Prio12

open Set

/-- RR64B-CLOSE §3.3, rows 10 and 13 (L.1672 and L.1678).
The singular part of row 13 uses the actual matching endpoint. The
regular parts use the initial endpoint in the same incoming slice. -/
theorem strip2B_realFirstStripIncomingLinearRows {n Kmax : ℝ} (hKmax : 1 ≤ Kmax) :
    ∀ {uIn uE K m a δ : ℝ}, uE < 0 → 0 < K → K ≤ Kmax →
    (15 : ℝ)/4 ≤ m → m ≤ n → 2*m*(1-a) = 1 →
    ∀ {p : ℝ × ℝ} {f : ℝ × ℝ → ℝ},
    let α := a*(a+1)
    let β := 2-α
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    let D := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
    p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ VC uE} →
    |p.1| ≤ 1 → ContinuousOn f D →
    (∀ w ∈ Icc (VC p.1) p.2, (∫ s in p.1..uC w, |s|^a*(f (s,w))^2) ≤ |p.1|^δ) →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^(2*a-1/2)*|w|^(m-1)*|f (s,w)|) ≤
      Kmax^(2*n)*|p.1|^(δ/2+2*a+1) ∧
    ((∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^(a-α)*|w|^(2*m-1)*|f (s,w)|) +
      (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^(2*a+2-α)*|f (s,w)|)) ≤
      4*Kmax^(2*n)*|p.1|^((δ+3*a+5-2*α)/2) := by
  intro uIn uE K m a δ huE hK hKK hm hmn ha p f α β VC uC D hp hp1 hf hA
  have hm0 : 0 < m := by linarith
  have hsmall : 1-a = 1/(2*m) := by
    apply (eq_div_iff (by positivity : 2*m ≠ 0)).mpr
    nlinarith only [ha]
  have haL : 4/5 ≤ a := by
    have h : 1-a ≤ 1/5 := by
      rw [hsmall,div_le_iff₀ (by positivity : 0 < 2*m)]
      linarith
    linarith
  have hβeq : β = (1-a)*(a+2) := by dsimp [β,α]; ring
  have hβ : 0 < β := by
    rw [hβeq,hsmall]
    exact mul_pos (by positivity) (by linarith only [haL])
  have hβm : 2*m*β = a+2 := by rw [hβeq,← mul_assoc,ha,one_mul]
  have hαU : α ≤ 2 := by dsimp [β] at hβ; linarith
  have hαL : 7/5 ≤ α := by dsimp [α]; nlinarith only [haL,sq_nonneg (a-4/5)]
  have hsneg : a-2*α < -1 := by
    dsimp [α]
    nlinarith only [haL,sq_nonneg (a-4/5)]
  have hsden : (1:ℝ)/8 ≤ -(a-2*α)-1 := by
    dsimp [α]
    nlinarith only [haL,sq_nonneg (a-4/5)]
  have hp0 : 0 < |p.1| := abs_pos.mpr (hp.2.1.trans_lt huE).ne
  have hcurve (w : ℝ) (hw : w ∈ Icc (VC p.1) p.2) :
      uC w ∈ Icc p.1 uE ∧ VC (uC w) = w := by
    obtain ⟨t,⟨ht,he⟩,_⟩ := EpsChainB.realFirstStrip_matchingPoint huE hK hβ
      (p := (p.1,w)) ⟨hp.1,hp.2.1,hw.1,hw.2.trans hp.2.2.2⟩
    have h := strip2B_realFirstStripMatchingTime hK hβ (ht.2.trans_lt huE) he
    change uC w = t at h
    rw [h]
    exact ⟨ht,he⟩
  have htop := hcurve p.2 ⟨hp.2.2.1,le_rfl⟩
  have hmono : StrictMonoOn VC (Iio (0 : ℝ)) := by
    intro x hx y hy hxy
    have hab : |y| < |x| := by rw [abs_of_neg hx,abs_of_neg hy]; linarith
    exact neg_lt_neg (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg y) hab hβ) hK)
  have hseg (w : ℝ) (hw : w ∈ Icc (VC p.1) p.2) :
      ContinuousOn (fun s => f (s,w)) (Icc p.1 (uC w)) := by
    have hwC := hcurve w hw
    have hw0 : uC w ∈ Iio (0 : ℝ) := hwC.1.2.trans_lt huE
    have ht0 : uC p.2 ∈ Iio (0 : ℝ) := htop.1.2.trans_lt huE
    have hle := (hmono.le_iff_le hw0 ht0).mp (by rw [hwC.2,htop.2]; exact hw.2)
    apply hf.comp (continuous_id.prodMk continuous_const).continuousOn
    intro s hs
    have hs0 : s ∈ Iio (0 : ℝ) := hs.2.trans_lt hw0
    exact ⟨⟨hs.1,hs.2.trans hle⟩,hwC.2 ▸ hmono.monotoneOn hs0 hw0 hs.2,hw.2⟩
  have hregular {b : ℝ} (hb : 1 ≤ 2*b-a+1)
      (w : ℝ) (hw : w ∈ Icc (VC p.1) p.2) :
      (∫ s in p.1..uC w, |s|^b*|f (s,w)|) ≤ |p.1|^(δ/2+(2*b-a+1)/2) := by
    have ht : uC w < 0 := (hcurve w hw).1.2.trans_lt huE
    have hmon := (RiiEps.negative_power_integral_upper (a := p.1) (b := uC w)
      (p := 2*b-a) (by linarith) ht.le).trans
        (div_le_self (Real.rpow_nonneg (neg_nonneg.mpr (hp.2.1.trans_lt huE).le) _) hb)
    rw [← abs_of_neg (hp.2.1.trans_lt huE)] at hmon
    have H := strip2B_firstStripIncomingLinearSlice (hcurve w hw).1.1 ht
      (hseg w hw) (hA w hw) hmon
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp0.le,
      ← Real.rpow_mul hp0.le,← Real.rpow_add hp0] at H
    simpa only [div_eq_mul_inv,one_div,one_mul] using H
  let e := (a+1-2*α)/2
  have hsingular (w : ℝ) (hw : w ∈ Icc (VC p.1) p.2) :
      (∫ s in p.1..uC w, |s|^(a-α)*|f (s,w)|) ≤ 3*|p.1|^(δ/2)*|uC w|^e := by
    have ht := (hcurve w hw).1
    have ht0 : uC w < 0 := ht.2.trans_lt huE
    have hmon := RiiEps.negative_power_integral_lower_endpoint ht.1 ht0 hsneg
    have hM : (∫ s in p.1..uC w, (-s)^(2*(a-α)-a)) ≤ 9*|uC w|^(2*e) := by
      rw [show 2*(a-α)-a = a-2*α by ring]
      apply hmon.trans
      rw [← abs_of_neg ht0,show a-2*α+1 = 2*e by dsimp [e]; ring,
        div_le_iff₀ (by linarith : 0 < -(a-2*α)-1)]
      nlinarith only [mul_nonneg (Real.rpow_nonneg (abs_nonneg (uC w)) (2*e))
        (show 0 ≤ 9*(-(a-2*α)-1)-1 by linarith)]
    have H := strip2B_firstStripIncomingLinearSlice ht.1 ht0
      (hseg w hw) (hA w hw) hM
    have hsqrt : Real.sqrt (9*|uC w|^(2*e)) = 3*|uC w|^e := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 9),Real.sqrt_eq_rpow (|uC w|^(2*e)),
        ← Real.rpow_mul (abs_nonneg (uC w)),show 2*e*(1/2) = e by ring]
      norm_num
    rw [hsqrt, Real.sqrt_eq_rpow,← Real.rpow_mul hp0.le,← mul_assoc,mul_comm (|p.1|^(δ*(1/2)))] at H
    simpa only [div_eq_mul_inv,one_div,one_mul] using H
  have hβ' : β = 2-α := rfl
  have hE10 : δ/2+3*a/2+0+β*(m-1+1) = δ/2+2*a+1 := by linarith only [hβm]
  have hE13 : δ/2+e+β*(2*m-1+1) = (δ+3*a+5-2*α)/2 := by
    dsimp [e]; linarith only [hβm]
  have hd13 : 1 ≤ 2*m-1+e/β+1 := by
    have hh : 1 ≤ (a+2+e)/β := by
      apply (le_div_iff₀ hβ).2
      dsimp [e]; linarith only [hβ',haL,hαL,hαU]
    have heq : 2*m-1+e/β+1 = (a+2+e)/β := by
      apply (eq_div_iff hβ.ne').mpr
      calc
        _ = 2*m*β+e := by field_simp; ring
        _ = _ := by rw [hβm]
    rwa [heq]
  have hcap {b : ℝ} (hb : 0 ≤ b) (hbn : b ≤ 2*n) : K^b ≤ Kmax^(2*n) :=
    (Real.rpow_le_rpow hK.le hKK hb).trans (Real.rpow_le_rpow_of_exponent_le hKmax hbn)
  have H10 := strip2B_realFirstStripIntegrateIncomingLinear huE hK hβ
    (a := 2*a-1/2) (b := m-1) (e := 0) (δ := δ/2+3*a/2)
    (by simp only [zero_div,add_zero]; linarith) (C := 1) zero_le_one hp hf (by
      intro w hw
      simpa only [one_mul,Real.rpow_zero,mul_one,
        show (2*(2*a-1/2)-a+1)/2 = 3*a/2 by ring] using hregular (b := 2*a-1/2)
          (by linarith) w hw)
  have H13 := strip2B_realFirstStripIntegrateIncomingLinear huE hK hβ
    (a := a-α) (b := 2*m-1) (e := e) (δ := δ/2)
    (by linarith only [hd13]) (C := 3) (by norm_num) hp hf hsingular
  have H13' := strip2B_realFirstStripIntegrateIncomingLinear huE hK hβ
    (a := 2*a+2-α) (b := 0) (e := 0) (δ := (δ+3*a+5-2*α)/2)
    (by simp) (C := 1) zero_le_one hp hf (by
      intro w hw
      simpa only [one_mul,Real.rpow_zero,mul_one,
        show δ/2+(2*(2*a+2-α)-a+1)/2 = (δ+3*a+5-2*α)/2 by ring] using
        hregular (b := 2*a+2-α) (by linarith) w hw)
  rw [hE10] at H10
  simp only [one_mul,zero_div,add_zero,sub_add_cancel] at H10
  rw [hE13,sub_add_cancel] at H13
  have hc13 : 3*K^(2*m)/(2*m-1+e/β+1) ≤ 3*Kmax^(2*n) :=
    (div_le_self (by positivity) hd13).trans
      (mul_le_mul_of_nonneg_left (hcap (by linarith) (by linarith)) (by norm_num))
  simp only [one_mul,zero_div,add_zero,zero_add,Real.rpow_zero,Real.rpow_one,
    mul_one,div_one] at H13'
  have hTail := Real.rpow_le_rpow_of_exponent_ge hp0 hp1
    (show (δ+3*a+5-2*α)/2 ≤ (δ+3*a+5-2*α)/2+β by linarith)
  have h10 := H10.trans (mul_le_mul_of_nonneg_right
    ((div_le_self (by positivity) (by linarith : 1 ≤ m)).trans (hcap (by linarith) (by linarith)))
    (by positivity))
  have h13 := H13.trans (mul_le_mul_of_nonneg_right hc13 (by positivity))
  have h13' := H13'.trans (mul_le_mul
    (by simpa only [Real.rpow_one] using hcap (b := 1) zero_le_one (by linarith))
    hTail (by positivity) (by positivity))
  refine ⟨h10,?_⟩
  calc
    _ ≤ (3*Kmax^(2*n))*|p.1|^((δ+3*a+5-2*α)/2) +
        Kmax^(2*n)*|p.1|^((δ+3*a+5-2*α)/2) := add_le_add h13 h13'
    _ = _ := by ring

end CriticalCollapse.Prio12
