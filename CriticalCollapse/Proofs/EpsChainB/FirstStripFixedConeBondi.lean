module

public import CriticalCollapse.Proofs.RiiEps.RadialChart
public import CriticalCollapse.Proofs.RiiEps.RadialSize

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set

/-- RIIE1-E (E4), RR-64-B-C23 §2 (W4). The stronger matching-curve
power controls the singular factor in the third outgoing chart rows,
uniformly in the real perturbed index. -/
theorem firstStrip_fixedConeCurveWeight {W T K m : ℝ}
    (hW : 0 < W) (hT : 0 < T) (hT₁ : T ≤ 1) (hK : 1 ≤ K) (hm : 3 ≤ m)
    (hCurve : W^(m-1) ≤ K*T) :
    W^(m-2)*T^(-(1/2):ℝ) ≤ K := by
  let q := (m-2)/(m-1)
  have hm₁ : 0 < m-1 := by linarith
  have hq₁ : q ≤ 1 := (div_le_one hm₁).mpr (by linarith)
  have hq₂ : 1/2 ≤ q := (le_div_iff₀ hm₁).mpr (by linarith)
  have hq₀ : 0 ≤ q := (by norm_num : (0:ℝ) ≤ 1/2).trans hq₂
  have hExp : (m-1)*q = m-2 := by dsimp only [q]; field_simp
  have hp : W^(m-2) ≤ K*T^(1/2:ℝ) := calc
    _ = (W^(m-1))^q := by rw [← Real.rpow_mul hW.le,hExp]
    _ ≤ (K*T)^q := Real.rpow_le_rpow (by positivity) hCurve hq₀
    _ = K^q*T^q := Real.mul_rpow (zero_le_one.trans hK) hT.le
    _ ≤ _ := mul_le_mul
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK hq₁)
      (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hq₂) (by positivity) (zero_le_one.trans hK)
  calc
    _ ≤ K*T^(1/2:ℝ)*T^(-(1/2):ℝ) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = K := by rw [mul_assoc,← Real.rpow_add hT,add_neg_cancel,Real.rpow_zero,mul_one]

/-- RIIE1-E (E4), fixed incoming cone. The corrected radius and
weighted scalar rows on a closed chart side give the actual Bondi
datum and a common bound on all four radial jets. The radial image
and derivatives retain the closed endpoint domains. -/
theorem firstStrip_fixedConeBondiFromChartRows {U C κ K : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hC : 1 ≤ C) (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ M > 0, ∀ a m : ℝ, 0 ≤ a → a ≤ 1 → 3 ≤ m →
      ∀ l b : ℝ, l < b → ∀ r φ : ℝ → ℝ, ∀ T : ℝ → ℝ,
      let I := Icc l b
      ContDiffOn ℝ 3 r I → ContDiffOn ℝ 3 φ I →
      (∀ v ∈ I,
        let W := |v|
        let t := T v
        0 < W ∧ W ≤ 1 ∧ 0 < t ∧ t ≤ 1 ∧ W^(m-1) ≤ K*t ∧
        κ*U ≤ r v ∧ |φ v| ≤ C ∧
        κ*U^(a+2) ≤ derivWithin r I v ∧
        |iteratedDerivWithin 2 r I v| ≤ C*(U^(2*a+3)+U^(a+2)*W^(m-1)*t^(-(1/2):ℝ)+W^(2*m-2)) ∧
        |iteratedDerivWithin 3 r I v| ≤ C*(U^(3*a+4)+U^(a+2)*W^(m-2)*t^(-(1/2):ℝ)+W^(2*m-3)) ∧
        |Real.sqrt (r v)*derivWithin φ I v| ≤ C*(U^(a+3/2)+W^(m-1)) ∧
        |Real.sqrt (r v)*iteratedDerivWithin 2 φ I v| ≤ C*(U^(2*a+5/2)+W^(m-2)) ∧
        |Real.sqrt (r v)*iteratedDerivWithin 3 φ I v| ≤
          C*(U^(3*a+7/2)+W^(m-3)+U^(a+3/2)*W^(m-2)*t^(-(1/2):ℝ))) →
      let J := Icc (r l) (r b)
      let f := φ ∘ Function.invFunOn r I
      ContDiffOn ℝ 3 f J ∧
      ∀ j : ℕ, j ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin j f J ρ| ≤ M := by
  let A := C*(2+K)*(1+(Real.sqrt (κ*U))⁻¹)
  let d := κ*U^3
  let M := C+1+A/d+(A/d^2+A^2/d^3)+(A/d^3+4*A^2/d^4+3*A^3/d^5)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨M,by dsimp only [M]; positivity,?_⟩
  intro a m ha ha₁ hm l b hlb r φ T I hr hφ hrows J f
  have hlower (v : ℝ) (hv : v ∈ I) : d ≤ derivWithin r I v := by
    have H := Real.rpow_le_rpow_of_exponent_ge hU hU₁ (show a+2 ≤ 3 by linarith)
    rw [Real.rpow_ofNat] at H
    exact (mul_le_mul_of_nonneg_left H hκ.le).trans (hrows v hv).2.2.2.2.2.2.2.1
  obtain ⟨hJ,hmap,_,hf,hEq⟩ := RiiEps.radial_compact_chart hlb hr hφ
    (fun v hv => hd.trans_le (hlower v hv))
  have hcomp : EqOn (f ∘ r) φ I := hEq
  have hsurj : SurjOn r I J := by
    rw [show J = r '' I from
      (hr.continuousOn.image_Icc_of_monotoneOn hlb.le
        (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc l b) hr.continuousOn
         (fun v hv => ((hr.differentiableOn (by norm_num) v (interior_subset hv)).hasDerivWithinAt).mono interior_subset)
         (fun v hv => hd.trans_le (hlower v (interior_subset hv)))).monotoneOn).symm]
    exact surjOn_image r I
  refine ⟨hf,?_⟩
  intro j hj ρ hρ
  obtain ⟨v,hv,rfl⟩ := hsurj hρ
  obtain ⟨hW,hW₁,ht,ht₁,hCurve,hr₀,hval,_,hr₂,hr₃,hφ₁,hφ₂,hφ₃⟩ := hrows v hv
  have powerU {x : ℝ} (hx : 0 ≤ x) : U^x ≤ 1 := Real.rpow_le_one hU.le hU₁ hx
  have powerW {x : ℝ} (hx : 0 ≤ x) : |v|^x ≤ 1 := Real.rpow_le_one hW.le hW₁ hx
  have hw₂ := firstStrip_fixedConeCurveWeight hW ht ht₁ hK hm hCurve
  have hw₁ : |v|^(m-1)*(T v)^(-(1/2):ℝ) ≤ K :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hW hW₁ (by linarith : m-2 ≤ m-1)) (by positivity)).trans hw₂
  have addRadius {z x y w : ℝ} (hz : |z| ≤ C*(x+y+w))
      (hx : x ≤ 1) (hy : y ≤ K) (hw : w ≤ 1) : |z| ≤ A := by
    have H := hz.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx hy) hw) hC₀)
    apply H.trans
    rw [show 1+K+1 = 2+K by ring]
    exact le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have mulWeight {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ K) (hy₀ : 0 ≤ y) : x*y ≤ K :=
    (mul_le_of_le_one_left hy₀ hx).trans hy
  have hr₂' := addRadius (by simpa only [mul_assoc] using hr₂)
    (powerU (by linarith : 0 ≤ 2*a+3))
    (mulWeight (powerU (by linarith : 0 ≤ a+2)) hw₁ (by positivity))
    (powerW (by linarith : 0 ≤ 2*m-2))
  have hr₃' := addRadius (by simpa only [mul_assoc] using hr₃)
    (powerU (by linarith : 0 ≤ 3*a+4))
    (mulWeight (powerU (by linarith : 0 ≤ a+2)) hw₂ (by positivity))
    (powerW (by linarith : 0 ≤ 2*m-3))
  have hsq : 0 < Real.sqrt (κ*U) := Real.sqrt_pos.mpr (mul_pos hκ hU)
  have unweight {z : ℝ} (hz : |Real.sqrt (r v)*z| ≤ C*(2+K)) : |z| ≤ A := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hz
    have hs := (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr₀) (abs_nonneg z)).trans hz
    have H := (le_div_iff₀ hsq).mpr (by simpa only [mul_comm] using hs)
    calc
      _ ≤ C*(2+K)/Real.sqrt (κ*U) := H
      _ ≤ A := by dsimp only [A]; rw [div_eq_mul_inv]; gcongr; linarith
  have hp₁ := unweight (hφ₁.trans (mul_le_mul_of_nonneg_left
    (by linarith only [powerU (by linarith : 0 ≤ a+3/2),powerW (by linarith : 0 ≤ m-1),hK]) hC₀))
  have hp₂ := unweight (hφ₂.trans (mul_le_mul_of_nonneg_left
    (by linarith only [powerU (by linarith : 0 ≤ 2*a+5/2),powerW (by linarith : 0 ≤ m-2),hK]) hC₀))
  have hp₃ := unweight (hφ₃.trans (mul_le_mul_of_nonneg_left
    (by rw [mul_assoc]; linarith only [powerU (by linarith : 0 ≤ 3*a+7/2),
      powerW (by linarith : 0 ≤ m-3),
      mulWeight (powerU (by linarith : 0 ≤ a+3/2)) hw₂ (by positivity)]) hC₀))
  have H₁ : |derivWithin (f ∘ r) I v| ≤ A := by
    rw [derivWithin_congr hcomp (hcomp hv)]
    exact hp₁
  have H₂ : |iteratedDerivWithin 2 (f ∘ r) I v| ≤ A := by
    rw [iteratedDerivWithin_congr hcomp hv]
    exact hp₂
  have H₃ : |iteratedDerivWithin 3 (f ∘ r) I v| ≤ A := by
    rw [iteratedDerivWithin_congr hcomp hv]
    exact hp₃
  obtain ⟨g₁,g₂,g₃⟩ := RiiEps.fixed_cone_radial_bounds (uniqueDiffOn_Icc hlb)
    (uniqueDiffOn_Icc hJ) hv hmap hf hr hA hd (hlower v hv) H₁ H₂ H₃ hr₂' hr₃'
  have h₁ : 0 ≤ A/d := by positivity
  have h₂ : 0 ≤ A/d^2+A^2/d^3 := by positivity
  have h₃ : 0 ≤ A/d^3+4*A^2/d^4+3*A^3/d^5 := by positivity
  interval_cases j
  · rw [iteratedDerivWithin_zero]
    change |(f ∘ r) v| ≤ M
    rw [hcomp hv]
    exact hval.trans (by dsimp only [M]; linarith only [h₁,h₂,h₃])
  · exact g₁.trans (by dsimp only [M]; linarith only [hC,h₂,h₃])
  · exact g₂.trans (by dsimp only [M]; linarith only [hC,h₁,h₃])
  · exact g₃.trans (by dsimp only [M]; linarith only [hC,h₁,h₂])

end CriticalCollapse.EpsChainB
