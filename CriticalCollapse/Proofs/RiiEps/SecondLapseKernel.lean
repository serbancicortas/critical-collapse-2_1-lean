module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

private theorem seam_power_le {t p q : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hq : 0 < q) (hqp : q ≤ p) : t^p ≤ t^q := by
  rcases eq_or_lt_of_le ht with hz | hz
  · subst t
    rw [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow hq.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 hqp

/-- Graph node STRIP2-G (STRIP2-CLOSE §4.4): the common width implies
the square-root estimate used for the outgoing seam powers. -/
theorem strip_width_root_le {T t a n K : ℝ}
    (hT : 0 < T) (ht : 0 ≤ t) (ha : 0 ≤ a) (hK : 1 ≤ K)
    (hw : t^n ≤ K*T^((a+2)/2)) :
    t^(n/(a+2))*T^(-(1/2) : ℝ) ≤ K := by
  have ha2 : 0 < a+2 := by linarith
  have hK0 : 0 ≤ K := by linarith
  have h := Real.rpow_le_rpow (Real.rpow_nonneg ht n) hw
    (show 0 ≤ 1/(a+2) by positivity)
  rw [Real.mul_rpow hK0 (Real.rpow_nonneg hT.le _), ← Real.rpow_mul ht,
    ← Real.rpow_mul hT.le, show n*(1/(a+2)) = n/(a+2) by ring,
    show (a+2)/2*(1/(a+2)) = 1/2 by field_simp] at h
  have hK' : K^(1/(a+2)) ≤ K := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK
      ((div_le_one ha2).mpr (by linarith : 1 ≤ a+2))
  calc
    _ ≤ K*T^((1/2) : ℝ)*T^(-(1/2) : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (h.trans (mul_le_mul_of_nonneg_right hK' (by positivity))) (by positivity)
    _ = K := by rw [mul_assoc, ← Real.rpow_add hT]; norm_num

/-- Graph node STRIP2-G (STRIP2-CLOSE §4.4, L.2715): the differentiated
lapse wave kernel is bounded on each restarted characteristic by the
pure-U and transverse seam weights, with a standing width coefficient. -/
theorem second_lapse_transport_kernel {T U t a n K : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (ha : 1/2 ≤ a) (hn : 4 ≤ n)
    (hK : 1 ≤ K) (hw : t^n ≤ K*T^((a+2)/2)) :
    (∫ s in T..U,
      (s^(a+1)+t^(n-1)*s^(-(1/2) : ℝ))^2*s^(-(1 : ℝ))+
      (s^(a+2)+t^(2*n-1))*(s^(a+1)+t^(n-1)*s^(-(1/2) : ℝ))*s^(-(2 : ℝ))+
      (s^(2*a+2)+t^(n-2)*s^(-(1/2) : ℝ))*s^(-(1 : ℝ))+
      s^a*(s^(a+1)+t^(n-1-n/(a+2)))) ≤
        (5+2*K*(5+K+K^2))*(U^(2*a+2)+t^(n-2-n/(a+2))) := by
  have hU := hT.trans_le hTU
  have hK0 : 0 ≤ K := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hδ' : n/(a+2) < n-2 := by
    apply (div_lt_iff₀ (by linarith : 0 < a+2)).mpr
    nlinarith [mul_pos (show 0 < a by linarith) (show 0 < n-2 by linarith)]
  let M := 5+K+K^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let f : ℝ → ℝ := fun s =>
    (s^(a+1)+t^(n-1)*s^(-(1/2) : ℝ))^2*s^(-(1 : ℝ))+
    (s^(a+2)+t^(2*n-1))*(s^(a+1)+t^(n-1)*s^(-(1/2) : ℝ))*s^(-(2 : ℝ))+
    (s^(2*a+2)+t^(n-2)*s^(-(1/2) : ℝ))*s^(-(1 : ℝ))+
    s^a*(s^(a+1)+t^(n-1-n/(a+2)))
  let g : ℝ → ℝ := fun s =>
    4*s^(2*a+1)+(M*t^(n-2))*s^(-(3/2) : ℝ)+t^(n-1-n/(a+2))*s^a
  have hpow (q : ℝ) : ContinuousOn (fun s : ℝ => s^q) (Icc T U) :=
    continuousOn_id.rpow_const (fun _ hs => Or.inl (hT.trans_le hs.1).ne')
  have hf : ContinuousOn f (Icc T U) :=
    ((((hpow _).add (continuousOn_const.mul (hpow _))).pow 2).mul (hpow _)).add
      ((((hpow _).add continuousOn_const).mul
        ((hpow _).add (continuousOn_const.mul (hpow _)))).mul (hpow _)) |>.add
      (((hpow _).add (continuousOn_const.mul (hpow _))).mul (hpow _)) |>.add
      ((hpow _).mul ((hpow _).add continuousOn_const))
  have hg : ContinuousOn g (Icc T U) :=
    ((continuousOn_const.mul (hpow _)).add (continuousOn_const.mul (hpow _))).add
      (continuousOn_const.mul (hpow _))
  have hfg : ∀ s ∈ Icc T U, f s ≤ g s := by
    intro s hs
    have hs0 := hT.trans_le hs.1
    have hs1 := hs.2.trans hU1
    have hsadd (x y z : ℝ) (h : x+y=z) : s^x*s^y = s^z := by
      rw [← Real.rpow_add hs0, h]
    have htadd (x y z : ℝ) (h : x+y=z) (hz : z ≠ 0) : t^x*t^y = t^z := by
      rw [← Real.rpow_add' ht (h ▸ hz), h]
    have hwidth : t^n ≤ K*s^((a+2)/2) :=
      hw.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hT.le hs.1 (by positivity)) hK0)
    have hsmall : t^n*s^(-(1/2) : ℝ) ≤ K := by
      calc
        _ ≤ (K*s^((a+2)/2))*s^(-(1/2) : ℝ) := by gcongr
        _ = K*s^((a+1)/2) := by rw [mul_assoc, hsadd _ _ ((a+1)/2) (by ring)]
        _ ≤ K := mul_le_of_le_one_right hK0
          (Real.rpow_le_one hs0.le hs1 (by positivity))
    have hh1 : s^(a+1)*s^(a+1)*s^(-(1 : ℝ)) = s^(2*a+1) := by
      rw [hsadd _ _ _ rfl, hsadd _ _ (2*a+1) (by ring)]
    have hh2 : s^(a+1)*s^(-(1/2) : ℝ)*s^(-(1 : ℝ)) = s^(a-1/2) := by
      rw [hsadd _ _ _ rfl, hsadd _ _ (a-1/2) (by ring)]
    have hh3 : (t^(n-1)*t^(n-1))*(s^(-(1/2) : ℝ)*s^(-(1/2) : ℝ)*s^(-(1 : ℝ))) =
        (t^(n-2)*s^(-(3/2) : ℝ))*(t^n*s^(-(1/2) : ℝ)) := by
      rw [htadd (n-1) _ (2*n-2) (by ring) (by linarith),
        hsadd _ _ (-1) (by norm_num), hsadd _ _ (-2) (by norm_num)]
      rw [show (t^(n-2)*s^(-(3/2) : ℝ))*(t^n*s^(-(1/2) : ℝ)) =
        (t^(n-2)*t^n)*(s^(-(3/2) : ℝ)*s^(-(1/2) : ℝ)) by ring,
        htadd _ _ (2*n-2) (by ring) (by linarith),
        hsadd _ _ (-2) (by norm_num)]
    have hh4 : s^(a+2)*s^(a+1)*s^(-(2 : ℝ)) = s^(2*a+1) := by
      rw [hsadd _ _ _ rfl, hsadd _ _ (2*a+1) (by ring)]
    have hh5 : s^(a+2)*s^(-(1/2) : ℝ)*s^(-(2 : ℝ)) = s^(a-1/2) := by
      rw [hsadd _ _ _ rfl, hsadd _ _ (a-1/2) (by ring)]
    have hh6 : s^(a+1)*s^(-(2 : ℝ)) = s^(a-1) := hsadd _ _ _ (by ring)
    have hh7 : (t^(2*n-1)*t^(n-1))*(s^(-(1/2) : ℝ)*s^(-(2 : ℝ))) =
        (t^(n-2)*s^(-(3/2) : ℝ))*(t^n*s^(-(1/2) : ℝ))^2 := by
      have ht2 : t^n*t^n = t^(2*n) := htadd _ _ _ (by ring) (by linarith)
      rw [htadd _ _ (3*n-2) (by ring) (by linarith),
        hsadd _ _ (-(5/2)) (by norm_num), pow_two]
      rw [show (t^(n-2)*s^(-(3/2) : ℝ))*(t^n*s^(-(1/2) : ℝ)*(t^n*s^(-(1/2) : ℝ))) =
        (t^(n-2)*(t^n*t^n))*(s^(-(3/2) : ℝ)*(s^(-(1/2) : ℝ)*s^(-(1/2) : ℝ))) by ring,
        ht2, htadd _ _ (3*n-2) (by ring) (by linarith),
        hsadd _ _ (-1) (by norm_num), hsadd _ _ (-(5/2)) (by norm_num)]
    have hh8 : s^(2*a+2)*s^(-(1 : ℝ)) = s^(2*a+1) := hsadd _ _ _ (by ring)
    have hh9 : s^(-(1/2) : ℝ)*s^(-(1 : ℝ)) = s^(-(3/2) : ℝ) := hsadd _ _ _ (by norm_num)
    have hh10 : s^a*s^(a+1) = s^(2*a+1) := hsadd _ _ _ (by ring)
    let Q := t^(n-2)*s^(-(3/2) : ℝ)
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hp1 : t^(n-1)*s^(a-1/2) ≤ Q :=
      mul_le_mul (seam_power_le ht ht1 (by linarith) (by linarith))
        (Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith))
        (by positivity) (by positivity)
    have hp2 : t^(2*n-1)*s^(a-1) ≤ Q :=
      mul_le_mul (seam_power_le ht ht1 (by linarith) (by linarith))
        (Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith))
        (by positivity) (by positivity)
    have hp3 := mul_le_mul_of_nonneg_left hsmall hQ
    have hp4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ t^n*s^(-(1/2) : ℝ) by positivity) hsmall 2) hQ
    calc
      f s = s^(a+1)*s^(a+1)*s^(-(1 : ℝ))+
          2*t^(n-1)*(s^(a+1)*s^(-(1/2) : ℝ)*s^(-(1 : ℝ)))+
          (t^(n-1)*t^(n-1))*(s^(-(1/2) : ℝ)*s^(-(1/2) : ℝ)*s^(-(1 : ℝ)))+
          s^(a+2)*s^(a+1)*s^(-(2 : ℝ))+
          t^(n-1)*(s^(a+2)*s^(-(1/2) : ℝ)*s^(-(2 : ℝ)))+
          t^(2*n-1)*(s^(a+1)*s^(-(2 : ℝ)))+
          (t^(2*n-1)*t^(n-1))*(s^(-(1/2) : ℝ)*s^(-(2 : ℝ)))+
          s^(2*a+2)*s^(-(1 : ℝ))+t^(n-2)*(s^(-(1/2) : ℝ)*s^(-(1 : ℝ)))+
          s^a*s^(a+1)+t^(n-1-n/(a+2))*s^a := by dsimp only [f]; ring
      _ ≤ g s := by
        rw [hh1, hh2, hh3, hh4, hh5, hh6, hh7, hh8, hh9, hh10]
        change _ ≤ 4*s^(2*a+1)+(M*t^(n-2))*s^(-(3/2) : ℝ)+t^(n-1-n/(a+2))*s^a
        rw [mul_assoc M]
        dsimp only [M,Q] at hp1 hp2 hp3 hp4 hQ ⊢
        linarith only [hp1, hp2, hp3, hp4]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hTU
    (hf.intervalIntegrable_of_Icc hTU) (hg.intervalIntegrable_of_Icc hTU) hfg
  have hp (q : ℝ) : IntervalIntegrable (fun s : ℝ => s^q) volume T U :=
    (hpow q).intervalIntegrable_of_Icc hTU
  have hUpper {p : ℝ} (hp0 : 0 ≤ p) : (∫ s in T..U, s^p) ≤ U^(p+1) := by
    rw [integral_rpow (Or.inl (show -1 < p by linarith))]
    exact (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg hT.le _)) (by linarith)).trans
      (div_le_self (by positivity) (by linarith))
  have hsigned : (∫ s in T..U, s^(-(3/2) : ℝ)) ≤ 2*T^(-(1/2) : ℝ) := by
    have h : (∫ s in T..U, s^(-(3/2) : ℝ)) =
        2*T^(-(1/2) : ℝ)-2*U^(-(1/2) : ℝ) := by
      rw [integral_rpow (Or.inr ⟨by norm_num, by
        rw [uIcc_of_le hTU]; intro hz; linarith [hz.1]⟩)]
      norm_num <;> ring
    rw [h]
    linarith [Real.rpow_nonneg hU.le (-(1/2) : ℝ)]
  have htail : t^(n-2)*T^(-(1/2) : ℝ) ≤ K*t^(n-2-n/(a+2)) := by
    rw [show t^(n-2) = t^(n-2-n/(a+2))*t^(n/(a+2)) by
      rw [← Real.rpow_add' ht (by linarith : n-2-n/(a+2)+n/(a+2) ≠ 0)]
      congr 1; ring, mul_assoc, mul_comm K]
    exact mul_le_mul_of_nonneg_left (strip_width_root_le hT ht ha0 hK hw) (by positivity)
  have hi1 : (∫ s in T..U, s^(2*a+1)) ≤ U^(2*a+2) := by
    simpa only [show 2*a+1+1 = 2*a+2 by ring] using hUpper (show 0 ≤ 2*a+1 by linarith)
  have hi2 : (M*t^(n-2))*(∫ s in T..U, s^(-(3/2) : ℝ)) ≤
      (2*K*M)*t^(n-2-n/(a+2)) := by
    calc
      _ ≤ (M*t^(n-2))*(2*T^(-(1/2) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsigned (by positivity)
      _ = 2*M*(t^(n-2)*T^(-(1/2) : ℝ)) := by ring
      _ ≤ 2*M*(K*t^(n-2-n/(a+2))) := by gcongr
      _ = _ := by ring
  have hi3 : t^(n-1-n/(a+2))*(∫ s in T..U, s^a) ≤ t^(n-2-n/(a+2)) :=
    (mul_le_mul_of_nonneg_left (hUpper ha0) (by positivity)).trans
      ((mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one hU.le hU1 (by linarith))).trans
        (seam_power_le ht ht1 (by linarith) (by linarith)))
  dsimp only [g] at hi
  rw [intervalIntegral.integral_add (((hp _).const_mul _).add ((hp _).const_mul _)) ((hp _).const_mul _),
      intervalIntegral.integral_add ((hp _).const_mul _) ((hp _).const_mul _)] at hi
  simp only [intervalIntegral.integral_const_mul] at hi
  change (∫ s in T..U, f s) ≤ _
  have hrest : 0 ≤ (1+2*K*M)*U^(2*a+2)+4*t^(n-2-n/(a+2)) := by positivity
  change (∫ s in T..U, f s) ≤ (5+2*K*M)*(U^(2*a+2)+t^(n-2-n/(a+2)))
  linarith only [hi, hi1, hi2, hi3, hrest]

end CriticalCollapse.RiiEps
