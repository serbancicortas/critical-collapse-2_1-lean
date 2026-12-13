module

public import CriticalCollapse.Proofs.RiiEps.SecondLapseKernel
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdKernel

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

/-- Graph node STRIP2-G, G4 for the scalar (STRIP2-CLOSE §4.5):
for a nonzero transverse coordinate, the strip width provides a positive
lower limit for reusing the Region II third-scalar kernel. Its inverse
square root reproduces the two mixed seam weights exactly, and the
kernel's lower-endpoint term is controlled by the strip's third-scalar
weight. -/
theorem third_scalar_kernel_window {T t n K : ℝ}
    (hT : 0 < T) (ht : 0 < t) (ht1 : t ≤ 1) (hn : 4 ≤ n) (hK : 1 ≤ K)
    (hw : t^n ≤ K*T^(((2*n-1)/(2*n)+2)/2)) :
    let a := (2*n-1)/(2*n)
    let d := n/(a+2)
    ∃ m > 0, m ≤ T ∧ t ≤ K*m^((6*n-1)/(4*n^2)) ∧
      t^(n-1)*m^(-(1/2) : ℝ) = K*t^(n-1-d) ∧
      t^(n-2)*m^(-(1/2) : ℝ) = K*t^(n-2-d) ∧
      t^(2*n-3)*m^(-(1 : ℝ)) ≤ K^2*t^(n-3) := by
  intro a d
  have hn0 : 0 < n := by linarith
  have hK0 : 0 < K := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have ha2 : 0 < a+2 := by linarith
  have hd : 0 < d := div_pos hn0 ha2
  let b := (6*n-1)/(4*n^2)
  have hb : b = (a+2)/(2*n) := by
    dsimp only [a,b]
    field_simp [hn0.ne']
    <;> ring
  have hb2 : 2*b ≤ 1 := by
    dsimp only [b]
    rw [← mul_div_assoc]
    apply (div_le_one (by positivity : 0 < 4*n^2)).mpr
    nlinarith [sq_nonneg (n-4)]
  let x := t^d/K
  let m := x^2
  have hx : 0 < x := by dsimp only [x]; positivity
  have hm : 0 < m := by dsimp only [m]; positivity
  have htroot : t^d*T^(-(1/2) : ℝ) ≤ K := strip_width_root_le hT ht.le ha hK hw
  have htroot' : t^d ≤ K*T^((1/2) : ℝ) := by
    have h := mul_le_mul_of_nonneg_right htroot (Real.rpow_nonneg hT.le (1/2))
    rwa [mul_assoc,← Real.rpow_add hT,show -(1/2 : ℝ)+1/2 = 0 by norm_num,Real.rpow_zero,mul_one] at h
  have hxT : x ≤ T^((1/2) : ℝ) := (div_le_iff₀ hK0).mpr (by simpa only [mul_comm] using htroot')
  have hmT : m ≤ T := by
    have h := pow_le_pow_left₀ hx.le hxT 2
    have he : (T^((1/2) : ℝ))^2 = T := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hT.le]
      norm_num
    rwa [he] at h
  have hsq (p : ℝ) : m^p = x^(2*p) := by
    dsimp only [m]
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]
    norm_num
  have hmroot : m^(-(1/2) : ℝ) = K*t^(-d) := by
    rw [hsq, show 2*(-(1/2) : ℝ) = -1 by norm_num,Real.rpow_neg_one,
      Real.rpow_neg ht.le]
    dsimp only [x]
    field_simp
  have htwob : d*(2*b) = 1 := by
    rw [hb]
    dsimp only [d]
    field_simp [hn0.ne',ha2.ne']
  have hmb : m^b = t/K^(2*b) := by
    rw [hsq]
    dsimp only [x]
    rw [Real.div_rpow (Real.rpow_nonneg ht.le _) hK0.le,← Real.rpow_mul ht.le,htwob,
      Real.rpow_one]
  have hcurve : t ≤ K*m^b := by
    have hcoef : K^(2*b) ≤ K := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK hb2
    rw [hmb]
    calc
      t = K^(2*b)*(t/K^(2*b)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)
  have htail (p : ℝ) : t^p*m^(-(1/2) : ℝ) = K*t^(p-d) := by
    rw [hmroot,← mul_assoc,mul_comm (t^p) K,mul_assoc,← Real.rpow_add ht,sub_eq_add_neg]
  have hinv : m^(-(1 : ℝ)) = K^2*t^(-(2*d)) := by
    have hh : m^(-(1 : ℝ)) = (m^(-(1/2) : ℝ))^2 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hm.le]
      norm_num
    rw [hh,hmroot,mul_pow]
    have he : (t^(-d))^2 = t^(-(2*d)) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
      congr 1
      push_cast
      ring
    rw [he]
  have hd2 : 2*d ≤ n := by
    dsimp only [d]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ha2).mpr
    nlinarith only [mul_nonneg ha hn0.le]
  refine ⟨m,hm,hmT,hcurve,htail (n-1),htail (n-2),?_⟩
  rw [hinv,← mul_assoc,mul_comm (t^(2*n-3)) (K^2),mul_assoc,← Real.rpow_add ht]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)) (sq_nonneg K)

/-- Graph node STRIP2-G, G4 for the scalar (STRIP2-CLOSE §4.5):
the six Leibniz groups of the commuted scalar source integrate to the
weighted third-scalar numerator. This uses the landed Region II kernel
with a lower limit determined by the width. The zero seam has only the
pure-U kernel and is estimated directly. -/
theorem third_scalar_strip_kernel {T U t n K : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hn : 4 ≤ n) (hK : 1 ≤ K)
    (hw : t^n ≤ K*T^(((2*n-1)/(2*n)+2)/2)) :
    let a := (2*n-1)/(2*n)
    let d := n/(a+2)
    (∫ s in T..U,
      let D := s^(a+2)+t^(2*n-1)
      let R2 := s^(2*a+3)+s^(a+2)*t^(n-1-d)+t^(2*n-2)
      let R3 := s^(3*a+4)+s^(a+2)*t^(n-2-d)+t^(2*n-3)
      let F1 := s^a+t^(n-1)*s^(-(3/2) : ℝ)
      let F2 := s^(2*a+1)+t^(n-2)*s^(-(3/2) : ℝ)
      s^(-(7/2) : ℝ)*D^3+3*s^(-(5/2) : ℝ)*D*R2+
      s^(-(3/2) : ℝ)*D^2*F1+s^(-(3/2) : ℝ)*R3+
      2*s^(-(1/2) : ℝ)*R2*F1+s^(-(1/2) : ℝ)*D*F2) ≤
      (424*(1+K)^(6*n)*K^2)*(U^(3*a+7/2)+t^(n-3)+U^(a+3/2)*t^(n-2-d)) := by
  intro a d
  have hn0 : 0 < n := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have ha' : 0 < a := div_pos (by linarith) (by positivity)
  have hU := hT.trans_le hTU
  have hK0 : 0 < K := by linarith
  have hd : d < n-2 := by
    apply (div_lt_iff₀ (by linarith : 0 < a+2)).mpr
    nlinarith [mul_pos ha' (show 0 < n-2 by linarith)]
  let f := fun c1 c2 s : ℝ =>
    let D := s^(a+2)+t^(2*n-1)
    let R2 := s^(2*a+3)+s^(a+2)*c1+t^(2*n-2)
    let R3 := s^(3*a+4)+s^(a+2)*c2+t^(2*n-3)
    let F1 := s^a+t^(n-1)*s^(-(3/2) : ℝ)
    let F2 := s^(2*a+1)+t^(n-2)*s^(-(3/2) : ℝ)
    s^(-(7/2) : ℝ)*D^3+3*s^(-(5/2) : ℝ)*D*R2+
    s^(-(3/2) : ℝ)*D^2*F1+s^(-(3/2) : ℝ)*R3+
    2*s^(-(1/2) : ℝ)*R2*F1+s^(-(1/2) : ℝ)*D*F2
  let J := 424*(1+K)^(6*n)
  have hJ : 424 ≤ J := by dsimp [J]; nlinarith only [Real.one_le_rpow (show 1 ≤ 1+K by linarith) (show 0 ≤ 6*n by positivity)]
  have hK2 : 1 ≤ K^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (show 0 ≤ K+1 by positivity)]
  have hfe {m c1 c2 : ℝ} (hm : 0 < m) : ContinuousOn (f c1 c2) (Icc m U) := by
    have hp (e : ℝ) : ContinuousOn (fun s : ℝ => s^e) (Icc m U) :=
      continuousOn_id.rpow_const (fun s hs => Or.inl (hm.trans_le hs.1).ne')
    dsimp only [f]
    fun_prop (disch := first | apply hp)
  rcases eq_or_lt_of_le ht with hz | hpos
  · change (∫ s in T..U, f (t^(n-1-d)) (t^(n-2-d)) s) ≤ _
    have hzero (p : ℝ) (hp : 0 < p) : t^p = 0 := hz ▸ Real.zero_rpow hp.ne'
    have h0 : ∀ s ∈ uIcc T U, f (t^(n-1-d)) (t^(n-2-d)) s = 9*s^(3*a+5/2) := by
      intro s hs
      rw [uIcc_of_le hTU] at hs
      have hs0 := hT.trans_le hs.1
      have hadd (x y : ℝ) : s^x*s^y = s^(x+y) := (Real.rpow_add hs0 x y).symm
      dsimp only [f]
      simp only [hzero (2*n-1) (by linarith),hzero (2*n-2) (by linarith),hzero (2*n-3) (by linarith),
        hzero (n-1) (by linarith),hzero (n-2) (by linarith),
        hzero (n-1-d) (by linarith),hzero (n-2-d) (by linarith),mul_zero,zero_mul,add_zero]
      have h1 : (s^(a+2))^3 = s^(3*(a+2)) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hs0.le]
        congr 1
        push_cast
        ring
      have h2 : (s^(a+2))^2 = s^(2*(a+2)) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hs0.le]
        congr 1
        push_cast
        ring
      rw [h1,h2]
      ring_nf
      simp only [← mul_assoc, hadd] <;> ring
    rw [intervalIntegral.integral_congr h0,intervalIntegral.integral_const_mul]
    have hI : (∫ s in T..U, s^(3*a+5/2)) ≤ U^(3*a+7/2) := by
      rw [integral_rpow (Or.inl (show -1 < 3*a+5/2 by linarith))]
      have he : 3*a+5/2+1 = 3*a+7/2 := by ring
      rw [he]
      exact (div_le_div_of_nonneg_right
        (sub_le_self _ (Real.rpow_nonneg hT.le _)) (by linarith)).trans
          (div_le_self (by positivity) (by linarith))
    change _ ≤ (J*K^2)*(U^(3*a+7/2)+t^(n-3)+U^(a+3/2)*t^(n-2-d))
    simp only [hzero (n-3) (by linarith),hzero (n-2-d) (by linarith),mul_zero,add_zero]
    have hC : 9 ≤ J*K^2 := by nlinarith only [hJ,mul_le_mul_of_nonneg_left hK2 (show 0 ≤ J by linarith)]
    exact (mul_le_mul_of_nonneg_left hI (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hC (by positivity))
  · obtain ⟨m,hm,hmT,hcurve,h1,h2,h3⟩ := third_scalar_kernel_window hT hpos ht1 hn hK hw
    let c1 := t^(n-1)*m^(-(1/2) : ℝ)
    let c2 := t^(n-2)*m^(-(1/2) : ℝ)
    have hc1 : t^(n-1-d) ≤ c1 := by
      dsimp only [c1]
      rw [h1]
      exact le_mul_of_one_le_left (by positivity) hK
    have hc2 : t^(n-2-d) ≤ c2 := by
      dsimp only [c2]
      rw [h2]
      exact le_mul_of_one_le_left (by positivity) hK
    have hp : ∀ s ∈ Icc T U, f (t^(n-1-d)) (t^(n-2-d)) s ≤ f c1 c2 s := by
      intro s hs
      have hs0 := (hT.trans_le hs.1).le
      dsimp only [f]
      gcongr
    have hI := intervalIntegral.integral_mono_on (μ := volume) hTU
      ((hfe hT).intervalIntegrable_of_Icc hTU) ((hfe hT).intervalIntegrable_of_Icc hTU) hp
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc m U)] f c1 c2 := by
      refine (ae_restrict_mem measurableSet_Ioc).mono ?_
      intro s hs
      have hs0 : 0 ≤ s := hm.le.trans hs.1.le
      dsimp only [f,c1,c2]
      positivity
    have hI' := intervalIntegral.integral_mono_interval hmT hTU le_rfl hnonneg
      ((hfe hm).intervalIntegrable_of_Icc (hmT.trans hTU))
    have hlanded := RiiOwnerC.scalarThird_kernel_integral n hn hU hU1 hpos hm
      (hmT.trans hTU) hK0 hcurve
    have hlanded' : (∫ s in m..U, f c1 c2 s) ≤
        J*(U^(3*a+7/2)+t^(2*n-3)*m^(-(1 : ℝ))+U^(a+3/2)*c2) := by
      dsimp only [f,c1,c2,J]
      convert hlanded using 1 <;> simp only [a,mul_assoc,neg_div]
    have hlast : J*(U^(3*a+7/2)+t^(2*n-3)*m^(-(1 : ℝ))+U^(a+3/2)*c2) ≤
        (J*K^2)*(U^(3*a+7/2)+t^(n-3)+U^(a+3/2)*t^(n-2-d)) := by
      change c2 = K*t^(n-2-d) at h2
      rw [h2]
      have h0 := mul_le_mul_of_nonneg_right hK2 (Real.rpow_nonneg hU.le (3*a+7/2))
      have hK12 : K ≤ K^2 := by nlinarith only [mul_nonneg hK0.le (sub_nonneg.mpr hK)]
      have hh := mul_le_mul_of_nonneg_right hK12
        (show 0 ≤ U^(a+3/2)*t^(n-2-d) by positivity)
      have hmj : 0 ≤ J := by linarith
      calc
        _ ≤ J*(K^2*(U^(3*a+7/2)+t^(n-3)+U^(a+3/2)*t^(n-2-d))) := by
          apply mul_le_mul_of_nonneg_left _ hmj
          linarith only [h0,h3,hh]
        _ = _ := by ring
    exact hI.trans (hI'.trans (hlanded'.trans hlast))

end CriticalCollapse.RiiEps
