module

public import CriticalCollapse.Proofs.RiiOwnerB.LapseTransport
public import CriticalCollapse.Proofs.RiiEps.EdgeErrors

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.3): the first
lapse transport kernel has precisely the printed two-term weight.
The width coefficient K is standing, and the closed seam t=0 is included.
This proves the exponent comparison for all real a>=0 and n>=2. -/
theorem first_lapse_kernel {T U t a n K : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hn : 2 ≤ n) (hK : 1 ≤ K)
    (hwidth : t^n ≤ K*T^((a+2)/2)) :
    (∫ s in T..U, s^a+t^(n-1)*s^(-(3/2) : ℝ)) ≤
      U^(a+1)+2*K*t^(n-1-n/(a+2)) := by
  have hU : 0 < U := hT.trans_le hTU
  have hH : 0 < a+2 := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hp (p : ℝ) : IntervalIntegrable (fun s : ℝ => s^p) volume T U :=
    (continuousOn_id.rpow_const (fun _ hs => Or.inl (hT.trans_le hs.1).ne')).intervalIntegrable_of_Icc hTU
  rw [intervalIntegral.integral_add (hp a) ((hp _).const_mul _),
    intervalIntegral.integral_const_mul]
  have hI1 : (∫ s in T..U, s^a) ≤ U^(a+1) := by
    rw [integral_rpow (Or.inl (show -1 < a by linarith))]
    exact (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg hT.le _)) (by linarith)).trans
        (div_le_self (by positivity) (by linarith))
  have hI2 : (∫ s in T..U, s^(-(3/2) : ℝ)) ≤ 2*T^(-(1/2) : ℝ) := by
    have he : (∫ s in T..U, s^(-(3/2) : ℝ)) =
        2*T^(-(1/2) : ℝ)-2*U^(-(1/2) : ℝ) := by
      rw [integral_rpow (Or.inr ⟨by norm_num,by
        rw [uIcc_of_le hTU]; intro hz; linarith [hz.1]⟩)]
      norm_num <;> ring
    rw [he]
    linarith [Real.rpow_nonneg hU.le (-(1/2) : ℝ)]
  have hroot : t^(n/(a+2)) ≤ K*T^((1/2) : ℝ) := by
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg ht n) hwidth
      (show 0 ≤ 1/(a+2) by positivity)
    have he1 : (t^n)^(1/(a+2)) = t^(n/(a+2)) := by
      rw [← Real.rpow_mul ht]; congr 1; ring
    have he2 : (K*T^((a+2)/2))^(1/(a+2)) =
        K^(1/(a+2))*T^((1/2) : ℝ) := by
      rw [Real.mul_rpow hK0 (Real.rpow_nonneg hT.le _),← Real.rpow_mul hT.le]
      congr 2
      field_simp
    rw [he1,he2] at hh
    have hkpow : K^(1/(a+2)) ≤ K := by
      calc
        _ ≤ K^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK
          ((div_le_one hH).mpr (by linarith))
        _ = _ := Real.rpow_one K
    exact hh.trans (mul_le_mul_of_nonneg_right hkpow (by positivity))
  have hroot' : t^(n/(a+2))*T^(-(1/2) : ℝ) ≤ K := by
    have hh := mul_le_mul_of_nonneg_right hroot
      (Real.rpow_nonneg hT.le (-(1/2) : ℝ))
    have he : (K*T^((1/2) : ℝ))*T^(-(1/2) : ℝ) = K := by
      rw [mul_assoc,← Real.rpow_add hT]
      norm_num
    rwa [he] at hh
  have htail : t^(n-1)*T^(-(1/2) : ℝ) ≤ K*t^(n-1-n/(a+2)) := by
    have he : t^(n-1) = t^(n-1-n/(a+2))*t^(n/(a+2)) := by
      rw [← Real.rpow_add' ht (by linarith : n-1-n/(a+2)+n/(a+2) ≠ 0)]
      congr 1; ring
    rw [he,mul_assoc]
    have hh := mul_le_mul_of_nonneg_left hroot'
      (Real.rpow_nonneg ht (n-1-n/(a+2)))
    simpa only [mul_comm] using hh
  have hh := mul_le_mul_of_nonneg_left hI2 (Real.rpow_nonneg ht (n-1))
  linarith

/-- Graph node STRIP2-G, first lapse row L.2701
(STRIP2-CLOSE section 4.3): restart the frozen logarithmic lapse wave
at the actual outgoing edge. The first scalar and zeroth lapse rows,
width power and edge lapse datum imply the printed whole-strip bound.
The transport representation, derivative regularity and integral
majorants are proved internally. These explicit analytic inputs are
not advertised as full named predecessor conclusions. -/
theorem first_lapse_from_solution
    {T Umax W a n K C L : ℝ} {Omega2 r phi : ℝ × ℝ → ℝ}
    (hT : 0 < T)
    (ha : 0 ≤ a) (hn : 2 ≤ n) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hwidth : W^n ≤ K*T^((a+2)/2))
    (hsol : IsDoubleNullSolution 2 L (strip (-Umax) (-T) (-W)) Omega2 r phi)
    (hrows : ∀ p ∈ strip (-Umax) (-T) (-W),
      |partialU (strip (-Umax) (-T) (-W)) phi p| ≤ C*|p.1|^(-(1 : ℝ)) ∧
      |partialV (strip (-Umax) (-T) (-W)) phi p| ≤
        C*(|p.1|^(a+1)+|p.2|^(n-1)*|p.1|^(-(1/2) : ℝ)) ∧
      Omega2 p ≤ C*|p.1|^a)
    (hDT : ∀ t ∈ Icc 0 W,
      |partialV (strip (-Umax) (-T) (-W)) (fun p => Real.log (Omega2 p)) (-T,-t)| ≤
        C*(T^(a+1)+t^(n-1-n/(a+2)))) :
    ∀ p ∈ strip (-Umax) (-T) (-W),
      |partialV (strip (-Umax) (-T) (-W)) (fun q => Real.log (Omega2 q)) p| ≤
        (C+(C^2+|L| *C/2)*(1+2*K))*
          (|p.1|^(a+1)+|p.2|^(n-1-n/(a+2))) := by
  let D := strip (-Umax) (-T) (-W)
  have hpc : ContinuousOn (partialU D phi) D :=
    (DoubleNull.contDiffOn_partialU (n := 1) hsol.2.2.2.2.1 hsol.2.1).continuousOn
  have hqc : ContinuousOn (partialV D phi) D :=
    (DoubleNull.contDiffOn_partialV (n := 1) hsol.2.2.2.2.1 hsol.2.1).continuousOn
  have hOc := hsol.2.2.1.continuousOn
  intro p hp
  let U := |p.1|
  let t := |p.2|
  have hneg : p.1 < 0 := hp.1.2.trans_lt (neg_neg_of_pos hT)
  have hU : 0 < U := abs_pos.mpr hneg.ne
  have hUI : U ∈ Icc T Umax := by
    dsimp [U]; rw [abs_of_neg hneg]
    exact ⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩
  have ht : t ∈ Icc 0 W := by
    dsimp [t]; rw [abs_of_nonpos hp.2.2]
    exact ⟨neg_nonneg.mpr hp.2.2,by linarith [hp.2.1]⟩
  have hflip : (-U,-t) = p := by
    dsimp [U,t]; rw [abs_of_neg hneg,abs_of_nonpos hp.2.2]; simp
  have hseg : ∀ s ∈ Icc (-U) (-T), (s,-t) ∈ D := by
    intro s hs
    exact ⟨⟨(by linarith [hs.1,hUI.2] : -Umax ≤ s),hs.2⟩,
      ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩⟩
  have hform := RiiOwnerB.lapse_partialV_integral hsol (neg_le_neg hUI.1) hseg
  rw [intervalIntegral.integral_symm] at hform
  have he : (∫ s in (-U)..(-T),
      (L/2)*Omega2 (s,-t)-partialU D phi (s,-t)*partialV D phi (s,-t)) =
      ∫ s in T..U, (L/2)*Omega2 (-s,-t)-partialU D phi (-s,-t)*partialV D phi (-s,-t) := by
    simpa only [neg_neg] using (intervalIntegral.integral_comp_neg
      (fun s => (L/2)*Omega2 (s,-t)-partialU D phi (s,-t)*partialV D phi (s,-t))
      (a := T) (b := U)).symm
  rw [he,hflip] at hform
  simp only [← sub_eq_add_neg] at hform
  have hmap : ∀ s ∈ Icc T U, (-s,-t) ∈ D := by
    intro s hs
    exact ⟨⟨by linarith [hs.2,hUI.2],neg_le_neg hs.1⟩,
      ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩⟩
  have hc : ContinuousOn
      (fun s => (L/2)*Omega2 (-s,-t)-partialU D phi (-s,-t)*partialV D phi (-s,-t))
      (Icc T U) :=
    ((continuousOn_const.mul hOc).sub (hpc.mul hqc)).comp
      (continuous_id.neg.prodMk continuous_const).continuousOn hmap
  have hpow (q : ℝ) : ContinuousOn (fun s : ℝ => s^q) (Icc T U) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (hT.trans_le hs.1).ne')
  have hmajor : ContinuousOn (fun s : ℝ =>
      (C^2+|L| *C/2)*(s^a+t^(n-1)*s^(-(3/2) : ℝ))) (Icc T U) :=
    continuousOn_const.mul ((hpow _).add (continuousOn_const.mul (hpow _)))
  have hpoint : ∀ s ∈ Icc T U,
      |(L/2)*Omega2 (-s,-t)-partialU D phi (-s,-t)*partialV D phi (-s,-t)| ≤
        (C^2+|L| *C/2)*(s^a+t^(n-1)*s^(-(3/2) : ℝ)) := by
    intro s hs
    have hs0 := hT.trans_le hs.1
    have hg := hrows (-s,-t) (hmap s hs)
    simp only [abs_neg,abs_of_pos hs0,abs_of_nonneg ht.1] at hg
    have hprod := mul_le_mul hg.1 hg.2.1 (abs_nonneg _)
      (mul_nonneg hC (Real.rpow_nonneg hs0.le _))
    have hO := mul_le_mul_of_nonneg_left hg.2.2 (show 0 ≤ |L|/2 by positivity)
    have heL : |L/2*Omega2 (-s,-t)| = (|L|/2)*Omega2 (-s,-t) := by
      rw [abs_mul,abs_div,abs_of_pos (hsol.2.2.2.2.2.1 _ (hmap s hs))]
      norm_num
    have htri := abs_sub (L/2*Omega2 (-s,-t))
      (partialU D phi (-s,-t)*partialV D phi (-s,-t))
    rw [heL,abs_mul] at htri
    have he1 : s^(-(1 : ℝ))*s^(a+1) = s^a := by
      rw [← Real.rpow_add hs0]; congr 1; ring
    have he2 : s^(-(1 : ℝ))*s^(-(1/2) : ℝ) = s^(-(3/2) : ℝ) := by
      rw [← Real.rpow_add hs0]; norm_num
    have hprod' : |partialU D phi (-s,-t)| *|partialV D phi (-s,-t)| ≤
        C^2*(s^a+t^(n-1)*s^(-(3/2) : ℝ)) := by
      apply hprod.trans_eq
      calc
        _ = C^2*(s^(-(1 : ℝ))*s^(a+1)+t^(n-1)*(s^(-(1 : ℝ))*s^(-(1/2) : ℝ))) := by ring
        _ = _ := by rw [he1,he2]
    have hrest : 0 ≤ (|L| *C/2)*(t^(n-1)*s^(-(3/2) : ℝ)) :=
      mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg hs0.le _))
    nlinarith only [htri,hO,hprod',hrest]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hUI.1
    (hc.abs.intervalIntegrable_of_Icc hUI.1) (hmajor.intervalIntegrable_of_Icc hUI.1) hpoint
  rw [intervalIntegral.integral_const_mul] at hi
  have htwidth : t^n ≤ K*T^((a+2)/2) :=
    (Real.rpow_le_rpow ht.1 ht.2 (by linarith)).trans hwidth
  have hkernel := first_lapse_kernel hT hUI.1 ht.1 ha hn hK htwidth
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hkernel
    (show 0 ≤ C^2+|L| *C/2 by positivity))
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun s => (L/2)*Omega2 (-s,-t)-partialU D phi (-s,-t)*partialV D phi (-s,-t)) hUI.1
  have hdatum := hDT t ht
  have hd : T^(a+1) ≤ U^(a+1) := Real.rpow_le_rpow hT.le hUI.1 (by linarith)
  have htri := abs_sub
    (partialV D (fun p => Real.log (Omega2 p)) (-T,-t))
    (∫ s in T..U, (L/2)*Omega2 (-s,-t)-partialU D phi (-s,-t)*partialV D phi (-s,-t))
  rw [← hform] at htri
  have hdat := hdatum.trans (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl) hC)
  have hrest : 0 ≤ (C^2+|L| *C/2)*(2*K*U^(a+1)+t^(n-1-n/(a+2))) := by
    exact mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hU.le _)) (Real.rpow_nonneg ht.1 _))
  dsimp only [U,t] at *
  nlinarith only [htri,hdat,habs,hi',hrest]

end CriticalCollapse.RiiEps
