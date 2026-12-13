module

public import CriticalCollapse.Proofs.O2Chain.CorrectedTheta

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-D2 (BTHETA-RERUN §§1–4): integrate the complete
corrected BTheta-prime source envelope. The four costs are explicit and
uniform in the interval endpoints. This is an analytic source estimate;
it does not assume any of the four integrals already bounded. -/
theorem o2D2_correctedThetaMomentBound {a x y q N θ B : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hx1 : x ≤ 1) (hy : 0 < y)
    (hq : -(1 / 2 : ℝ) < q) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B)
    (hf : ContinuousOn f (Icc a x))
    (hbound : ∀ s ∈ Icc a x,
      let X := x ^ (q + 2)
      let T := s ^ (q + 2)
      let Y := y ^ (2 * N - 1)
      |f s| ≤ B * (Real.sqrt (s / x) * ((T + Y) * T / ((X + Y) ^ 2 * s)) *
        (s ^ (-(2 : ℝ)) + s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N) * min 1 ((Y / T) ^ 2) +
          (if Y < T then T⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
            (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0))) *
              (1 + Real.log (1 / s))) :
    let X := x ^ (q + 2)
    let ell := 1 + Real.log (1 / x)
    (∫ s in a..x, |f s|) ≤ B *
      ((x ^ (-(1 / 2 : ℝ)) / X) *
          ((1 / (q + 1 / 2) + 1 / (q + 1 / 2) ^ 2) * x ^ (q + 1 / 2) * ell) +
        (2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * y ^ (N - 2)) * (θ⁻¹ ^ 2 * a ^ (-θ)) +
        (2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) *
          ((1 / (q + 3 / 2) + 1 / (q + 3 / 2) ^ 2) * x ^ (q + 3 / 2) * ell) +
        (2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (2 * N - 2)) *
          (θ⁻¹ ^ 2 * a ^ (-θ))) := by
  intro X ell
  have hx : 0 < x := ha.trans_le hax
  let e1 := x ^ (-(1 / 2 : ℝ)) / X
  let e2 := 2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * y ^ (N - 2)
  let e3 := 2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)
  let e4 := 2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (2 * N - 2)
  let L := fun s : ℝ => 1 + Real.log (1 / s)
  have he1 : 0 ≤ e1 := by dsimp [e1, X]; positivity
  have he2 : 0 ≤ e2 := by dsimp [e2, X]; positivity
  have he3 : 0 ≤ e3 := by dsimp [e3, X]; positivity
  have he4 : 0 ≤ e4 := by dsimp [e4, X]; positivity
  have hL : ContinuousOn L (Icc a x) :=
    continuousOn_const.add ((continuousOn_const.div continuousOn_id
      (fun s hs => (ha.trans_le hs.1).ne')).log
      (fun s hs => (one_div_pos.mpr (ha.trans_le hs.1)).ne'))
  have hM (p : ℝ) : ContinuousOn (fun s : ℝ => s ^ p * L s) (Icc a x) :=
    (continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne')).mul hL
  have hI (p : ℝ) : IntervalIntegrable (fun s : ℝ => s ^ p * L s) volume a x :=
    (hM p).intervalIntegrable_of_Icc hax
  have hIp : IntervalIntegrable (fun s : ℝ => s⁻¹ * L s) volume a x := by
    simpa only [Real.rpow_neg_one] using hI (-1)
  have hpoint (s : ℝ) (hs : s ∈ Icc a x) :
      |f s| ≤ B * (e1 * (s ^ (q - 1 / 2) * L s) +
        e2 * (s⁻¹ * L s) + e3 * (s ^ (q + 1 / 2) * L s) + e4 * (s⁻¹ * L s)) := by
    have hs0 := ha.trans_le hs.1
    have hprod := o2D2_correctedThetaProduct (N := N) hx hs0 ha hy hs.2 (by linarith : 0 ≤ q + 2)
    have hLs : 0 ≤ L s := by
      have hh := Real.log_nonneg ((le_div_iff₀ hs0).mpr (by simpa using hs.2.trans hx1))
      dsimp [L]
      linarith
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hB) hLs
    exact (hbound s hs).trans (by convert h using 1 <;> dsimp only [e1, e2, e3, e4, L, X] <;> ring)
  have huI := (((((hI (q - 1 / 2)).const_mul e1).add (hIp.const_mul e2)).add
    ((hI (q + 1 / 2)).const_mul e3)).add (hIp.const_mul e4)).const_mul B
  have hupper : (∫ s in a..x, |f s|) ≤ B *
      (e1 * (∫ s in a..x, s ^ (q - 1 / 2) * L s) +
        e2 * (∫ s in a..x, s⁻¹ * L s) +
        e3 * (∫ s in a..x, s ^ (q + 1 / 2) * L s) +
        e4 * (∫ s in a..x, s⁻¹ * L s)) := by
    calc
      _ ≤ ∫ s in a..x, B * (e1 * (s ^ (q - 1 / 2) * L s) +
          e2 * (s⁻¹ * L s) + e3 * (s ^ (q + 1 / 2) * L s) + e4 * (s⁻¹ * L s)) :=
        intervalIntegral.integral_mono_on hax (hf.abs.intervalIntegrable_of_Icc hax)
          huI hpoint
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add ((((hI _).const_mul e1).add
            (hIp.const_mul e2)).add ((hI _).const_mul e3)) (hIp.const_mul e4),
          intervalIntegral.integral_add (((hI _).const_mul e1).add (hIp.const_mul e2))
            ((hI _).const_mul e3),
          intervalIntegral.integral_add ((hI _).const_mul e1) (hIp.const_mul e2)]
        simp only [intervalIntegral.integral_const_mul]
  have hfirst := o2D2_positiveLogMoment ha hax hx1 (by linarith : -1 < q - 1 / 2)
  have hthird := o2D2_positiveLogMoment ha hax hx1 (by linarith : -1 < q + 1 / 2)
  have hsecond := o2D2_inverseLogMoment ha hax hθ hθ1
  rw [show q - 1 / 2 + 1 = q + 1 / 2 by ring] at hfirst
  rw [show q + 1 / 2 + 1 = q + 3 / 2 by ring] at hthird
  exact hupper.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hfirst he1) (mul_le_mul_of_nonneg_left hsecond he2))
    (mul_le_mul_of_nonneg_left hthird he3)) (mul_le_mul_of_nonneg_left hsecond he4)) hB)


/-- Graph node O2-D2 (BTHETA-RERUN §§1–5): the matching-curve lower
endpoint and the strict spare powers absorb all four integrated costs.
The constant precedes the two endpoints, V, and the source amplitude. -/
theorem o2D2_correctedThetaCosts (N q θ η K : ℝ)
    (hN : 4 ≤ N) (hq : (7 / 8 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 3) (hθη : θ ≤ η) (hK : 0 < K) :
    ∃ C > 0, ∀ a x y : ℝ, 0 < a → a ≤ x → x ≤ 1 → 0 < y → y ≤ 1 →
      K * y ^ (2 * N / (q + 2)) ≤ a →
      let ell := 1 + Real.log (1 / x)
      let P := 1 / (q + 1 / 2) + 1 / (q + 1 / 2) ^ 2
      let Q := 1 / (q + 3 / 2) + 1 / (q + 3 / 2) ^ 2
      P * x ^ (-(2 : ℝ)) * ell +
        2 * θ⁻¹ ^ 2 * x ^ (-(2 * q + 9 / 2)) * y ^ (N - 2) * a ^ (-θ) +
        2 * Q * x ^ (-q - 3) * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) * ell +
        2 * θ⁻¹ ^ 2 * x ^ (-(2 * q + 9 / 2)) * a ^ (-(1 / 2 : ℝ) - θ) * y ^ (2 * N - 2) ≤
        C * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ))) := by
  let P := 1 / (q + 1 / 2) + 1 / (q + 1 / 2) ^ 2
  let Q := 1 / (q + 3 / 2) + 1 / (q + 3 / 2) ^ 2
  let Ca := P * θ⁻¹
  let Cb := 2 * θ⁻¹ ^ 2 * K ^ (-θ)
  let Cc := 2 * Q * θ⁻¹ * K ^ (-(1 / 2 : ℝ))
  let Cd := 2 * θ⁻¹ ^ 2 * K ^ (-(1 / 2 : ℝ) - θ)
  let C := 1 + Ca + Cb + Cc + Cd
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hCa : 0 ≤ Ca := by dsimp [Ca]; positivity
  have hCb : 0 ≤ Cb := by dsimp [Cb]; positivity
  have hCc : 0 ≤ Cc := by dsimp [Cc]; positivity
  have hCd : 0 ≤ Cd := by dsimp [Cd]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hm := o2D2_correctedThetaMargins hN hq hq1 hθ1
  refine ⟨C, hC, ?_⟩
  intro a x y ha hax hx1 hy hy1 hKy ell P' Q'
  have hx : 0 < x := ha.trans_le hax
  have haPower (t : ℝ) (ht : 0 ≤ t) :
      a ^ (-t) ≤ K ^ (-t) * y ^ (-2 * N * t / (q + 2)) := by
    have h := Real.rpow_le_rpow_of_nonpos
      (mul_pos hK (Real.rpow_pos_of_pos hy _)) hKy (neg_nonpos.mpr ht)
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le] at h
    convert h using 1 <;> congr 1 <;> ring
  have hlog : ell ≤ θ⁻¹ * x ^ (-θ) :=
    o2C2w_logLoss x θ hx hθ (by linarith)
  have hlog0 : 0 ≤ ell := by
    have hh := Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa using hx1))
    dsimp [ell]
    linarith
  have hpowA : x ^ (-2 - θ) ≤ x ^ (-2 - η) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  have hpowX : x ^ (-(2 * q + 9 / 2)) ≤ x ^ (-(9 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith [hm.2.2.2.1])
  have hpowC : x ^ (-q - 3 - θ) ≤ x ^ (-(9 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith [hm.2.2.2.2])
  have hpowYB : y ^ (N - 2 - 2 * N * θ / (q + 2)) ≤ y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy hy1 hm.1
  have hpowYC : y ^ (N - 1 - N / (q + 2)) ≤ y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy hy1 hm.2.1
  have hpowYD : y ^ (2 * N - 2 - (1 + 2 * θ) * N / (q + 2)) ≤ y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy hy1 hm.2.2.1
  have hA : P * x ^ (-(2 : ℝ)) * ell ≤ Ca * x ^ (-2 - η) := by
    calc
      _ ≤ P * x ^ (-(2 : ℝ)) * (θ⁻¹ * x ^ (-θ)) := by gcongr
      _ = Ca * x ^ (-2 - θ) := by
        rw [show -2 - θ = (-2 : ℝ) + -θ by ring, Real.rpow_add hx]
        dsimp [Ca]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpowA hCa
  have hB : 2 * θ⁻¹ ^ 2 * x ^ (-(2 * q + 9 / 2)) * y ^ (N - 2) * a ^ (-θ) ≤
      Cb * (y * x ^ (-(9 : ℝ))) := by
    calc
      _ ≤ 2 * θ⁻¹ ^ 2 * x ^ (-(2 * q + 9 / 2)) * y ^ (N - 2) *
          (K ^ (-θ) * y ^ (-2 * N * θ / (q + 2))) := by gcongr; exact haPower θ hθ.le
      _ = Cb * (y ^ (N - 2 - 2 * N * θ / (q + 2)) * x ^ (-(2 * q + 9 / 2))) := by
        rw [show N - 2 - 2 * N * θ / (q + 2) =
          (N - 2) + (-2 * N * θ / (q + 2)) by ring, Real.rpow_add hy]
        dsimp [Cb]
        ring
      _ ≤ _ := by gcongr
  have hCterm : 2 * Q * x ^ (-q - 3) * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) * ell ≤
      Cc * (y * x ^ (-(9 : ℝ))) := by
    have hpa : a ^ (-(1 / 2 : ℝ)) ≤ K ^ (-(1 / 2 : ℝ)) * y ^ (-N / (q + 2)) := by
      convert haPower (1 / 2) (by norm_num) using 1 <;> congr 1 <;> ring
    calc
      _ ≤ 2 * Q * x ^ (-q - 3) * (K ^ (-(1 / 2 : ℝ)) * y ^ (-N / (q + 2))) *
          y ^ (N - 1) * (θ⁻¹ * x ^ (-θ)) := by gcongr
      _ = Cc * (y ^ (N - 1 - N / (q + 2)) * x ^ (-q - 3 - θ)) := by
        rw [show N - 1 - N / (q + 2) = (N - 1) + (-N / (q + 2)) by ring,
          show -q - 3 - θ = (-q - 3) + -θ by ring,
          Real.rpow_add hy, Real.rpow_add hx]
        dsimp [Cc]
        ring
      _ ≤ _ := by gcongr
  have hD : 2 * θ⁻¹ ^ 2 * x ^ (-(2 * q + 9 / 2)) * a ^ (-(1 / 2 : ℝ) - θ) *
      y ^ (2 * N - 2) ≤ Cd * (y * x ^ (-(9 : ℝ))) := by
    have hpa : a ^ (-(1 / 2 : ℝ) - θ) ≤
        K ^ (-(1 / 2 : ℝ) - θ) * y ^ (-(1 + 2 * θ) * N / (q + 2)) := by
      convert haPower (1 / 2 + θ) (by positivity) using 1 <;> congr 1 <;> ring
    calc
      _ ≤ 2 * θ⁻¹ ^ 2 * x ^ (-(2 * q + 9 / 2)) *
          (K ^ (-(1 / 2 : ℝ) - θ) * y ^ (-(1 + 2 * θ) * N / (q + 2))) *
          y ^ (2 * N - 2) := by gcongr
      _ = Cd * (y ^ (2 * N - 2 - (1 + 2 * θ) * N / (q + 2)) * x ^ (-(2 * q + 9 / 2))) := by
        rw [show 2 * N - 2 - (1 + 2 * θ) * N / (q + 2) =
          (2 * N - 2) + (-(1 + 2 * θ) * N / (q + 2)) by ring, Real.rpow_add hy]
        dsimp [Cd]
        ring
      _ ≤ _ := by gcongr
  have hsum := add_le_add (add_le_add (add_le_add hA hB) hCterm) hD
  calc
    _ ≤ Ca * x ^ (-2 - η) + (Cb + Cc + Cd) * (y * x ^ (-(9 : ℝ))) := by
      convert hsum using 1 <;> ring
    _ ≤ C * x ^ (-2 - η) + C * (y * x ^ (-(9 : ℝ))) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [C]
        linarith
      · apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [C]
        linarith
    _ = _ := by ring


/-- Graph node O2-D2 (BTHETA-RERUN §5): the entire corrected a-term
envelope integrates to C B (|u|^(-2-eta)+|V||u|^(-9)), with C fixed
before the endpoints, V, amplitude, and source function. All logarithmic
moments and both new saturated contributions are proved internally.
Here a=|u_C(V)|, x=|u|, y=|V|; B is the source amplitude (C epsilon in
application). Supplying the actual kernel and BTheta-prime clauses from
complete predecessors remains separate; no full graph export is claimed. -/
theorem o2D2_correctedThetaIntegral (N q θ η K : ℝ)
    (hN : 4 ≤ N) (hq : (7 / 8 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 3) (hθη : θ ≤ η) (hK : 0 < K) :
    ∃ C > 0, ∀ a x y B : ℝ, 0 < a → a ≤ x → x ≤ 1 → 0 < y → y ≤ 1 →
      K * y ^ (2 * N / (q + 2)) ≤ a → 0 ≤ B →
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc a x) →
      (∀ s ∈ Icc a x,
        let X := x ^ (q + 2)
        let T := s ^ (q + 2)
        let Y := y ^ (2 * N - 1)
        |f s| ≤ B * (Real.sqrt (s / x) * ((T + Y) * T / ((X + Y) ^ 2 * s)) *
          (s ^ (-(2 : ℝ)) + s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N) * min 1 ((Y / T) ^ 2) +
            (if Y < T then T⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
              (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0))) *
                (1 + Real.log (1 / s))) →
      (∫ s in a..x, |f s|) ≤ C * B * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ))) := by
  obtain ⟨C, hC, hcost⟩ := o2D2_correctedThetaCosts N q θ η K hN hq hq1 hθ hθ1 hθη hK
  refine ⟨C, hC, ?_⟩
  intro a x y B ha hax hx1 hy hy1 hKy hB f hf hbound
  have hx : 0 < x := ha.trans_le hax
  have hmoment := o2D2_correctedThetaMomentBound ha hax hx1 hy
    (by linarith : -(1 / 2 : ℝ) < q) hθ (by linarith) hB hf hbound
  let X := x ^ (q + 2)
  let ell := 1 + Real.log (1 / x)
  let P := 1 / (q + 1 / 2) + 1 / (q + 1 / 2) ^ 2
  let Q := 1 / (q + 3 / 2) + 1 / (q + 3 / 2) ^ 2
  have hXa : (x ^ (-(1 / 2 : ℝ)) / X) * x ^ (q + 1 / 2) = x ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_sub hx, ← Real.rpow_add hx]
    congr 1 <;> ring
  have hXb : x ^ (-(1 / 2 : ℝ)) / X ^ 2 = x ^ (-(2 * q + 9 / 2)) := by
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
    congr 1 <;> ring
  have hXc : (x ^ (-(1 / 2 : ℝ)) / X ^ 2) * x ^ (q + 3 / 2) = x ^ (-q - 3) := by
    rw [hXb, ← Real.rpow_add hx]
    congr 1 <;> ring
  have haExp : a ^ (-(1 / 2 : ℝ)) * a ^ (-θ) = a ^ (-(1 / 2 : ℝ) - θ) := by
    rw [← Real.rpow_add ha]
    congr 1 <;> ring
  have hraw :
      (x ^ (-(1 / 2 : ℝ)) / X) * (P * x ^ (q + 1 / 2) * ell) +
        (2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * y ^ (N - 2)) * (θ⁻¹ ^ 2 * a ^ (-θ)) +
        (2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) *
          (Q * x ^ (q + 3 / 2) * ell) +
        (2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (2 * N - 2)) *
          (θ⁻¹ ^ 2 * a ^ (-θ)) =
      P * x ^ (-(2 : ℝ)) * ell +
        2 * θ⁻¹ ^ 2 * x ^ (-(2 * q + 9 / 2)) * y ^ (N - 2) * a ^ (-θ) +
        2 * Q * x ^ (-q - 3) * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) * ell +
        2 * θ⁻¹ ^ 2 * x ^ (-(2 * q + 9 / 2)) * a ^ (-(1 / 2 : ℝ) - θ) * y ^ (2 * N - 2) := by
    calc
      _ = P * ((x ^ (-(1 / 2 : ℝ)) / X) * x ^ (q + 1 / 2)) * ell +
        2 * θ⁻¹ ^ 2 * (x ^ (-(1 / 2 : ℝ)) / X ^ 2) * y ^ (N - 2) * a ^ (-θ) +
        2 * Q * ((x ^ (-(1 / 2 : ℝ)) / X ^ 2) * x ^ (q + 3 / 2)) *
          a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) * ell +
        2 * θ⁻¹ ^ 2 * (x ^ (-(1 / 2 : ℝ)) / X ^ 2) *
          (a ^ (-(1 / 2 : ℝ)) * a ^ (-θ)) * y ^ (2 * N - 2) := by ring
      _ = _ := by rw [hXa, hXc, hXb, haExp]
  change (∫ s in a..x, |f s|) ≤ B * _ at hmoment
  rw [hraw] at hmoment
  have hc := mul_le_mul_of_nonneg_left (hcost a x y ha hax hx1 hy hy1 hKy) hB
  exact hmoment.trans (by convert hc using 1 <;> ring)

end CriticalCollapse.O2Chain
