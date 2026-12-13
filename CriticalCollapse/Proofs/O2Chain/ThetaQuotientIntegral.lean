module

public import CriticalCollapse.Proofs.O2Chain.ThetaQuotientProduct

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J4): the matching endpoint
pays a fixed negative endpoint power in a convergent positive moment. -/
theorem o2D2_endpointPositiveMoment (A e p b t K : ℝ)
    (hp : -1 < p) (hA : -9 ≤ A + (p + 1))
    (he : 1 ≤ e - b * t) (ht : 0 ≤ t) (hK : 0 < K) :
    ∃ C > 0, ∀ a x y : ℝ, 0 < a → a ≤ x → x ≤ 1 → 0 < y → y ≤ 1 →
      K * y ^ b ≤ a →
      x ^ A * a ^ (-t) * y ^ e * (∫ s in a..x, s ^ p) ≤
        C * y * x ^ (-(9 : ℝ)) := by
  obtain ⟨C, hC, hcost⟩ := o2D2_upperMomentCost A (e - b * t) p hp hA he
  refine ⟨K ^ (-t) * C, by positivity, ?_⟩
  intro a x y ha hax hx1 hy hy1 hmatch
  have hx : 0 < x := ha.trans_le hax
  have haPow : a ^ (-t) ≤ K ^ (-t) * y ^ (-b * t) := by
    have hh := Real.rpow_le_rpow_of_nonpos
      (mul_pos hK (Real.rpow_pos_of_pos hy _)) hmatch (neg_nonpos.mpr ht)
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le] at hh
    simpa only [mul_neg, neg_mul] using hh
  have hi0' : 0 ≤ ∫ s in a..x, s ^ p := by
    apply intervalIntegral.integral_nonneg hax
    intro s hs
    exact Real.rpow_nonneg (ha.trans_le hs.1).le _
  calc
    _ ≤ x ^ A * (K ^ (-t) * y ^ (-b * t)) * y ^ e * (∫ s in a..x, s ^ p) := by
      gcongr
    _ = K ^ (-t) * (x ^ A * y ^ (e - b * t) * (∫ s in a..x, s ^ p)) := by
      rw [show e - b * t = (-b * t) + e by ring, Real.rpow_add hy]
      ring
    _ ≤ K ^ (-t) * (C * y * x ^ (-(9 : ℝ))) := by
      exact mul_le_mul_of_nonneg_left (hcost a x y ha hax hx1 hy hy1) (by positivity)
    _ = _ := by ring

/-- Graph node O2-D2 (RR-63D-64C1 §§3.5–3.6, J4): integrate the
complete corrected BTheta-prime quotient source, including the strict
Region-II remainder. The ordinary term has only the s loss; both losses
are retained on the other terms. C precedes all endpoints and data. -/
theorem o2D2_thetaQuotientIntegral (N q η K : ℝ)
    (hN : 4 ≤ N) (hq : (7 / 8 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1 / 16) (hK : 0 < K) :
    ∃ C > 0, ∀ a x y B : ℝ, 0 < a → a ≤ x → x ≤ 1 → 0 < y → y ≤ 1 →
      K * y ^ (2 * N / (q + 2)) ≤ a → 0 ≤ B →
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc a x) →
      (∀ s ∈ Icc a x,
        let X := x ^ (q + 2)
        let T := s ^ (q + 2)
        let Y := y ^ (2 * N - 1)
        |f s| ≤ B * (Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) * s ^ q *
          (s ^ (-2 - η) +
            (s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N) * min 1 ((Y / T) ^ 2) +
              (if Y < T then T⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
                (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0)) *
              (s ^ (-η) + y ^ (-η)))) →
      (∫ s in a..x, |f s|) ≤ C * B * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ))) := by
  let A := -(2 * q + 9 / 2)
  let p := q - η
  let r := 2 * q + 3 / 2 - η
  obtain ⟨C0, hC0, hcost0⟩ := o2D2_ordinarySourceIntegral N q η K hN hq hq1 hη hη1 hK
  have hm := o2D2_thetaQuotientMargins hN hq hη1
  obtain ⟨C1, hC1, hcost1⟩ := o2D2_upperMomentCost A (N - 2 - η) p
    (by dsimp [p]; linarith) (by dsimp [A, p]; linarith) hm.1
  have he2 : 1 ≤ (N - 1 - η) - (2 * N / (q + 2)) * (1 / 2) := by
    convert hm.2.1 using 1 <;> ring
  have he3 : 1 ≤ (2 * N - 2 - η) - (2 * N / (q + 2)) * (1 / 2) := by
    convert hm.2.2 using 1 <;> ring
  obtain ⟨C2, hC2, hcost2⟩ := o2D2_endpointPositiveMoment A (N - 1 - η) r
    (2 * N / (q + 2)) (1 / 2) K (by dsimp [r]; linarith)
      (by dsimp [A, r]; linarith) he2 (by norm_num) hK
  obtain ⟨C3, hC3, hcost3⟩ := o2D2_endpointPositiveMoment A (2 * N - 2 - η) p
    (2 * N / (q + 2)) (1 / 2) K (by dsimp [p]; linarith)
      (by dsimp [A, p]; linarith) he3 (by norm_num) hK
  refine ⟨C0 + 8 * (C1 + C2 + C3), by positivity, ?_⟩
  intro a x y B ha hax hx1 hy hy1 hmatch hB f hf hbound
  have hx : 0 < x := ha.trans_le hax
  let O := fun s : ℝ => (Real.sqrt (s / x) *
    ((s ^ (q + 2) + y ^ (2 * N - 1)) / (x ^ (q + 2) + y ^ (2 * N - 1))) ^ 2) * s ^ (-3 - η)
  let e1 := x ^ A * y ^ (N - 2 - η)
  let e2 := x ^ A * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1 - η)
  let e3 := x ^ A * a ^ (-(1 / 2 : ℝ)) * y ^ (2 * N - 2 - η)
  have hcont (t : ℝ) : ContinuousOn (fun s : ℝ => s ^ t) (Icc a x) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne')
  have hint (t : ℝ) := (hcont t).intervalIntegrable_of_Icc (μ := volume) hax
  have hO : ContinuousOn O (Icc a x) :=
    ((continuousOn_id.div_const x).sqrt.mul
      ((((hcont (q + 2)).add continuousOn_const).div_const _).pow 2)).mul (hcont _)
  have hOi := hO.intervalIntegrable_of_Icc (μ := volume) hax
  have hO0 (s : ℝ) (hs : s ∈ Icc a x) : 0 ≤ O s := by
    have hs0 := ha.trans_le hs.1
    dsimp [O]; positivity
  have hObound : ∫ s in a..x, O s ≤ C0 * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ))) := by
    have hh := hcost0 a x y 1 ha hax hx1 hy hy1 hmatch zero_le_one O hO (by
      intro s hs
      rw [abs_of_nonneg (hO0 s hs)]
      simp only [one_mul]
      exact le_rfl)
    have hle : (∫ s in a..x, O s) ≤ ∫ s in a..x, |O s| :=
      intervalIntegral.integral_mono_on hax hOi (hO.abs.intervalIntegrable_of_Icc hax)
        (fun s _ => le_abs_self (O s))
    exact hle.trans (by simpa using hh)
  have hpoint (s : ℝ) (hs : s ∈ Icc a x) :
      |f s| ≤ B * (O s + 8 * (e1 * s ^ p + e2 * s ^ r + e3 * s ^ p)) := by
    have hs0 := ha.trans_le hs.1
    have hs1 := hs.2.trans hx1
    have hquad := o2D2_thetaQuotientQuadratic (q := q) (N := N) hx hs0 hs1 hy hy1 hη
    have hrem := o2D2_thetaQuotientRemainder (q := q) (N := N) hx hs0 hs1 ha hy hy1 hη
    have hord : s ^ q * s ^ (-2 - η) ≤ s ^ (-3 - η) := by
      rw [← Real.rpow_add hs0]
      apply Real.rpow_le_rpow_of_exponent_ge hs0 hs1
      linarith
    have hord' := mul_le_mul_of_nonneg_left hord
      (show 0 ≤ Real.sqrt (s / x) *
        ((s ^ (q + 2) + y ^ (2 * N - 1)) /
          (x ^ (q + 2) + y ^ (2 * N - 1))) ^ 2 by positivity)
    have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hord' hquad) hrem) hB
    exact (hbound s hs).trans (by
      convert hh using 1 <;> (try dsimp only [O, e1, e2, e3, A, p, r]) <;> ring)
  have hi := (hOi.add (((((hint p).const_mul e1).add ((hint r).const_mul e2)).add
    ((hint p).const_mul e3)).const_mul 8)).const_mul B
  have hupper : (∫ s in a..x, |f s|) ≤ B * ((∫ s in a..x, O s) +
      8 * (e1 * (∫ s in a..x, s ^ p) + e2 * (∫ s in a..x, s ^ r) +
        e3 * (∫ s in a..x, s ^ p))) := by
    calc
      _ ≤ ∫ s in a..x, B * (O s + 8 * (e1 * s ^ p + e2 * s ^ r + e3 * s ^ p)) :=
        intervalIntegral.integral_mono_on hax (hf.abs.intervalIntegrable_of_Icc hax) hi hpoint
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add hOi (((((hint p).const_mul e1).add
            ((hint r).const_mul e2)).add ((hint p).const_mul e3)).const_mul 8),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (((hint p).const_mul e1).add ((hint r).const_mul e2))
            ((hint p).const_mul e3),
          intervalIntegral.integral_add ((hint p).const_mul e1) ((hint r).const_mul e2)]
        simp only [intervalIntegral.integral_const_mul]
  have hsum := add_le_add (add_le_add (hcost1 a x y ha hax hx1 hy hy1)
    (hcost2 a x y ha hax hx1 hy hy1 hmatch)) (hcost3 a x y ha hax hx1 hy hy1 hmatch)
  have hsum' : e1 * (∫ s in a..x, s ^ p) + e2 * (∫ s in a..x, s ^ r) +
      e3 * (∫ s in a..x, s ^ p) ≤ (C1 + C2 + C3) * y * x ^ (-(9 : ℝ)) := by
    convert hsum using 1 <;> ring
  calc
    _ ≤ B * (C0 * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ))) +
        8 * ((C1 + C2 + C3) * y * x ^ (-(9 : ℝ)))) :=
      hupper.trans (mul_le_mul_of_nonneg_left
        (add_le_add hObound (mul_le_mul_of_nonneg_left hsum' (by norm_num))) hB)
    _ ≤ (C0 + 8 * (C1 + C2 + C3)) * B * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ))) := by
      nlinarith [mul_nonneg (show 0 ≤ 8 * (C1 + C2 + C3) * B by positivity)
        (show 0 ≤ x ^ (-2 - η) by positivity)]

end CriticalCollapse.O2Chain
