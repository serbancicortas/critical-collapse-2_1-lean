module

public import CriticalCollapse.Proofs.O2Chain.QuotientIntegralAssembly

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-D2 (RR-63D-64C1 §3.5): integrate the source estimate as a bound
on the actual source and ingoing coefficient term. The three smooth
weights dominate the whole second Bondi source difference. The
corrected Theta envelope is used only for the ingoing term. -/
theorem o2D2_quotientIntegral_of_sourceEnvelope (N q η k : ℝ)
    (hN : 4 ≤ N) (hq : (7 / 8 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hk : 0 < k) :
    ∃ C > 0, ∀ a x y B : ℝ, 0 < a → a ≤ x → x ≤ 1 → 0 < y → y ≤ 1 →
      k * y ^ (2 * N / (q + 2)) ≤ a → 0 ≤ B →
      ∀ f g : ℝ → ℝ,
      ContinuousOn f (Icc a x) → ContinuousOn g (Icc a x) →
      (∀ s ∈ Icc a x,
        let X := x ^ (q + 2)
        let T := s ^ (q + 2)
        let Y := y ^ (2 * N - 1)
        let W := Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2
        let P := min 1 (Y / T)
        let L := s ^ (-η) + y ^ (-η)
        |f s| ≤ B * (W * s ^ (-3 - η) +
          W * s ^ (-(5 / 2 : ℝ)) * y ^ (-N) * P * L +
          W * (T / (T + Y)) * s ^ (-(3 / 2 : ℝ)) * y ^ (-3 * N) * P ^ 3 * L) ∧
        |g s| ≤ B * W * s ^ q *
          (s ^ (-2 - η) +
            (s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N) * min 1 ((Y / T) ^ 2) +
              (if Y < T then T⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
                (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0)) * L)) →
      (∫ s in a..x, |f s| + |g s|) ≤ C * B * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ))) := by
  obtain ⟨C, hC, hsum⟩ := o2D2_quotientIntegralAssembly N q η k hN hq hq1 hη hη1 hk
  refine ⟨C, hC, ?_⟩
  intro a x y B ha hax hx1 hy hy1 hm hB f g hf hg hbound
  let X := x ^ (q + 2)
  let T := fun s : ℝ => s ^ (q + 2)
  let Y := y ^ (2 * N - 1)
  let W := fun s : ℝ => Real.sqrt (s / x) * ((T s + Y) / (X + Y)) ^ 2
  let P := fun s : ℝ => min 1 (Y / T s)
  let L := fun s : ℝ => s ^ (-η) + y ^ (-η)
  let A := fun s : ℝ => B * (W s * s ^ (-3 - η))
  let D := fun s : ℝ => B * (W s * s ^ (-(5 / 2 : ℝ)) * y ^ (-N) * P s * L s)
  let E := fun s : ℝ => B * (W s * (T s / (T s + Y)) * s ^ (-(3 / 2 : ℝ)) *
    y ^ (-3 * N) * P s ^ 3 * L s)
  have hY : 0 < Y := Real.rpow_pos_of_pos hy _
  have hT (s : ℝ) (hs : s ∈ Icc a x) : 0 < T s :=
    Real.rpow_pos_of_pos (ha.trans_le hs.1) _
  have hp (b : ℝ) : ContinuousOn (fun s : ℝ => s ^ b) (Icc a x) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne')
  have hTc : ContinuousOn T (Icc a x) := hp _
  have hW : ContinuousOn W (Icc a x) := by
    dsimp only [W]
    exact (continuousOn_id.div_const x).sqrt.mul (((hTc.add_const Y).div_const (X + Y)).pow 2)
  have hP : ContinuousOn P (Icc a x) :=
    continuousOn_const.inf (continuousOn_const.div hTc fun s hs => (hT s hs).ne')
  have hL : ContinuousOn L (Icc a x) := (hp _).add_const _
  have hR : ContinuousOn (fun s => T s / (T s + Y)) (Icc a x) :=
    hTc.div (hTc.add_const Y) (fun s hs => (add_pos (hT s hs) hY).ne')
  have hA : ContinuousOn A (Icc a x) := (hW.mul (hp _)).const_mul _
  have hD : ContinuousOn D (Icc a x) :=
    (((hW.mul (hp _)).mul_const _).mul hP |>.mul hL).const_mul _
  have hE : ContinuousOn E (Icc a x) :=
    ((((hW.mul hR).mul (hp _)).mul_const _).mul (hP.pow 3) |>.mul hL).const_mul _
  have hABC (s : ℝ) (hs : s ∈ Icc a x) : 0 ≤ A s ∧ 0 ≤ D s ∧ 0 ≤ E s := by
    have hs0 : 0 ≤ s := (ha.trans_le hs.1).le
    have hPs : 0 ≤ P s := le_min zero_le_one (div_nonneg hY.le (hT s hs).le)
    dsimp only [A, D, E]
    have : 0 ≤ W s := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have : 0 ≤ L s := by dsimp [L]; positivity
    have : 0 ≤ T s := (hT s hs).le
    exact ⟨by positivity, by positivity, by positivity⟩
  have hIntegrated := hsum a x y B ha hax hx1 hy hy1 hm hB A D E (fun s => |g s|)
    hA hD hE hg.abs (fun s hs => by
      have hpos := hABC s hs
      simp only [abs_of_nonneg hpos.1, abs_of_nonneg hpos.2.1,
        abs_of_nonneg hpos.2.2, abs_abs]
      refine ⟨?_, le_rfl, le_rfl, (hbound s hs).2⟩
      dsimp only [A, W, T, X, Y]
      apply le_of_eq
      ring)
  refine (intervalIntegral.integral_mono_on hax
    ((hf.abs.add hg.abs).intervalIntegrable_of_Icc hax)
    ((((hA.add hD).add hE).add hg.abs).abs.intervalIntegrable_of_Icc hax) ?_).trans hIntegrated
  intro s hs
  obtain ⟨hA0, hD0, hE0⟩ := hABC s hs
  change |f s| + |g s| ≤ abs (A s + D s + E s + |g s|)
  rw [abs_of_nonneg (by positivity : 0 ≤ A s + D s + E s + |g s|)]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ _ := (hbound s hs).1
    _ = A s + D s + E s := by dsimp only [A, D, E, X, Y, T, W, P, L]; ring

end CriticalCollapse.O2Chain
