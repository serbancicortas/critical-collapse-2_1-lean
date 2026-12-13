module

public import CriticalCollapse.Proofs.Eiib299.Main

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory

/-- Graph node RII-DVPHI-B (RII-MAIN-GAPS §5.4): the exact integrable
inverse-radius power on a horizontal matching-curve segment. -/
theorem integral_neg_three_halves_le {u a : ℝ} (hua : u ≤ a) (ha : a < 0) :
    ∫ t in u..a, (-t) ^ (-(3 / 2) : ℝ) ≤ 2 * |a| ^ (-(1 / 2) : ℝ) := by
  let F : ℝ → ℝ := fun t => 2 * (-t) ^ (-(1 / 2) : ℝ)
  have hc : ContinuousOn (fun t : ℝ => (-t) ^ (-(3 / 2) : ℝ)) (Icc u a) :=
    continuous_neg.continuousOn.rpow_const (fun t ht => Or.inl (by linarith [ht.2]))
  have hd : ∀ t ∈ uIcc u a, HasDerivAt F ((-t) ^ (-(3 / 2) : ℝ)) t := by
    intro t ht
    rw [uIcc_of_le hua] at ht
    have hnt : -t ≠ 0 := by linarith [ht.2]
    have hh := ((hasDerivAt_neg t).rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl hnt)).const_mul 2
    convert hh using 1
    norm_num
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hua)
  rw [hi]
  dsimp only [F]
  rw [abs_of_neg ha]
  have hu : 0 ≤ (-u) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
  linarith

/-- Graph node RII-DVPHI-B (RII-MAIN-GAPS §5.4): the two weighted source
powers follow from the horizontal transport identity, the full two-term
integrand estimate and the matching-curve trace estimate. The coefficient is
independent of the point once T,G,K are fixed. This is an analytic intermediate
lemma: the full graph root still has to instantiate its actual source fields. -/
theorem dvPhi_weighted_firstBound {u a Y N q T G K B Bcurve : ℝ} {g : ℝ → ℝ}
    (hua : u ≤ a) (ha : a < 0) (hY : 0 < Y) (hq : 0 ≤ q)
    (hT : 0 ≤ T) (hG : 0 ≤ G) (hK : 0 ≤ K)
    (htransport : B = Bcurve - ∫ t in a..u, g t)
    (htrace : |Bcurve| ≤ T * Y ^ (N - 1))
    (hbound : ∀ t ∈ Icc u a,
      |g t| ≤ G * ((-t) ^ (q + 1 / 2) + Y ^ (2 * N - 1) * (-t) ^ (-(3 / 2) : ℝ)))
    (hcurve : Y ^ N * |a| ^ (-(1 / 2) : ℝ) ≤ K) :
    |B| ≤ (T + G / (q + 3 / 2) + 2 * G * K) *
      (Y ^ (N - 1) + |u| ^ (q + 3 / 2)) := by
  have hpow (s : ℝ) : ContinuousOn (fun t : ℝ => (-t) ^ s) (Icc u a) :=
    continuous_neg.continuousOn.rpow_const (fun t ht => Or.inl (by linarith [ht.2]))
  have hi₁ : IntervalIntegrable (fun t : ℝ => (-t) ^ (q + 1 / 2)) volume u a :=
    (hpow (q + 1 / 2)).intervalIntegrable_of_Icc hua
  have hi₂ : IntervalIntegrable (fun t : ℝ => (-t) ^ (-(3 / 2) : ℝ)) volume u a :=
    (hpow (-(3 / 2) : ℝ)).intervalIntegrable_of_Icc hua
  have hmaj := intervalIntegral.norm_integral_le_of_norm_le (f := g) hua
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hbound t ⟨ht.1.le, ht.2⟩))
    ((hi₁.add (hi₂.const_mul (Y ^ (2 * N - 1)))).const_mul G)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi₁
    (hi₂.const_mul (Y ^ (2 * N - 1))), intervalIntegral.integral_const_mul] at hmaj
  have hp₁ := Eiib299.intervalIntegral_neg_rpow_le (p := q + 1 / 2) (by linarith) hua ha
  have hp₂ := integral_neg_three_halves_le hua ha
  have hYpow : Y ^ (2 * N - 1) * |a| ^ (-(1 / 2) : ℝ) ≤ K * Y ^ (N - 1) := by
    calc
      Y ^ (2 * N - 1) * |a| ^ (-(1 / 2) : ℝ) =
          Y ^ (N - 1) * (Y ^ N * |a| ^ (-(1 / 2) : ℝ)) := by
        rw [← mul_assoc, ← Real.rpow_add hY]
        congr 2
        ring
      _ ≤ Y ^ (N - 1) * K := mul_le_mul_of_nonneg_left hcurve (by positivity)
      _ = _ := by ring
  have hInt : |∫ t in u..a, g t| ≤
      G * (|u| ^ (q + 3 / 2) / (q + 3 / 2) + 2 * K * Y ^ (N - 1)) := by
    have hh := mul_le_mul_of_nonneg_left hp₂ (by positivity : 0 ≤ Y ^ (2 * N - 1))
    have hh' : Y ^ (2 * N - 1) * (∫ t in u..a, (-t) ^ (-(3 / 2) : ℝ)) ≤
        2 * K * Y ^ (N - 1) := by nlinarith only [hh, hYpow]
    have hp₁' : (∫ t in u..a, (-t) ^ (q + 1 / 2)) ≤
        |u| ^ (q + 3 / 2) / (q + 3 / 2) := by
      simpa only [show q + 1 / 2 + 1 = q + 3 / 2 by ring] using hp₁
    have hmaj' : |∫ t in u..a, g t| ≤ G *
        ((∫ t in u..a, (-t) ^ (q + 1 / 2)) +
          Y ^ (2 * N - 1) * (∫ t in u..a, (-t) ^ (-(3 / 2) : ℝ))) := by
      simpa only [Real.norm_eq_abs] using hmaj
    exact hmaj'.trans (mul_le_mul_of_nonneg_left (add_le_add hp₁' hh') hG)
  have htri : |B| ≤ T * Y ^ (N - 1) +
      G * (|u| ^ (q + 3 / 2) / (q + 3 / 2) + 2 * K * Y ^ (N - 1)) := by
    rw [htransport, intervalIntegral.integral_symm]
    simpa only [sub_neg_eq_add] using
      (abs_add_le Bcurve (∫ t in u..a, g t)).trans (add_le_add htrace hInt)
  have hP : 0 ≤ |u| ^ (q + 3 / 2) := by positivity
  have hQ : 0 ≤ Y ^ (N - 1) := by positivity
  have hden : 0 < q + 3 / 2 := by linarith
  have hcross₁ : 0 ≤ (T + 2 * G * K) * |u| ^ (q + 3 / 2) := by positivity
  have hcross₂ : 0 ≤ (G / (q + 3 / 2)) * Y ^ (N - 1) := by positivity
  have hrearr : T * Y ^ (N - 1) +
      G * (|u| ^ (q + 3 / 2) / (q + 3 / 2) + 2 * K * Y ^ (N - 1)) =
      (T + 2 * G * K) * Y ^ (N - 1) + (G / (q + 3 / 2)) * |u| ^ (q + 3 / 2) := by ring
  rw [hrearr] at htri
  nlinarith only [htri, hcross₁, hcross₂]

end CriticalCollapse.RiiOwnerB
