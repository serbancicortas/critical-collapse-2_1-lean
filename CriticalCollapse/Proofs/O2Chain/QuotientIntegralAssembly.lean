module

public import CriticalCollapse.Proofs.O2Chain.LinearSourceIntegral
public import CriticalCollapse.Proofs.O2Chain.OrdinarySourceIntegral
public import CriticalCollapse.Proofs.O2Chain.ThetaQuotientIntegral
public import CriticalCollapse.Proofs.O2Chain.RefinedCubic

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-D2 (RR-63D-64C1 §§3.5–3.7): assemble all four
quotient-source envelopes, deriving their integral bounds internally.
The refined ordinary loss, linear minimum, cubic minimum and complete
corrected BTheta-prime remainder are stated directly. This is an analytic
source theorem; projecting the actual source into these four envelopes
from complete graph predecessors remains a separate obligation. -/
theorem o2D2_quotientIntegralAssembly (N q η K : ℝ)
    (hN : 4 ≤ N) (hq : (7 / 8 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hK : 0 < K) :
    ∃ C > 0, ∀ a x y B : ℝ, 0 < a → a ≤ x → x ≤ 1 → 0 < y → y ≤ 1 →
      K * y ^ (2 * N / (q + 2)) ≤ a → 0 ≤ B →
      ∀ f0 f1 f2 f3 : ℝ → ℝ,
      ContinuousOn f0 (Icc a x) → ContinuousOn f1 (Icc a x) →
      ContinuousOn f2 (Icc a x) → ContinuousOn f3 (Icc a x) →
      (∀ s ∈ Icc a x,
        let X := x ^ (q + 2)
        let T := s ^ (q + 2)
        let Y := y ^ (2 * N - 1)
        let W := Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2
        |f0 s| ≤ B * W * s ^ (-3 - η) ∧
        |f1 s| ≤ B * (W * s ^ (-(5 / 2 : ℝ)) * y ^ (-N) * min 1 (Y / T) *
          (s ^ (-η) + y ^ (-η))) ∧
        |f2 s| ≤ B * (W * (T / (T + Y)) * s ^ (-(3 / 2 : ℝ)) * y ^ (-3 * N) *
          (min 1 (Y / T)) ^ 3 * (s ^ (-η) + y ^ (-η))) ∧
        |f3 s| ≤ B * W * s ^ q *
          (s ^ (-2 - η) +
            (s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N) * min 1 ((Y / T) ^ 2) +
              (if Y < T then T⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
                (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0)) *
              (s ^ (-η) + y ^ (-η)))) →
      (∫ s in a..x, |f0 s + f1 s + f2 s + f3 s|) ≤
        C * B * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ))) := by
  obtain ⟨C0, hC0, hcost0⟩ := o2D2_ordinarySourceIntegral N q η K hN hq hq1 hη.le hη1 hK
  obtain ⟨C1, hC1, hcost1⟩ := o2D2_linearSourceIntegral N q η K hN hq hq1 hη.le hη1 hK
  obtain ⟨C2, hC2, hcost2⟩ := o2D2_cubicSourceIntegral N q η K hN hq hq1 hη hη1 hK
  obtain ⟨C3, hC3, hcost3⟩ := o2D2_thetaQuotientIntegral N q η K hN hq hq1 hη.le hη1 hK
  refine ⟨C0 + C1 + C2 + C3, by positivity, ?_⟩
  intro a x y B ha hax hx1 hy hy1 hmatch hB f0 f1 f2 f3 hf0 hf1 hf2 hf3 hbound
  have hx : 0 < x := ha.trans_le hax
  have hi0 := hf0.abs.intervalIntegrable_of_Icc (μ := volume) hax
  have hi1 := hf1.abs.intervalIntegrable_of_Icc (μ := volume) hax
  have hi2 := hf2.abs.intervalIntegrable_of_Icc (μ := volume) hax
  have hi3 := hf3.abs.intervalIntegrable_of_Icc (μ := volume) hax
  have h0 := hcost0 a x y B ha hax hx1 hy hy1 hmatch hB f0 hf0
    (fun s hs => (hbound s hs).1)
  have h1 := hcost1 a x y B ha hax hx1 hy hy1 hmatch hB f1 hf1
    (fun s hs => (hbound s hs).2.1)
  have h2 := hcost2 a x y B ha hax hx1 hy hy1 hmatch hB f2 hf2
    (fun s hs => (hbound s hs).2.2.1)
  have h3 := hcost3 a x y B ha hax hx1 hy hy1 hmatch hB f3 hf3
    (fun s hs => (hbound s hs).2.2.2)
  have hpoint (s : ℝ) : |f0 s + f1 s + f2 s + f3 s| ≤
      |f0 s| + |f1 s| + |f2 s| + |f3 s| := by
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have hsum := add_le_add (add_le_add (add_le_add h0 h1) h2) h3
  calc
    _ ≤ ∫ s in a..x, |f0 s| + |f1 s| + |f2 s| + |f3 s| :=
      intervalIntegral.integral_mono_on hax
        ((((hf0.add hf1).add hf2).add hf3).abs.intervalIntegrable_of_Icc hax)
        (((hi0.add hi1).add hi2).add hi3) (fun s _ => hpoint s)
    _ = (∫ s in a..x, |f0 s|) + (∫ s in a..x, |f1 s|) +
        (∫ s in a..x, |f2 s|) + (∫ s in a..x, |f3 s|) := by
      rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
        intervalIntegral.integral_add (hi0.add hi1) hi2,
        intervalIntegral.integral_add hi0 hi1]
    _ ≤ C0 * B * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ))) +
        C1 * B * y * x ^ (-(9 : ℝ)) + C2 * B * y * x ^ (-(9 : ℝ)) +
        C3 * B * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ))) := hsum
    _ ≤ (C0 + C1 + C2 + C3) * B * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ))) := by
      nlinarith [mul_nonneg (show 0 ≤ (C1 + C2) * B by positivity)
        (show 0 ≤ x ^ (-2 - η) by positivity)]

end CriticalCollapse.O2Chain
