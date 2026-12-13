module

public import CriticalCollapse.Proofs.RiiOwnerB.DvPhiEstimate

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.1): the exact negative-coordinate
power integral on a source segment, for every exponent other than -1. -/
theorem power_segment_integral {u a s : ℝ} (hua : u ≤ a) (ha : a < 0)
    (hs : s + 1 ≠ 0) :
    (∫ t in u..a, (-t) ^ s) =
      (|u| ^ (s + 1) - |a| ^ (s + 1)) / (s + 1) := by
  let F : ℝ → ℝ := fun t => -((-t) ^ (s + 1)) / (s + 1)
  have hc : ContinuousOn (fun t : ℝ => (-t) ^ s) (Icc u a) :=
    continuous_neg.continuousOn.rpow_const (fun t ht => Or.inl (by linarith [ht.2]))
  have hd : ∀ t ∈ uIcc u a, HasDerivAt F ((-t) ^ s) t := by
    intro t ht
    rw [uIcc_of_le hua] at ht
    have H := (((hasDerivAt_neg t).rpow_const (p := s + 1)
      (Or.inl (by linarith [ht.2] : -t ≠ 0))).neg).div_const (s + 1)
    convert H using 1
    rw [show s + 1 - 1 = s by ring]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hua)]
  dsimp only [F]
  rw [abs_of_neg ha, abs_of_neg (hua.trans_lt ha)]
  ring

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.1): an integrable source
monomial is controlled by the larger incoming radius. -/
theorem power_segment_upper {u a s : ℝ} (hua : u ≤ a) (ha : a < 0)
    (hs : -1 < s) :
    (∫ t in u..a, (-t) ^ s) ≤ |u| ^ (s + 1) / (s + 1) := by
  rw [power_segment_integral hua ha (by linarith)]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.1): a singular source monomial
is controlled by the matching endpoint radius. -/
theorem power_segment_lower {u a s : ℝ} (hua : u ≤ a) (ha : a < 0)
    (hs : s < -1) :
    (∫ t in u..a, (-t) ^ s) ≤ |a| ^ (s + 1) / (-s - 1) := by
  rw [power_segment_integral hua ha (by linarith)]
  have he : (|u| ^ (s + 1) - |a| ^ (s + 1)) / (s + 1) =
      (|a| ^ (s + 1) - |u| ^ (s + 1)) / (-s - 1) := by
    rw [show -s - 1 = -(s + 1) by ring, div_neg]
    ring
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)

end CriticalCollapse.RiiOwnerB
