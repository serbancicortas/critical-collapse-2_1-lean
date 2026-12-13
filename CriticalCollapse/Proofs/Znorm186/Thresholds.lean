module

public import CriticalCollapse.Proofs.ReadyD179.Invariance

@[expose] public section
namespace CriticalCollapse.Znorm186
open ReadyD179 GtCt14

/-- Graph node CTX-L1: its explicit threshold
is positive for each admissible lower-order size. -/
theorem ctxL1_threshold_pos {k α : ℝ} (hk : 1 ≤ k) :
    0 < min 1 ((1500*k^5)^(-(1/(1-(α-1/2))))) := by
  have hk0 : 0 < k := by linarith
  positivity

/-- Graph node C3X-H2: the explicit threshold is
positive for every real size parameter, independently of F and eta2. -/
theorem deltaH2_pos (Λ α κ : ℝ) : 0 < deltaH2 Λ α κ := by
  have hM : 4 ≤ bigM2 Λ κ := by dsimp [bigM2]; nlinarith [abs_nonneg Λ,sq_nonneg κ]
  have hM0 : 0 < bigM2 Λ κ := by linarith
  have h14 : 0 < delta14 (bigM2 Λ κ) := (delta14_properties hM le_rfl).1
  have hl : 0 < smallL2 Λ κ := smallL2_pos _ _
  unfold deltaH2
  positivity

/-- Graph node C3X-H3: its explicit threshold
is positive and uses only level-two size parameters. -/
theorem delta3X_pos {Λ α κ η : ℝ} (hα : α < 1) (hκ : 1 ≤ κ) (hη : 0 ≤ η) :
    0 < delta3X Λ α κ η := by
  have hκ0 : 0 ≤ κ := by linarith
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hl : 0 ≤ smallL2 Λ κ := (smallL2_pos _ _).le
  have hstar : 0 ≤ z2Star Λ α κ η := by dsimp [z2Star]; positivity
  have hL : 0 < bigL2 Λ κ := by dsimp [bigL2,bigM2]; positivity
  have hl3 : 0 < smallL3 Λ α κ η := by dsimp [smallL3]; positivity
  have hH2 := deltaH2_pos Λ α κ
  unfold delta3X
  positivity

end CriticalCollapse.Znorm186
