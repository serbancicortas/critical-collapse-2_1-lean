module

public import CriticalCollapse.Proofs.Riia291.SourceWeights
public import CriticalCollapse.Proofs.Riia291.ChartIdentity

@[expose] public section

namespace CriticalCollapse.Riia291

open Set

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1543–1550, L.1640–1652, L.1662–1675):
the literal source Fa, normalized-radius, and approximate-scalar bounds supply
all five inputs of the proved chart chain, with one constant chosen before
both signs of c and all source fields. -/
theorem source_chart_inputs (n : ℕ) (hn : 4 ≤ n) (CF CA CB CS : ℝ)
    (hCF : 0 ≤ CF) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (hCS : 0 ≤ CS) :
    ∃ L > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ q : ℝ × ℝ, q.2 < 0 → ∀ Fa A B approxU approxV : ℝ × ℝ → ℝ,
      let w := Eiib299.chartW n
      let weight : ℝ := |q.2| ^ (2 * n - 1)
      |Fa (w q)| ≤ CF * (|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ (-(n : ℝ)) +
        |q.1| ^ (c ^ 2) * |q.2| ^ (-2 * (n : ℝ) + 1)) →
      |A (w q)| ≤ CA * |q.1| ^ (c ^ 2) →
      |B (w q)| ≤ CB * |q.1| ^ (1 - alphaC c) *
        (1 + |q.1| ^ (c ^ 2 + 2) * |(w q).2| ^ (-c ^ 2)) →
      |2 * (n : ℝ) * weight * approxV (w q)| ≤
        CS * |q.1| ^ (-(1 / 2) : ℝ) * |q.2| ^ ((n : ℝ) - 1) →
      |approxU (w q)| ≤ CS * |q.1| ^ (-1 : ℝ) →
      |weight * Fa (w q)| ≤ L *
        (|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (c ^ 2)) ∧
      |A (w q)| ≤ L * |q.1| ^ (c ^ 2) ∧
      |weight * B (w q)| ≤ L * |q.1| ^ (1 - alphaC c) *
        (|q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 2)) ∧
      |2 * (n : ℝ) * weight * approxV (w q)| ≤
        L * |q.1| ^ (-(1 / 2) : ℝ) * |q.2| ^ ((n : ℝ) - 1) ∧
      |approxU (w q)| ≤ L * |q.1| ^ (-1 : ℝ) := by
  let L := 1 + CF + CA + CB + CS
  have hL : 0 < L := by dsimp [L]; linarith
  have hCF_L : CF ≤ L := by dsimp [L]; linarith
  have hCA_L : CA ≤ L := by dsimp [L]; linarith
  have hCB_L : CB ≤ L := by dsimp [L]; linarith
  have hCS_L : CS ≤ L := by dsimp [L]; linarith
  refine ⟨L, hL, ?_⟩
  intro c hc q hq Fa A B approxU approxV w weight hFa hA hB hV hU
  have hy : 0 < |q.2| := abs_pos.mpr hq.ne
  have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    rfl
  have hweight : weight = |q.2| ^ (2 * (n : ℝ) - 1) := by
    rw [← hcast, Real.rpow_natCast]
  have hWF := source_weighted_fa_bound hy hCF hFa
  have hvabs : |(w q).2| = |q.2| ^ (2 * n) := by simp [w, Eiib299.chartW]
  rw [hvabs] at hB
  have hWB := source_weighted_outgoing_coefficient_bound hn hc hy hCB hB
  rw [← hweight] at hWF hWB
  refine ⟨hWF.trans (mul_le_mul_of_nonneg_right hCF_L (by positivity)),
    hA.trans (mul_le_mul_of_nonneg_right hCA_L (by positivity)),
    hWB.trans ?_, hV.trans ?_, hU.trans (mul_le_mul_of_nonneg_right hCS_L (by positivity))⟩
  · rw [hweight]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCB_L (by positivity)) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCS_L (by positivity)) (by positivity)

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1543–1550): continuity of the five literal
weighted source ingredients, transported along the frozen chart. -/
theorem source_chart_inputs_continuous {n : ℕ} {P S : Set (ℝ × ℝ)}
    {Fa A B approxU approxV : ℝ × ℝ → ℝ}
    (hmap : MapsTo (Eiib299.chartW n) P S)
    (hFa : ContinuousOn Fa S) (hA : ContinuousOn A S) (hB : ContinuousOn B S)
    (hU : ContinuousOn approxU S) (hV : ContinuousOn approxV S) :
    let w := Eiib299.chartW n
    let weight : ℝ × ℝ → ℝ := fun q => |q.2| ^ (2 * n - 1)
    ContinuousOn (fun q => weight q * Fa (w q)) P ∧
    ContinuousOn (fun q => A (w q)) P ∧
    ContinuousOn (fun q => weight q * B (w q)) P ∧
    ContinuousOn (fun q => 2 * (n : ℝ) * weight q * approxV (w q)) P ∧
    ContinuousOn (fun q => approxU (w q)) P := by
  intro w weight
  have hw : Continuous w := by unfold w Eiib299.chartW; fun_prop
  have hweight : Continuous weight := by dsimp [weight]; fun_prop
  exact ⟨hweight.continuousOn.mul (hFa.comp hw.continuousOn hmap),
    hA.comp hw.continuousOn hmap,
    hweight.continuousOn.mul (hB.comp hw.continuousOn hmap),
    (continuousOn_const.mul hweight.continuousOn).mul (hV.comp hw.continuousOn hmap),
    hU.comp hw.continuousOn hmap⟩

end CriticalCollapse.Riia291
