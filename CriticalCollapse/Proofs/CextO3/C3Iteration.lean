module

public import CriticalCollapse.Proofs.CextO3.C3Cover

@[expose] public section

namespace CriticalCollapse.CextO3

/-- Graph node C3-UPG, fixed restart times in:
the base reaches `min a l0`, and each later step adds `3*l0/4`
until the whole closed triangle is reached. -/
noncomputable def c3RestartTime (a l0 : ℝ) (k : ℕ) : ℝ :=
  min a (l0 + (k:ℝ)*(3*l0/4))

/-- Graph node C3-UPG, the restart-time recurrence from. -/
theorem c3RestartTime_step {a l0 : ℝ} (hl0 : 0 < l0) (k : ℕ) :
    c3RestartTime a l0 (k+1) = min a (c3RestartTime a l0 k + 3*l0/4) := by
  unfold c3RestartTime
  have hδ : 0 ≤ 3*l0/4 := by positivity
  let x := l0+(k:ℝ)*(3*l0/4)
  have hx : l0 + ((k+1:ℕ):ℝ)*(3*l0/4) = x+3*l0/4 := by
    dsimp [x]
    push_cast
    ring
  rw [hx]
  by_cases hxa : x ≤ a
  · rw [min_eq_right hxa]
  · have hax : a ≤ x := le_of_not_ge hxa
    rw [min_eq_left hax]
    have haxδ : a ≤ x+3*l0/4 := by linarith
    have haa : a ≤ a+3*l0/4 := by linarith
    rw [min_eq_left haxδ,min_eq_left haa]

/-- Graph node C3-UPG, fixed-size iteration reaches the full triangle
after at most `ceil(4a/(3l0))` restarts. -/
theorem c3RestartTime_reaches {a l0 : ℝ} (ha : 0 < a) (hl0 : 0 < l0) :
    c3RestartTime a l0 (Nat.ceil (4*a/(3*l0))) = a := by
  have hδ : 0 < 3*l0/4 := by positivity
  have he : 4*a/(3*l0) = a/(3*l0/4) := by field_simp
  have hc : a/(3*l0/4) ≤ (Nat.ceil (4*a/(3*l0)):ℝ) := by
    rw [← he]
    exact Nat.le_ceil _
  have haN : a ≤ (Nat.ceil (4*a/(3*l0)):ℝ)*(3*l0/4) :=
    (div_le_iff₀ hδ).mp hc
  unfold c3RestartTime
  rw [min_eq_left]
  linarith

end CriticalCollapse.CextO3
