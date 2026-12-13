module

public import CriticalCollapse.Proofs.CextO3.C3Iteration
public import CriticalCollapse.Proofs.CextO3.C3Pasting

@[expose] public section

namespace CriticalCollapse.CextO3

open Set CentreExt

/--: the fixed restart times remain between the
initial C3 triangle and the final closed triangle. -/
theorem c3RestartTime_bounds {a l0 : ℝ} (hl0 : 0 < l0) (hl0a : l0 ≤ a)
    (k : ℕ) : l0 ≤ c3RestartTime a l0 k ∧ c3RestartTime a l0 k ≤ a := by
  unfold c3RestartTime
  constructor
  · apply le_min hl0a
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    nlinarith
  · exact min_le_left _ _

/-- C3-UPG#cover and the termination step of:
starting with C3 on the base triangle, C3 on every far and restart
piece pastes through the fixed-size restarts and reaches the whole
closed triangle. All differentiability is within the stated domain. -/
theorem c3Upg_finiteRestart_contDiff {a l0 : ℝ} {m : ℕ}
    {f : ℝ × ℝ → ℝ}
    (hl0 : 0 < l0) (hl0a : l0 ≤ a)
    (hbase : ContDiffOn ℝ m f (centreTriangle 0 l0))
    (hpieces : ∀ k : ℕ, c3RestartTime a l0 k < a →
      ContDiffOn ℝ m f
        (c3RestartFarCap a (c3RestartTime a l0 k) (l0/4) l0) ∧
      ContDiffOn ℝ m f
        (centreTriangle (c3RestartTime a l0 k-l0/4)
          (min a (c3RestartTime a l0 k+3*l0/4)))) :
    ContDiffOn ℝ m f (centreTriangle 0 a) := by
  have hiter : ∀ k : ℕ, ContDiffOn ℝ m f
      (centreTriangle 0 (c3RestartTime a l0 k)) := by
    intro k
    induction k with
    | zero =>
      simpa [c3RestartTime, min_eq_right hl0a] using hbase
    | succ k ih =>
      let τ := c3RestartTime a l0 k
      have hτbounds := c3RestartTime_bounds hl0 hl0a k
      have hτnext : c3RestartTime a l0 (k+1) = min a (τ+3*l0/4) :=
        c3RestartTime_step hl0 k
      by_cases hτa : τ < a
      · obtain ⟨hfar,hrestart⟩ := hpieces k hτa
        rw [hτnext]
        exact c3Upg_pasteContDiff hτa (by positivity) rfl
          (by dsimp [τ] at hτbounds ⊢; linarith) ih hfar hrestart
      · have hτeq : τ = a := le_antisymm hτbounds.2 (le_of_not_gt hτa)
        rw [hτnext,hτeq]
        have hδ : 0 ≤ 3*l0/4 := by positivity
        simpa [min_eq_left (by linarith : a ≤ a+3*l0/4),τ,hτeq] using ih
  simpa [c3RestartTime_reaches (lt_of_lt_of_le hl0 hl0a) hl0] using
    hiter (Nat.ceil (4*a/(3*l0)))

/-- C3-UPG#cover,: all three classical field
orders reach the full closed triangle after finitely many restarts,
given the base, far and restart regularity outputs. -/
theorem c3Upg_finiteRestart_fields {a l0 : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hl0 : 0 < l0) (hl0a : l0 ≤ a)
    (hbase : ContDiffOn ℝ 3 Ω (centreTriangle 0 l0) ∧
      ContDiffOn ℝ 4 r (centreTriangle 0 l0) ∧
      ContDiffOn ℝ 3 φ (centreTriangle 0 l0))
    (hpieces : ∀ k : ℕ, c3RestartTime a l0 k < a →
      (ContDiffOn ℝ 3 Ω
          (c3RestartFarCap a (c3RestartTime a l0 k) (l0/4) l0) ∧
        ContDiffOn ℝ 4 r
          (c3RestartFarCap a (c3RestartTime a l0 k) (l0/4) l0) ∧
        ContDiffOn ℝ 3 φ
          (c3RestartFarCap a (c3RestartTime a l0 k) (l0/4) l0)) ∧
      (ContDiffOn ℝ 3 Ω
          (centreTriangle (c3RestartTime a l0 k-l0/4)
            (min a (c3RestartTime a l0 k+3*l0/4))) ∧
        ContDiffOn ℝ 4 r
          (centreTriangle (c3RestartTime a l0 k-l0/4)
            (min a (c3RestartTime a l0 k+3*l0/4))) ∧
        ContDiffOn ℝ 3 φ
          (centreTriangle (c3RestartTime a l0 k-l0/4)
            (min a (c3RestartTime a l0 k+3*l0/4))))) :
    ContDiffOn ℝ 3 Ω (centreTriangle 0 a) ∧
      ContDiffOn ℝ 4 r (centreTriangle 0 a) ∧
      ContDiffOn ℝ 3 φ (centreTriangle 0 a) := by
  refine ⟨c3Upg_finiteRestart_contDiff hl0 hl0a hbase.1 ?_,
    c3Upg_finiteRestart_contDiff hl0 hl0a hbase.2.1 ?_,
    c3Upg_finiteRestart_contDiff hl0 hl0a hbase.2.2 ?_⟩
  · intro k hka
    exact ⟨(hpieces k hka).1.1,(hpieces k hka).2.1⟩
  · intro k hka
    exact ⟨(hpieces k hka).1.2.1,(hpieces k hka).2.2.1⟩
  · intro k hka
    exact ⟨(hpieces k hka).1.2.2,(hpieces k hka).2.2.2⟩

end CriticalCollapse.CextO3
