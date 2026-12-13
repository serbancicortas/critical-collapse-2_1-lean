module

public import CriticalCollapse.Proofs.BnChainA.MarchingDomains

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set

/-- Graph node BNC09-Rp-LOC#marching:
the literal clipped strip schedule, with its fixed width, positive steps,
half-width progress and ceiling termination. -/
theorem bnc09RpLoc_marching_schedule {a H : ℝ} (ha : 0 < a) (hH : 0 < H) :
    ∃ x : ℕ → ℝ,
      x 0=0 ∧ (∀ k, 0 ≤ x k ∧ x k ≤ H) ∧
      (∀ k, 0 < x (k+1)) ∧
      (∀ k, x (k+1)=min (max (x k-a/2) 0+a) H) ∧
      (∀ k, min (x k+a/2) H ≤ x (k+1)) ∧ x ⌈2*H/a⌉₊=H := by
  let x : ℕ → ℝ := fun n => Nat.rec 0 (fun _ t => min (max (t-a/2) 0+a) H) n
  have hx0 : x 0=0 := rfl
  have hxnext (n : ℕ) : x (n+1)=min (max (x n-a/2) 0+a) H := rfl
  have hxpos (n : ℕ) : 0 < x (n+1) := by
    rw [hxnext]
    exact lt_min (by linarith [le_max_right (x n-a/2) 0]) hH
  have hbounds (n : ℕ) : 0 ≤ x n ∧ x n ≤ H := by
    cases n with
    | zero => exact ⟨le_rfl,hH.le⟩
    | succ n => exact ⟨(hxpos n).le,min_le_right _ _⟩
  have hprogress (n : ℕ) : min (x n+a/2) H ≤ x (n+1) := by
    rw [hxnext]
    exact Bnc293.bnc09RpLoc_march_step _ _ _
  exact ⟨x,hx0,hbounds,hxpos,hxnext,hprogress,
    Bnc293.bnc09RpLoc_march_termination ha hH hx0 (fun k => (hbounds k).2) hprogress⟩

end CriticalCollapse.BnChainA
