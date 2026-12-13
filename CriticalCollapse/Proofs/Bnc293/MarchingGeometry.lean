module

public import CriticalCollapse.Proofs.Bnc293.ApproxNear

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set

/-- Graph node BNC09-Rp-LOC#marching:
the approximant slope bound integrates to the radius lower bound on L0.
The derivative and regularity are within the actual closed cone interval. -/
theorem bnc09RpLoc_cone_radius_lower {H : ℝ} (hH : 0 < H) {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r (Icc 0 H)) (hr0 : r 0 = 0)
    (hSlope : ∀ y ∈ Icc 0 H, 1/4 ≤ derivWithin r (Icc 0 H) y) :
    ∀ y ∈ Icc 0 H, y/4 ≤ r y := by
  have hd (y : ℝ) (hy : y ∈ Icc 0 H) :
      HasDerivWithinAt (fun t => r t-t/4)
        (derivWithin r (Icc 0 H) y-1/4) (Icc 0 H) y := by
    exact (hr.differentiableOn one_ne_zero y hy).hasDerivWithinAt.sub
      ((hasDerivWithinAt_id y (Icc 0 H)).div_const 4)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) H)
    (hr.continuousOn.sub (by fun_prop : ContinuousOn (fun t : ℝ => t/4) (Icc 0 H)))
    (fun y hy => (hd y (interior_subset hy)).mono interior_subset)
    (fun y hy => sub_nonneg.mpr (hSlope y (interior_subset hy)))
  intro y hy
  have he := hm (show (0:ℝ) ∈ Icc 0 H from ⟨le_rfl,hH.le⟩) hy hy.1
  change r 0-0/4 ≤ r y-y/4 at he
  simp only [hr0,zero_div,sub_self] at he
  linarith

/-- Graph node BNC09-Rp-LOC#marching:
on the initial L-edge, y >= rho/2 gives r >= rho/8 = 2 r0. -/
theorem bnc09RpLoc_initial_L_margin {H ρ : ℝ} (hH : 0 < H) {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r (Icc 0 H)) (hr0 : r 0 = 0)
    (hSlope : ∀ y ∈ Icc 0 H, 1/4 ≤ derivWithin r (Icc 0 H) y)
    {y : ℝ} (hy : y ∈ Icc 0 H) (hρy : ρ/2 ≤ y) :
    2*(ρ/16) ≤ r y := by
  have he := bnc09RpLoc_cone_radius_lower hH hr hr0 hSlope y hy
  linarith

/-- Graph node BNC09-Rp-LOC#marching:
the exact strip placement advances by at least half the common width. -/
theorem bnc09RpLoc_march_step (x a η : ℝ) :
    min (x+a/2) η ≤ min (max (x-a/2) 0+a) η := by
  apply min_le_min_right
  linarith [le_max_left (x-a/2) 0]

/-- Graph node BNC09-Rp-LOC#marching:
any march with the source progress inequality reaches eta by ceil(2 eta/a)
steps. This is the finite arithmetic termination, not an existence premise. -/
theorem bnc09RpLoc_march_termination {a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    {x : ℕ → ℝ} (hx0 : x 0 = 0) (hxη : ∀ n, x n ≤ η)
    (hstep : ∀ n, min (x n+a/2) η ≤ x (n+1)) :
    x ⌈2*η/a⌉₊ = η := by
  have hind (n : ℕ) : min ((n:ℝ)*a/2) η ≤ x n := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,zero_div,hx0,min_eq_left hη.le]
      exact le_rfl
    | succ n ih =>
      have he := hstep n
      by_cases hn : (n:ℝ)*a/2 ≤ η
      · rw [min_eq_left hn] at ih
        have hm := min_le_min_right η (show ((n+1:ℕ):ℝ)*a/2 ≤ x n+a/2 by
          push_cast
          nlinarith)
        exact hm.trans he
      · rw [min_eq_right (le_of_not_ge hn)] at ih
        have hm : η ≤ x n+a/2 := by linarith
        rw [min_eq_right hm] at he
        exact (min_le_right _ _).trans he
  have hc := Nat.le_ceil (2*η/a)
  have hb : η ≤ (⌈2*η/a⌉₊:ℝ)*a/2 := by
    have he := (div_le_iff₀ ha).mp hc
    linarith
  have he := hind ⌈2*η/a⌉₊
  rw [min_eq_right hb] at he
  exact le_antisymm (hxη _) he

end CriticalCollapse.Bnc293
