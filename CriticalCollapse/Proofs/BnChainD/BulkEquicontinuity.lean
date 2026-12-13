module

public import CriticalCollapse.Proofs.BnChainD.Bulk

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set

/-- Graph node BNC09-07: uniform continuity
of the coefficient/source families and equicontinuity of the initial
second jets give equicontinuity of the transported jets on the WHOLE
closed strip, jointly in both coordinates. The transport coordinate
starts at zero after shifting xi=u+delta_J/2. No initial third
u-derivative or equicontinuity of the unknown second jets is assumed. -/
theorem bnc0907_bulk_equicontinuity {a b H K B M : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M)
    {y α β : ℕ → ℝ → ℝ → ℝ}
    (hode : ∀ n, ∀ u ∈ Icc a b, ∀ t ∈ Icc 0 H,
      HasDerivWithinAt (y n u) (α n u t*y n u t+β n u t) (Icc 0 H) t)
    (hα : ∀ n, ∀ u ∈ Icc a b, ∀ t ∈ Icc 0 H, |α n u t| ≤ K)
    (hβ : ∀ n, ∀ u ∈ Icc a b, ∀ t ∈ Icc 0 H, |β n u t| ≤ B)
    (hy : ∀ n, ∀ u ∈ Icc a b, ∀ t ∈ Icc 0 H, |y n u t| ≤ M)
    (hcoef : ∀ δ > 0, ∃ η > 0, ∀ n, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |u-v| < η → ∀ t ∈ Icc 0 H, |α n u t-α n v t| ≤ δ)
    (hsource : ∀ δ > 0, ∃ η > 0, ∀ n, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |u-v| < η → ∀ t ∈ Icc 0 H, |β n u t-β n v t| ≤ δ)
    (hinit : ∀ δ > 0, ∃ η > 0, ∀ n, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |u-v| < η → |y n u 0-y n v 0| ≤ δ) :
    ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      ∀ q ∈ Icc a b ×ˢ Icc 0 H, dist p q < δ →
        |y n p.1 p.2-y n q.1 q.2| < ε := by
  have htime (n : ℕ) (u : ℝ) (hu : u ∈ Icc a b) (s : ℝ) (hs : s ∈ Icc 0 H)
      (t : ℝ) (ht : t ∈ Icc 0 H) : |y n u s-y n u t| ≤ (K*M+B)*|s-t| := by
    have hh := (convex_Icc (0:ℝ) H).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hode n u hu) (fun v hv => show ‖α n u v*y n u v+β n u v‖ ≤ K*M+B from by
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (by
          rw [abs_mul]
          exact add_le_add (mul_le_mul (hα n u hu v hv) (hy n u hu v hv) (abs_nonneg _) hK)
            (hβ n u hu v hv))) ht hs
    simpa only [Real.norm_eq_abs] using hh
  intro ε hε
  have hcont : ContinuousAt (fun d : ℝ => gronwallBound d K (d*(M+1)) H) 0 := by
    unfold gronwallBound
    split_ifs <;> fun_prop
  have hzero : gronwallBound 0 K (0*(M+1)) H = 0 := by
    simp only [zero_mul,gronwallBound_ε0_δ0]
  have he := hcont.eventually (eventually_lt_nhds (hzero ▸ (by linarith : (0:ℝ)<ε/2)))
  obtain ⟨d₀,hd₀,hsmall⟩ := Metric.mem_nhds_iff.mp he
  let d := d₀/2
  have hd : 0 < d := by positivity
  have hGr : gronwallBound d K (d*(M+1)) H < ε/2 :=
    hsmall (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd] using
      (show d < d₀ by dsimp [d]; linarith))
  obtain ⟨η₁,hη₁,h₁⟩ := hcoef d hd
  obtain ⟨η₂,hη₂,h₂⟩ := hsource d hd
  obtain ⟨η₃,hη₃,h₃⟩ := hinit d hd
  let δ := min η₁ (min η₂ (min η₃ (ε/(2*(K*M+B+1)))))
  have hδ : 0 < δ := lt_min hη₁ (lt_min hη₂ (lt_min hη₃ (by positivity)))
  refine ⟨δ,hδ,?_⟩
  intro n p hp q hq hpq
  have hu : |p.1-q.1| < δ := by
    have hh : |p.1-q.1| ≤ dist p q := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      exact le_max_left _ _
    exact hh.trans_lt hpq
  have ht : |p.2-q.2| < δ := by
    have hh : |p.2-q.2| ≤ dist p q := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      exact le_max_right _ _
    exact hh.trans_lt hpq
  have hu1 : |p.1-q.1| < η₁ := hu.trans_le (min_le_left _ _)
  have hu2 : |p.1-q.1| < η₂ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu3 : |p.1-q.1| < η₃ := hu.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht' : |p.2-q.2| < ε/(2*(K*M+B+1)) := ht.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcompare := bnc0907_transport_difference hK hM hd.le (by simp : H-0 ≤ H)
    (hode n p.1 hp.1) (hode n q.1 hq.1) (hα n p.1 hp.1) (hy n q.1 hq.1)
    (h₁ n p.1 hp.1 q.1 hq.1 hu1) (h₂ n p.1 hp.1 q.1 hq.1 hu2)
    (h₃ n p.1 hp.1 q.1 hq.1 hu3) p.2 hp.2
  have htime' := htime n q.1 hq.1 p.2 hp.2 q.2 hq.2
  have hmul := (lt_div_iff₀ (by positivity : 0 < 2*(K*M+B+1))).mp ht'
  have hnon : 0 ≤ |p.2-q.2| := abs_nonneg _
  have hh := abs_sub_le (y n p.1 p.2) (y n q.1 p.2) (y n q.1 q.2)
  nlinarith

end CriticalCollapse.BnChainD
