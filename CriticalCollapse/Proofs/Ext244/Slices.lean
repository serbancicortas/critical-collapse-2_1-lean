module

public import CriticalCollapse.Proofs.Cm232.ScalarMain
public import CriticalCollapse.Proofs.Bt233.Edges

/- Reused from the partial analytic development, with source references and
within-domain conventions retained. -/

@[expose] public section
namespace CriticalCollapse.Ext244
open Set

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L87):
the mixed radius jets are the within-domain vertical jets of
partialU r, including at boundary points. -/
theorem p52gLr_mixed_radius_slice {k j : ℕ} {D : Set (ℝ × ℝ)}
    {J : Set ℝ} {r : ℝ × ℝ → ℝ} {u v : ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ (k+1:ℕ) r D) (hJ : UniqueDiffOn ℝ J)
    (htrace : ∀ v ∈ J, (u,v) ∈ D) (hv : v ∈ J) (hj : j ≤ k) :
    iteratedDerivWithin j (fun v => partialU D r (u,v)) J v =
      partialU D ((partialV D)^[j] r) (u,v) := by
  rw [← Bt233.iterate_partialV_trace hJ hD htrace j
    ((Calc.contDiffOn_partialU hD hr).of_le (by exact_mod_cast hj)) v hv]
  exact Calc.iterate_partialV_partialU_comm hD hcl j
    (hr.of_le (by exact_mod_cast (Nat.add_le_add_right hj 1))) (htrace v hv)

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L87–88):
the mixed logarithmic jet is the vertical jet of the source quotient
(partialU r)/r. Positivity and regularity are only on the stated domain. -/
theorem p52gLr_mixed_log_slice {k j : ℕ} {D : Set (ℝ × ℝ)}
    {J : Set ℝ} {r : ℝ × ℝ → ℝ} {u v : ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ (k+1:ℕ) r D) (hpos : ∀ p ∈ D, 0 < r p)
    (hJ : UniqueDiffOn ℝ J) (htrace : ∀ v ∈ J, (u,v) ∈ D)
    (hv : v ∈ J) (hj : j ≤ k) :
    partialU D ((partialV D)^[j] (fun p => Real.log (r p))) (u,v) =
      iteratedDerivWithin j (fun v => partialU D r (u,v)/r (u,v)) J v := by
  have hlog : ContDiffOn ℝ (k+1:ℕ) (fun p => Real.log (r p)) D :=
    hr.log (fun p hp => (hpos p hp).ne')
  have hquot : ContDiffOn ℝ j (fun p => partialU D r p/r p) D :=
    ((Calc.contDiffOn_partialU hD hr).of_le (by exact_mod_cast hj)).div
      (hr.of_le (by exact_mod_cast (hj.trans (Nat.le_succ k))))
      (fun p hp => (hpos p hp).ne')
  have he : EqOn (partialU D (fun p => Real.log (r p)))
      (fun p => partialU D r p/r p) D := by
    intro p hp
    exact (Cm232.log_coefficients hD
      (hr.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hpos hp).1
  rw [← Calc.iterate_partialV_partialU_comm hD hcl j
    (hlog.of_le (by exact_mod_cast (Nat.add_le_add_right hj 1))) (htrace v hv),
    Calc.iterate_partialV_congr j he (htrace v hv)]
  exact Bt233.iterate_partialV_trace hJ hD htrace j hquot v hv

end CriticalCollapse.Ext244
