module

public import CriticalCollapse.Proofs.Ode4.BN08FirstJets
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Ode4

open Set

/-- Graph node BN-08 (BRANCH-NEGATIVE L270-L278): positivity on the compact null
segment extends to a uniform transverse neighbourhood within a closed side. Positivity
on the original whole side is not assumed. -/
theorem bn08_positive_collar
    {a b l u x0 : ℝ} {f : ℝ × ℝ → ℝ} (hab : a ≤ b) (hx0 : x0 ∈ Icc l u)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc l u))
    (hpos : ∀ y ∈ Icc a b, 0 < f (y, x0)) :
    ∃ δ > 0, ∀ p ∈ Icc a b ×ˢ Icc l u, dist p.2 x0 < δ → 0 < f p := by
  have htrace := bn08_continuous_trace hf hx0
  obtain ⟨y0, hy0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) htrace
  have hm : 0 < f (y0, x0) := hpos y0 hy0
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (f (y0, x0) / 2) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨y, x⟩ hp hdist
  have hd : dist ((y, x) : ℝ × ℝ) (y, x0) < δ := by simpa using hdist
  have h := hmod (y, x) hp (y, x0) ⟨hp.1, hx0⟩ hd
  rw [Real.dist_eq, abs_lt] at h
  have hmin' : f (y0, x0) ≤ f (y, x0) := hmin hp.1
  linarith

/-- Graph node BN-08 (BRANCH-NEGATIVE L275-L282): restricting to a thinner
closed side preserves all classical normal jets for which the original field is Cj.
This transports the source's one-point jets to the positive-radius collar. -/
theorem bn08_iterate_partialV_subset
    {D Q : Set (ℝ × ℝ)} (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D)
    (j : ℕ) : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ j f D →
      EqOn ((partialV Q)^[j] f) ((partialV D)^[j] f) Q := by
  induction j with
  | zero => intro f _ p _; rfl
  | succ j ih =>
    intro f hf p hp
    have hf1 : ContDiffOn ℝ 1 f D := hf.of_le (by norm_cast; omega)
    have heq : EqOn (partialV Q f) (partialV D f) Q := fun q hq =>
      Model2.partialV_subset hQD hQ hq (hf1.differentiableOn (by norm_num) q (hQD hq))
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact (Calc.iterate_partialV_congr j heq hp).trans
      (ih (Calc.contDiffOn_partialV hD hf) hp)

end CriticalCollapse.Ode4
