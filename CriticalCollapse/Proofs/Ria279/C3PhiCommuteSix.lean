module

public import CriticalCollapse.Proofs.Rij276.CentreWeighted

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull Rij276

/-- Graph node P:main-proposition-region-i#c3-phi-estimates,
manuscript ordering (arXiv v1 L.1263): local within-domain C4 regularity
commutes VV(UV w) to U(VVV w), away from the centre. -/
theorem ribC3phi_fourth_commute_local6 {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : ∀ q ∈ D, q ∈ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D) (hf : ContDiffWithinAt ℝ 4 f D p) :
    partialU D (partialV D (partialV D (partialV D f))) p =
      partialV D (partialV D (partialU D (partialV D f))) p := by
  have hv : ContDiffWithinAt ℝ 3 (partialV D f) D p :=
    hf.fderivWithin_right_apply contDiffWithinAt_const hD (by norm_num) hp
  have hvv : ContDiffWithinAt ℝ 2 (partialV D (partialV D f)) D p :=
    hv.fderivWithin_right_apply contDiffWithinAt_const hD (by norm_num) hp
  have hnear : ∀ᶠ q in 𝓝[D] p, ContDiffWithinAt ℝ 4 f D q := by
    simpa only [insert_eq_of_mem hp] using hf.eventually (by norm_num)
  have he : partialU D (partialV D (partialV D f)) =ᶠ[𝓝[D] p]
      partialV D (partialU D (partialV D f)) := by
    filter_upwards [self_mem_nhdsWithin,hnear] with q hq hqf
    have hqv : ContDiffWithinAt ℝ 2 (partialV D f) D q :=
      hqf.fderivWithin_right_apply contDiffWithinAt_const hD (by norm_num) hq
    exact partialUV_comm_withinAt hD hq hqv (hcl q hq)
  rw [partialUV_comm_withinAt hD hp hvv (hcl p hp)]
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (he.fderivWithin_eq_of_mem hp)

end CriticalCollapse.Ria279
