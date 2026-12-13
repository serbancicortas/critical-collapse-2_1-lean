module

public import CriticalCollapse.Proofs.Ria279.LapseSecondFormula

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull

/-- Graph node RIB-LAPSE2, background comparison (RI-GAPS-B L180–182):
the second outgoing derivative of a C2 background restricts to the
solution domain in the frozen within-domain convention. -/
theorem ribLapse2_second_restrict {D E : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hsub : D ⊆ E) (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E)
    (hf : ContDiffOn ℝ 2 f E) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D f) p = partialV E (partialV E f) p := by
  have he : EqOn (partialV D f) (partialV E f) D := fun q hq =>
    Model2.partialV_subset hsub hD hq (hf.differentiableOn (by norm_num) q (hsub hq))
  rw [partialV_congr he hp]
  exact Model2.partialV_subset hsub hD hp (differentiableWithinAt_partialV hf hE (hsub hp))

end CriticalCollapse.Ria279
