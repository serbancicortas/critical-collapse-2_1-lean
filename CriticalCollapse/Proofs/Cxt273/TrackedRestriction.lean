module

public import CriticalCollapse.Proofs.CextO2.WordBounds
public import CriticalCollapse.Proofs.CextO2.Monotonicity

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt Loc4b CextO2
open scoped ENNReal

/-- Graph node C3-UPG#base, tracked scalar restriction:
source weighted derivative sizes restrict to uniquely differentiable
subdomains and pass to equal representatives there. -/
theorem weightedSize_mono_congr {Q D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {n : ℕ} {α : ℝ} (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q)
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ n f D) (he : EqOn g f Q) :
    c3xWeightedDerivativeSize n α Q g ≤ c3xWeightedDerivativeSize n α D f := by
  unfold c3xWeightedDerivativeSize
  refine iSup_mono fun d => ?_
  apply zSemi_mono_congr hQD
  intro p hp
  exact (CtxHol.ctxHol_word_congr he (List.ofFn d) hp).trans (word_subset hQD hQ hD n hf d hp)

/-- Graph node C3-UPG#base, tracked geometry restriction: source unweighted Holder derivative sizes restrict to uniquely
differentiable subdomains and pass to equal representatives there. -/
theorem holderSize_mono_congr {Q D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {n : ℕ} {β : ℝ} (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q)
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ n f D) (he : EqOn g f Q) :
    c3xHolderDerivativeSize n β Q g ≤ c3xHolderDerivativeSize n β D f := by
  unfold c3xHolderDerivativeSize
  refine iSup_mono fun d => ?_
  apply holderSemi_mono_congr hQD
  intro p hp
  exact (CtxHol.ctxHol_word_congr he (List.ofFn d) hp).trans (word_subset hQD hQ hD n hf d hp)

end CriticalCollapse.Cxt273
