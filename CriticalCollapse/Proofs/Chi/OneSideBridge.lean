module

public import CriticalCollapse.Proofs.Calc.OneSide

@[expose] public section

/-!
The scalar one-sided regularity interface for B0-REG41. The remaining bridge is the
conversion from continuous extensions of ordered coordinate partials to the multilinear extensions
in `hext`.
-/

namespace CriticalCollapse.Chi

open Set

/-- B0-REG41 ( L.359-373): for one field, the
continuous Fréchet derivative extensions required by the B0-ONESIDE theorem imply one-sided
`C^k` regularity on the closed product interval. This isolates the last regularity application
after the ordered-partial bridge. -/
theorem b0Reg41_oneField_fromDerivativeExtensions {I : Set ℝ} (hI : I.OrdConnected)
    (hInt : I.Nontrivial) {a : ℝ} (ha : a < 0) (k : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (I ×ˢ Ioo a 0))
    (hf0 : ContinuousOn f (I ×ˢ Ioc a 0))
    (hext : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ∃ F : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × ℝ) ℝ,
        ContinuousOn F (I ×ˢ Ioc a 0) ∧
          EqOn F (iteratedFDerivWithin ℝ j f (I ×ˢ Ioo a 0)) (I ×ˢ Ioo a 0)) :
    ContDiffOn ℝ k f (I ×ˢ Ioc a 0) :=
  CriticalCollapse.Calc.b0Oneside_contDiffOn hI hInt ha k hf hf0 hext

end CriticalCollapse.Chi
