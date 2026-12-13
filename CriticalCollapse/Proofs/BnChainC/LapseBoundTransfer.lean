module

public import CriticalCollapse.Proofs.BnChainC.LeftStripBounds
public import CriticalCollapse.Proofs.GtCore148.HigherAlgebra

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set GGGou2

/-- Graph nodes BNCD-THM, BNC-D and BN-05f, log-to-lapse
transfer: all derivative words
through order three of the squared lapse are uniformly bounded
from the log-lapse jets and the zeroth-order lapse bound. The bound
is selected before every domain and field, hence before epsilon.
This derives the lapse rows required by the source sum estimate. -/
theorem bn05f_log_to_lapse (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ B ≥ 0, ∀ (D : Set (ℝ × ℝ)) (Ω : ℝ × ℝ → ℝ),
      UniqueDiffOn ℝ D → ContDiffOn ℝ 3 Ω D →
      (∀ p ∈ D, 0 < Ω p ∧ Ω p ≤ L) →
      (∀ w : List Bool, w.length ≤ 3 → ∀ p ∈ D,
        |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C) →
      ∀ w : List Bool, w.length ≤ 3 → ∀ p ∈ D, |wordPartial D w Ω p| ≤ B := by
  obtain ⟨B,hB,hExp⟩ := GtCore148.gt22_expJets_uniform 3 C L hC hL
  refine ⟨B,hB,?_⟩
  intro D Ω hD cΩ hpos hwords w hw p hp
  have cw : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) D :=
    cΩ.log (fun q hq => (hpos q hq).1.ne')
  have hj := GtCore148.gt22_jetDist_of_words 3 hwords
  have he := hExp D hD (fun q => Real.log (Ω q)) cw hj (fun q hq => by
    rw [Real.exp_log (hpos q hq).1]
    exact (hpos q hq).2)
  have eq : EqOn Ω (fun q => Real.exp (Real.log (Ω q))) D :=
    fun q hq => (Real.exp_log (hpos q hq).1).symm
  rw [bnc0901B_words_congr eq w hp]
  exact GtCore148.gt22_words_of_jetDist w he hw p hp

end CriticalCollapse.BnChainC
