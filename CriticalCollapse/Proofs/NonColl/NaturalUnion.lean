module

public import CriticalCollapse.Proofs.NonColl.FullWidth

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Geom

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE sections 2 and 6, full natural width): the common mixed
chart covers Region I, the first strip, the second strip, and every
old exterior coordinate in [0,V0]. Both strip boundaries are retained,
as is the terminal old-V endpoint. This is the actual four-piece set
identity; a comparison cutoff is not used in place of V0. -/
theorem mainNoncollapsing_fourRegionUnion
    {uIn uEps κ V₀ ξcut : ℝ} {ξCurve : ℝ → ℝ}
    (hV : 0 ≤ V₀) (hcut : ξcut ≤ κ)
    (hcurve : ∀ u ∈ Icc uIn uEps, u ≤ ξCurve u ∧ ξCurve u ≤ ξcut) :
    kM uIn uEps (V₀+κ) =
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ p.1 ≤ p.2 ∧ p.2 ≤ ξCurve p.1} ∪
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ ξCurve p.1 ≤ p.2 ∧ p.2 ≤ ξcut} ∪
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ ξcut ≤ p.2 ∧ p.2 ≤ κ} ∪
      (fun p : ℝ × ℝ => (p.1,p.2+κ)) '' (Icc uIn uEps ×ˢ Icc 0 V₀) := by
  ext p
  constructor
  · intro hp
    by_cases hκ : p.2 ≤ κ
    · left
      by_cases hξ : p.2 ≤ ξcut
      · left
        rcases le_total p.2 (ξCurve p.1) with hc | hc
        · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,hc⟩
        · exact Or.inr ⟨hp.1,hp.2.1,hc,hξ⟩
      · exact Or.inr ⟨hp.1,hp.2.1,(lt_of_not_ge hξ).le,hκ⟩
    · right
      refine ⟨(p.1,p.2-κ),⟨⟨hp.1,hp.2.1⟩,?_,?_⟩,?_⟩
      · exact sub_nonneg.mpr (le_of_not_ge hκ)
      · linarith [hp.2.2.2]
      · ext <;> dsimp <;> ring
  · rintro (((hp | hp) | hp) | ⟨q,hq,rfl⟩)
    · exact ⟨hp.1,hp.2.1,hp.2.2.1,
        hp.2.2.2.trans (((hcurve p.1 ⟨hp.1,hp.2.1⟩).2.trans hcut).trans (by linarith))⟩
    · exact ⟨hp.1,hp.2.1,(hcurve p.1 ⟨hp.1,hp.2.1⟩).1.trans hp.2.2.1,
        hp.2.2.2.trans (hcut.trans (by linarith))⟩
    · exact ⟨hp.1,hp.2.1,((hcurve p.1 ⟨hp.1,hp.2.1⟩).1.trans
        (hcurve p.1 ⟨hp.1,hp.2.1⟩).2).trans hp.2.2.1,
        hp.2.2.2.trans (by linarith)⟩
    · refine ⟨hq.1.1,hq.1.2,?_,?_⟩
      · linarith [(hcurve q.1 hq.1).1,(hcurve q.1 hq.1).2,hq.2.1]
      · linarith [hq.2.2]

end CriticalCollapse.NonColl
