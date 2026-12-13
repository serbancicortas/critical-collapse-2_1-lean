module

public import CriticalCollapse.Proofs.BnChainC.CanonicalPieces
public import CriticalCollapse.Proofs.GtCore148.HigherWords

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set BnChainA Elem Geom GtCore148 GGGou2

/-- Graph node BNCD-THM (BNCD-CLOSE §1.3 and §3.6). At a positive
retained exterior width, both late pieces are nondegenerate closed
rectangles. The within-piece derivative words equal the ambient
words through the regularity of the field, including at both ends
of the second strip and on the common edge (V=0). -/
theorem bncdThm_late_piece_derivatives {n : ℕ} {Λ a vStar ε X : ℝ}
    (ha : a < uEps ε)
    (hs : uEps ε < bnc01CommonCoordinate n vStar
      (coordV n (NCData.vCurveEps (b0c n) Λ ε (uEps ε))))
    (hzero : bnc01CommonCoordinate n vStar
      (coordV n (NCData.vCurveEps (b0c n) Λ ε (uEps ε))) <
      bnc01CommonCoordinate n vStar 0)
    (hX : bnc01CommonCoordinate n vStar 0 < X) :
    let D := kM a (uEps ε) X
    let P := bncdClosedPiece n Λ a vStar ε X
    ∀ i : Fin 6, 4 ≤ i.val →
      UniqueDiffOn ℝ (P i) ∧
      ∀ (w : List Bool) {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ w.length f D →
        EqOn (wordPartial (P i) w f) (wordPartial D w f) (P i) := by
  intro D P i hi
  let c := uEps ε
  let H := bnc01CommonCoordinate n vStar
  let s := H (coordV n (NCData.vCurveEps (b0c n) Λ ε c))
  let z := H 0
  have hD : UniqueDiffOn ℝ D :=
    LocRi191.gtContU_uniqueDiff_kM ha (hs.trans (hzero.trans hX))
  have rectangle (l h : ℝ) (hl : c ≤ l) (hh : h ≤ X) :
      D ∩ {p | l ≤ p.2 ∧ p.2 ≤ h} = Icc a c ×ˢ Icc l h := by
    ext p
    exact ⟨fun hp => ⟨⟨hp.1.1,hp.1.2.1⟩,hp.2⟩,fun hp =>
      ⟨⟨hp.1.1,hp.1.2,hp.1.2.trans (hl.trans hp.2.1),hp.2.2.trans hh⟩,hp.2⟩⟩
  have hrect4 : P 4 = Icc a c ×ˢ Icc s z := rectangle s z hs.le hX.le
  have hrect5 : P 5 = Icc a c ×ˢ Icc z X := by
    change D ∩ {p | z ≤ p.2} = _
    rw [← rectangle z X (hs.trans hzero).le le_rfl]
    ext p
    exact ⟨fun hp => ⟨hp.1,hp.2,hp.1.2.2.2⟩,fun hp => ⟨hp.1,hp.2.1⟩⟩
  have hP : UniqueDiffOn ℝ (P i) := by
    fin_cases i
    · norm_num at hi
    · norm_num at hi
    · norm_num at hi
    · norm_num at hi
    · change UniqueDiffOn ℝ (P 4)
      rw [hrect4]
      exact (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc hzero)
    · change UniqueDiffOn ℝ (P 5)
      rw [hrect5]
      exact (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc hX)
  exact ⟨hP,fun w _ hf p hp => gt22_words_subset (fun _ hq => hq.1)
    hP hD w hf hp⟩

end CriticalCollapse.BnChainC
