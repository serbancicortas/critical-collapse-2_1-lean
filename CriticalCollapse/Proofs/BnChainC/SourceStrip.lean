module

public import CriticalCollapse.Proofs.BnChainC.SourceIdentification

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 CentreExt Gcc258 Loc4 Loc4b GtCt14 Bnc238 SmallSet2.Unique GGGou2

/-- Graph node BNC09-01B:
the prescribed source strip width is positive on every nonempty
compact parameter interval. The short-side restriction follows from
BN-01, rather than from a separate width assumption. -/
theorem bnc0901B_source_width {q Λ uIn εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hab : εa ≤ εb) (hu : uIn < 0) (hu1 : |uIn| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P)) :
    0 < bncLeftWidth q Λ uIn εa εb := by
  have heb := hJ ⟨hab,le_rfl⟩
  have he1 : εb < Elem.eps1 uIn := heb.2.trans_le
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hue := ((Elem.bn01_between_iff hu (by linarith [(abs_lt.mp hu1).1]) heb.1).mpr he1).1
  have hM : 4 ≤ bncFamilyRadius q Λ εa := by
    unfold bncFamilyRadius
    nlinarith [abs_nonneg Λ,sq_nonneg (bncA2 q εa)]
  have h14 : 0 < delta14 (bncFamilyRadius q Λ εa) := (delta14_properties hM le_rfl).1
  have hOp := linOpConstant_pos (bncFamilyRadius q Λ εa) (by linarith)
  have hsum : 0 < sumOpConstant (bncFamilyRadius q Λ εa) := by
    unfold sumOpConstant
    positivity
  exact lt_min (lt_min h14 (one_div_pos.mpr (by positivity))) (sub_pos.mpr hue)

/-- Graph node BNC09-01B, full chosen-family
BN-05 input: the actual prescribed positive width simultaneously
identifies every admissible triangle and transfers all source top-jet
and residual bounds to the entire ambient closed left strip.
No width, datum norm or unknown-solution derivative bound is assumed. -/
theorem bnc0901B_source_export
    {q Λ uIn εa εb ε₂ εStar κ₁ : ℝ} {P : ℝ → Prop}
    {X : ℝ → ℝ} {Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hu : uIn < 0) (huIn : |uIn| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (hX : ∀ ε ∈ Icc εa εb, Elem.uEps ε ≤ X ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-q*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)) :
    let δ := bncLeftWidth q Λ uIn εa εb
    let K := max (bncKL3 (bncFamilyRadius q Λ εa) (bncA2 q εa) (bncA3 q εa))
      (4*(1+bncA2 q εa))
    0 < δ ∧ ∀ ε ∈ Icc εa εb,
      (∀ a : ℝ, uIn ≤ a → a+δ ≤ Elem.uEps ε →
        let S := bncSigma Λ (bncCentreDatum q ε) a δ
        EqOn (Ω ε) (fun p => Real.exp (toNullField S.2.1 p)) (centreTriangle a (a+δ)) ∧
        EqOn (r ε) (toNullField S.1) (centreTriangle a (a+δ)) ∧
        EqOn (φ ε) (toNullField S.2.2) (centreTriangle a (a+δ)) ∧
        ContDiffOn ℝ 3 (φ ε) (centreTriangle a (a+δ)) ∧
        ContDiffOn ℝ 3 (fun p => Real.log (Ω ε p)) (centreTriangle a (a+δ)) ∧
        ContDiffOn ℝ 4 (r ε) (centreTriangle a (a+δ))) ∧
      (∀ p ∈ leftStrip uIn (Elem.uEps ε) δ,
        let D := bnc04Domain uIn (Elem.uEps ε) (X ε)
        (|partialU D (partialU D (φ ε)) p|+
          |partialU D (partialU D (partialV D (φ ε))) p|+
          |partialU D (partialU D (partialU D (φ ε))) p| ≤ 8*K) ∧
        (∀ w : List Bool, w.length=3 →
          |wordPartial D w (φ ε) p|+|wordPartial D w (fun z => Real.log (Ω ε z)) p| ≤ 8*K) ∧
        (∀ w : List Bool, w.length=4 → |wordPartial D w (r ε) p| ≤ 8*K)) := by
  intro δ K
  have hδ := bnc0901B_source_width (q := q) (Λ := Λ) hab hu huIn hJ
  have identification := bnc0901B_of_bn05 hq hΛ huIn hJ hδ le_rfl hX hBn05
  obtain ⟨c₀,hc₀,hB⟩ := hBn05
  refine ⟨hδ,?_⟩
  intro ε hε
  refine ⟨identification ε hε,?_⟩
  have heStar : ε ∈ Ioo (0:ℝ) εStar :=
    ⟨(hJ hε).1,(hJ hε).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨hs,_,_,hcen,_,hpos,_,_⟩ := hB ε heStar
  have hTD : centreTriangle uIn (Elem.uEps ε) ⊆ bnc04Domain uIn (Elem.uEps ε) (X ε) := by
    intro p hp
    exact ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,hp.2.2.trans (hX ε hε)⟩
  apply bnc0901B_logarithmic_left_strip hq hΛ hε hJ huIn hδ le_rfl (hX ε hε) hs
  · intro p hp hlt
    exact hpos p (hTD hp) (by change ¬p.1=p.2; exact hlt.ne)
  · intro t ht
    have hp : (t,t) ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) :=
      ⟨ht.1,ht.2,le_rfl,ht.2.trans (hX ε hε)⟩
    obtain ⟨hr,hΩ,hrv,_,hφ⟩ := hcen (t,t) ⟨hp,rfl⟩
    refine ⟨hr,hrv,hΩ,?_⟩
    rw [hφ]
    unfold bncCentreDatum
    ring

end CriticalCollapse.BnChainC
