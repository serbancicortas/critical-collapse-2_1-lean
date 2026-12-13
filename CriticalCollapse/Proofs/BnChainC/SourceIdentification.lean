module

public import CriticalCollapse.Proofs.BnChainC.LeftStripBounds
public import CriticalCollapse.Model.HawkingMass

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 CentreExt Gcc258 Loc4 Loc4b GtCt14 Bnc238 SmallSet2.Unique

/-- Graph node BNC09-01B, conditional only
on the complete chosen-family BN-05 export. Both source charts,
all cone data, all regular-centre clauses including mass, both
strict positivity clauses and both uniform initial-cone lower bounds
are retained in hBn05. The proof projects the clauses it uses.
Every admissible triangle is identified with its canonical Sigma,
with classical regularity up to its closed edges. -/
theorem bnc0901B_of_bn05
    {q Λ uIn εa εb ε₂ εStar κ₁ δ : ℝ} {P : ℝ → Prop}
    {X : ℝ → ℝ} {Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (huIn : |uIn| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (hδ : 0 < δ) (hwidth : δ ≤ bncLeftWidth q Λ uIn εa εb)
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
    ∀ ε ∈ Icc εa εb, ∀ a : ℝ, uIn ≤ a → a+δ ≤ Elem.uEps ε →
      let S := bncSigma Λ (bncCentreDatum q ε) a δ
      EqOn (Ω ε) (fun p => Real.exp (toNullField S.2.1 p)) (centreTriangle a (a+δ)) ∧
      EqOn (r ε) (toNullField S.1) (centreTriangle a (a+δ)) ∧
      EqOn (φ ε) (toNullField S.2.2) (centreTriangle a (a+δ)) ∧
      ContDiffOn ℝ 3 (φ ε) (centreTriangle a (a+δ)) ∧
      ContDiffOn ℝ 3 (fun p => Real.log (Ω ε p)) (centreTriangle a (a+δ)) ∧
      ContDiffOn ℝ 4 (r ε) (centreTriangle a (a+δ)) := by
  obtain ⟨c₀,hc₀,hB⟩ := hBn05
  intro ε hε a ha hb
  have heStar : ε ∈ Ioo (0:ℝ) εStar := by
    have hm : bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P ≤ εStar :=
      (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨(hJ hε).1, (hJ hε).2.trans_le hm⟩
  obtain ⟨hs,_,_,hcentre,_,hpositive,_,_⟩ := hB ε heStar
  have hTD : centreTriangle uIn (Elem.uEps ε) ⊆ bnc04Domain uIn (Elem.uEps ε) (X ε) := by
    intro p hp
    exact ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,hp.2.2.trans (hX ε hε)⟩
  have hu : uIn < Elem.uEps ε := by linarith
  have hT := uniqueDiffOn_centreTriangle hu
  have hsT := GtMisc.gt19_solution_two (Model2.isDoubleNullSolution_mono hs hTD hT)
  have hcen (t : ℝ) (ht : t ∈ Icc uIn (Elem.uEps ε)) :
      r ε (t,t)=0 ∧ partialV (centreTriangle uIn (Elem.uEps ε)) (r ε) (t,t)=1/2 ∧
      Ω ε (t,t)=1 ∧ φ ε (t,t)=bncCentreDatum q ε t := by
    have hpT : (t,t) ∈ centreTriangle uIn (Elem.uEps ε) := ⟨ht.1,le_rfl,ht.2⟩
    obtain ⟨hr,hΩ,hrv,_,hφ⟩ := hcentre (t,t) ⟨hTD hpT,rfl⟩
    refine ⟨hr,?_,hΩ,?_⟩
    · rw [Model2.partialV_subset hTD hT hpT
        (hs.2.2.2.1.differentiableOn (by norm_num) _ (hTD hpT))]
      exact hrv
    · rw [hφ]
      unfold bncCentreDatum
      ring
  obtain ⟨hF,hn2,_⟩ := bnc0901S_datumBounds hq hε hJ huIn hδ ha
    (show a+δ ≤ Elem.uEps ε/2 by linarith [Elem.uEps_neg heStar.1])
  exact bnc0901B_triangle hΛ hδ ha hb (hwidth.trans (min_le_left _ _)) hF hn2 hsT
    (fun p hp hlt => hpositive p (hTD hp) (by
      change ¬ p.1=p.2
      exact hlt.ne)) hcen

end CriticalCollapse.BnChainC
