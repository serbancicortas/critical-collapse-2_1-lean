module

public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.BnChainA.DataContinuity

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology

/-- Graph node BNC-01, the actual retained domain has the stated
polygon image under the constructed common coordinate
. Every point in the polygon is reached;
this is not merely convexity of an independently declared set. -/
theorem bnc01_retained_domain_image {n : ℕ} (hn : 1 ≤ n)
    {uIn uS vStar B : ℝ} (hu : uIn < uS) (hS : uS ≤ vStar)
    (hvStar : vStar < 0) (hB : 0 ≤ B) :
    let H := bnc01CommonCoordinate n vStar
    (fun p : ℝ × ℝ => (p.1,H p.2)) ''
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uS ∧ B0.b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ B} =
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uS ∧ p.1 ≤ p.2 ∧ p.2 ≤ H B} := by
  intro H
  have hm := (bnc01_common_smooth hn hvStar).2.1
  have hA : B0.b0VGamma n uIn < B :=
    (B0.b0Vchart_neg ((hu.le.trans hS).trans_lt hvStar)).trans_le hB
  have hcIn : H (B0.b0VGamma n uIn)=uIn :=
    bnc01_common_centre hn hvStar (hu.le.trans hS)
  have hd := (bnc01_common_compact_charts hn hvStar hA).1
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨hp.1,hp.2.1,?_,hm.monotone hp.2.2.2⟩
    rw [← bnc01_common_centre hn hvStar (hp.2.1.trans hS)]
    exact hm.monotone hp.2.2.1
  · intro hq
    have hξ : q.2 ∈ Icc (H (B0.b0VGamma n uIn)) (H B) :=
      ⟨by rw [hcIn]; exact hq.1.trans hq.2.2.1,hq.2.2.2⟩
    let V := Function.invFunOn H (Icc (B0.b0VGamma n uIn) B) q.2
    have hV : V ∈ Icc (B0.b0VGamma n uIn) B := hd.mapsTo_inv hξ
    have he : H V=q.2 := hd.rightInvOn hξ
    refine ⟨(q.1,V),⟨hq.1,hq.2.1,?_,hV.2⟩,?_⟩
    · apply hm.le_iff_le.mp
      rw [bnc01_common_centre hn hvStar (hq.2.1.trans hS)]
      change q.1 ≤ H V
      rw [he]
      exact hq.2.2.1
    · exact Prod.ext rfl he

/-- Graph node BNC-01, exact centre and convex polygon for the whole
compact epsilon range. The one coordinate
is constructed before epsilon. The endpoint and source-domain image
are explicit, and the polygon has unique within-domain derivatives. -/
theorem bnc01_family_polygon {n : ℕ} (hn : 1 ≤ n)
    {εa εb uIn vStar B : ℝ} (hεa : 0 < εa)
    (hStar : Elem.uEps εa < vStar) (hvStar : vStar < 0) (hB : 0 ≤ B) :
    let H := bnc01CommonCoordinate n vStar
    ∀ ε ∈ Icc εa εb, uIn < Elem.uEps ε →
      (∀ u ≤ Elem.uEps ε, H (B0.b0VGamma n u)=u) ∧
      ((fun p : ℝ × ℝ => (p.1,H p.2)) ''
        {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ Elem.uEps ε ∧
          B0.b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ B} =
        Bnc181.bnc04Domain uIn (Elem.uEps ε) (H B)) ∧
      Convex ℝ (Bnc181.bnc04Domain uIn (Elem.uEps ε) (H B)) ∧
      UniqueDiffOn ℝ (Bnc181.bnc04Domain uIn (Elem.uEps ε) (H B)) := by
  intro H ε hε hu
  have he : Elem.uEps ε ≤ Elem.uEps εa :=
    Elem.bn01_strictAntiOn.antitoneOn hεa (hεa.trans_le hε.1) hε.1
  have hS : Elem.uEps ε ≤ vStar := he.trans hStar.le
  have hc : H (B0.b0VGamma n (Elem.uEps ε))=Elem.uEps ε :=
    bnc01_common_centre hn hvStar hS
  have hTop : Elem.uEps ε < H B := by
    rw [← hc]
    exact (bnc01_common_smooth hn hvStar).2.1
      ((B0.b0Vchart_neg (Elem.uEps_neg (hεa.trans_le hε.1))).trans_le hB)
  have hg := bnc01_domain_geometry hu hTop
  refine ⟨fun u hu => bnc01_common_centre hn hvStar (hu.trans hS),?_,hg.1,hg.2.1⟩
  exact bnc01_retained_domain_image hn hu hS hvStar hB

end CriticalCollapse.BnChainA
