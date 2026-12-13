module

public import CriticalCollapse.Proofs.BnChainC.SourceStrip

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set Bnc181 Gcc258

/-- Graph nodes BNC09-Rp-ID and BNC09-THM:
the actual source width eta0=min(deltaL/2,|u_epsilon_a|/2) embeds
the entire corner domain in the backward polygon and the outgoing
edge in its literal source cone. Both endpoint inequalities follow
from BN-01 and the source width, without a separate domain assumption. -/
theorem bnc09_source_corner_embedding
    {q Λ uIn εa εb ε₂ εStar ε η X : ℝ} {P : ℝ → Prop}
    (hε : ε ∈ Icc εa εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (hu : uIn < 0) (hu1 : |uIn| < 1) (hη : 0 < η)
    (hsmall : η ≤ min (bncLeftWidth q Λ uIn εa εb/2) (|Elem.uEps εa|/2))
    (hX : 0 ≤ X) :
    uIn ≤ Elem.uEps ε-η ∧ Elem.uEps ε+η ≤ X ∧
    bnc04Domain (Elem.uEps ε-η) (Elem.uEps ε) (Elem.uEps ε+η) ⊆
      bnc04Domain uIn (Elem.uEps ε) X ∧
    ∀ v ∈ Icc (Elem.uEps ε) (Elem.uEps ε+η),
      (Elem.uEps ε,v) ∈ {p : ℝ × ℝ | p.1=Elem.uEps ε ∧ p.2 ∈ Icc (Elem.uEps ε) X} := by
  have hab : εa ≤ εb := hε.1.trans hε.2
  have hea : 0 < εa := (hJ ⟨le_rfl,hab⟩).1
  have heb : 0 < εb := (hJ ⟨hab,le_rfl⟩).1
  have he : 0 < ε := (hJ hε).1
  have hlo := Elem.bn01_strictAntiOn.antitoneOn he heb hε.2
  have hhi := Elem.bn01_strictAntiOn.antitoneOn hea he hε.1
  have hδ := bnc0901B_source_width (q := q) (Λ := Λ) hab hu hu1 hJ
  have hδle : bncLeftWidth q Λ uIn εa εb ≤ Elem.uEps εb-uIn := min_le_right _ _
  have hηL : η ≤ bncLeftWidth q Λ uIn εa εb/2 := hsmall.trans (min_le_left _ _)
  have hηR : η ≤ |Elem.uEps εa|/2 := hsmall.trans (min_le_right _ _)
  rw [abs_of_neg (Elem.uEps_neg hea)] at hηR
  have hl : uIn ≤ Elem.uEps ε-η := by linarith
  have hr : Elem.uEps ε+η ≤ X := by linarith [Elem.uEps_neg hea]
  refine ⟨hl,hr,?_,?_⟩
  · intro p hp
    exact ⟨hl.trans hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hr⟩
  · intro v hv
    exact ⟨rfl,hv.1,hv.2.trans hr⟩

end CriticalCollapse.BnChainC
