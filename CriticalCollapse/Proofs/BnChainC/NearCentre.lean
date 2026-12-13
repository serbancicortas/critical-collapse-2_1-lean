module

public import CriticalCollapse.Proofs.Bnc181.RpLoc
public import CriticalCollapse.Proofs.GGGou2.FormalRelations

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set CentreExt Bnc181 GGGou2

/--: the closed left centre strip L_epsilon in
the centre-normalized chart. -/
def leftStrip (uIn c δL : ℝ) : Set (ℝ × ℝ) :=
  centreTriangle uIn c ∩ {p | p.2-p.1 ≤ δL}

/--: the closed near-centre set in
the backward polygon; both the centre and the corner are included. -/
def nearCentre (uIn c X δ : ℝ) : Set (ℝ × ℝ) :=
  bnc04Domain uIn c X ∩ {p | p.2-p.1 ≤ δ}

/-- Graph node BNC09-THM, covering:
the minimum width covers the entire near-centre set by the left
strip and corner quadrant, including their common ingoing ray. -/
theorem bnc09Thm_cover (uIn c X δL η : ℝ) :
    nearCentre uIn c X (min δL η) ⊆ leftStrip uIn c δL ∪ bnc09Quadrant c η := by
  intro p hp
  have hgapL := hp.2.trans (min_le_left δL η)
  have hgapQ := hp.2.trans (min_le_right δL η)
  rcases hp.1 with ⟨hu,huc,huv,_⟩
  rcases le_total p.2 c with hv | hv
  · exact Or.inl ⟨⟨hu,huv,hv⟩,hgapL⟩
  · exact Or.inr ⟨⟨by linarith,huc⟩,⟨hv,by linarith⟩⟩

/-- Graph node BNC09-THM, estimate assembly: once the scalar residual and all top-jet rows have
been transferred to the actual solution on the two covering sets,
the source constants delta=min(delta_L,eta_3) and C=8 K_L+C_Q
work uniformly for every epsilon. Rows here are analytic inputs,
not fragments named as complete graph predecessor conclusions. -/
theorem bnc09Thm_bound_assembly {J : Set ℝ} {uIn δL η KL CQ : ℝ}
    {c X : ℝ → ℝ} {φ ω r : ℝ → ℝ × ℝ → ℝ}
    (hδL : 0 < δL) (hη : 0 < η) (hKL : 0 ≤ KL) (hCQ : 0 ≤ CQ)
    (hLeftRows : ∀ ε ∈ J, ∀ p ∈ leftStrip uIn (c ε) δL,
      (|partialU (bnc04Domain uIn (c ε) (X ε))
          (partialU (bnc04Domain uIn (c ε) (X ε)) (φ ε)) p| +
       |partialU (bnc04Domain uIn (c ε) (X ε))
          (partialU (bnc04Domain uIn (c ε) (X ε))
            (partialV (bnc04Domain uIn (c ε) (X ε)) (φ ε))) p| +
       |partialU (bnc04Domain uIn (c ε) (X ε))
          (partialU (bnc04Domain uIn (c ε) (X ε))
            (partialU (bnc04Domain uIn (c ε) (X ε)) (φ ε))) p| ≤ 8*KL) ∧
      (∀ w : List Bool, w.length=3 →
        |wordPartial (bnc04Domain uIn (c ε) (X ε)) w (φ ε) p| +
          |wordPartial (bnc04Domain uIn (c ε) (X ε)) w (ω ε) p| ≤ 8*KL) ∧
      (∀ w : List Bool, w.length=4 →
        |wordPartial (bnc04Domain uIn (c ε) (X ε)) w (r ε) p| ≤ 8*KL))
    (hQuadrantRows : ∀ ε ∈ J, ∀ p ∈ bnc09Quadrant (c ε) η,
      (|partialU (bnc04Domain uIn (c ε) (X ε))
          (partialU (bnc04Domain uIn (c ε) (X ε)) (φ ε)) p| +
       |partialU (bnc04Domain uIn (c ε) (X ε))
          (partialU (bnc04Domain uIn (c ε) (X ε))
            (partialV (bnc04Domain uIn (c ε) (X ε)) (φ ε))) p| +
       |partialU (bnc04Domain uIn (c ε) (X ε))
          (partialU (bnc04Domain uIn (c ε) (X ε))
            (partialU (bnc04Domain uIn (c ε) (X ε)) (φ ε))) p| ≤ CQ) ∧
      (∀ w : List Bool, w.length=3 →
        |wordPartial (bnc04Domain uIn (c ε) (X ε)) w (φ ε) p| +
          |wordPartial (bnc04Domain uIn (c ε) (X ε)) w (ω ε) p| ≤ CQ) ∧
      (∀ w : List Bool, w.length=4 →
        |wordPartial (bnc04Domain uIn (c ε) (X ε)) w (r ε) p| ≤ CQ)) :
    0 < min δL η ∧ ∀ ε ∈ J, ∀ p ∈ nearCentre uIn (c ε) (X ε) (min δL η),
      (|partialU (bnc04Domain uIn (c ε) (X ε))
          (partialU (bnc04Domain uIn (c ε) (X ε)) (φ ε)) p| +
       |partialU (bnc04Domain uIn (c ε) (X ε))
          (partialU (bnc04Domain uIn (c ε) (X ε))
            (partialV (bnc04Domain uIn (c ε) (X ε)) (φ ε))) p| +
       |partialU (bnc04Domain uIn (c ε) (X ε))
          (partialU (bnc04Domain uIn (c ε) (X ε))
            (partialU (bnc04Domain uIn (c ε) (X ε)) (φ ε))) p| ≤ 8*KL+CQ) ∧
      (∀ w : List Bool, w.length=3 →
        |wordPartial (bnc04Domain uIn (c ε) (X ε)) w (φ ε) p| +
          |wordPartial (bnc04Domain uIn (c ε) (X ε)) w (ω ε) p| ≤ 8*KL+CQ) ∧
      (∀ w : List Bool, w.length=4 →
        |wordPartial (bnc04Domain uIn (c ε) (X ε)) w (r ε) p| ≤ 8*KL+CQ) := by
  refine ⟨lt_min hδL hη, ?_⟩
  intro ε hε p hp
  rcases bnc09Thm_cover uIn (c ε) (X ε) δL η hp with hL | hQ
  · obtain ⟨hs,ht,hr⟩ := hLeftRows ε hε p hL
    exact ⟨hs.trans (le_add_of_nonneg_right hCQ),
      fun w hw => (ht w hw).trans (le_add_of_nonneg_right hCQ),
      fun w hw => (hr w hw).trans (le_add_of_nonneg_right hCQ)⟩
  · obtain ⟨hs,ht,hr⟩ := hQuadrantRows ε hε p hQ
    have hC : CQ ≤ 8*KL+CQ := le_add_of_nonneg_left (by positivity)
    exact ⟨hs.trans hC,fun w hw => (ht w hw).trans hC,fun w hw => (hr w hw).trans hC⟩

end CriticalCollapse.BnChainC
