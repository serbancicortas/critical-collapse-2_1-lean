module

public import CriticalCollapse.Proofs.Cext206.MixedGeometry
public import CriticalCollapse.Proofs.Bnc181.Main
public import Mathlib

@[expose] public section

namespace CriticalCollapse.BnChainE

open Set Bnc181

/-- Graph node BND-EXT, compact retained polygon
. -/
theorem bndExt_compact_polygon (a c X : ℝ) : IsCompact (bnc04Domain a c X) := by
  have he : bnc04Domain a c X =
      (Icc a c ×ˢ Icc a X) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
    ext p
    constructor
    · intro h
      exact ⟨⟨⟨h.1,h.2.1⟩,⟨h.1.trans h.2.2.1,h.2.2.2⟩⟩,h.2.2.1⟩
    · rintro ⟨⟨hu,hv⟩,huv⟩
      exact ⟨hu.1,hu.2,huv,hv.2⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)

/-- Graph node BND-EXT, openness step
: a relatively open development in
the larger polygon that contains the retained compact polygon
contains a positive lower enlargement of that polygon. The proof
clamps both coordinates and works at the centre endpoint too. -/
theorem bndExt_positive_width {a c X : ℝ} (hac : a < c) (hcX : c < X)
    {D : Set (ℝ × ℝ)}
    (hopen : ∃ O, IsOpen O ∧ D = O ∩ bnc04Domain (a-1) c X)
    (hcontains : bnc04Domain a c X ⊆ D) :
    ∃ σ > 0, σ < 1 ∧ bnc04Domain (a-σ) c X ⊆ D := by
  obtain ⟨O,hO,hD⟩ := hopen
  have hKO : bnc04Domain a c X ⊆ O := by
    intro p hp
    have hh := hcontains hp
    rw [hD] at hh
    exact hh.1
  obtain ⟨δ,hδ,hδO⟩ := (bndExt_compact_polygon a c X).exists_cthickening_subset_open hO hKO
  let σ := min (δ/2) (1/2)
  have hσ : 0 < σ := lt_min (by positivity) (by norm_num)
  have hσ1 : σ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hσδ : σ ≤ δ := (min_le_left _ _).trans (by linarith)
  refine ⟨σ,hσ,hσ1,?_⟩
  intro p hp
  let q : ℝ × ℝ := (max p.1 a,max p.2 a)
  have hq : q ∈ bnc04Domain a c X := by
    refine ⟨le_max_right _ _,max_le hp.2.1 hac.le,
      max_le_max hp.2.2.1 le_rfl,max_le hp.2.2.2 (hac.trans hcX).le⟩
  have hd (x : ℝ) (hx : a-σ ≤ x) : |x-max x a| ≤ σ := by
    by_cases hxa : x ≤ a
    · rw [max_eq_right hxa,abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left (le_of_not_ge hxa),sub_self,abs_zero]
      exact hσ.le
  have hpq : dist p q ≤ δ := by
    rw [Prod.dist_eq,max_le_iff]
    exact ⟨(hd p.1 hp.1).trans hσδ,
      (hd p.2 (hp.1.trans hp.2.2.1)).trans hσδ⟩
  have hpO := hδO (Metric.mem_cthickening_of_dist_le p q δ _ hq hpq)
  rw [hD]
  exact ⟨hpO,⟨by linarith [hp.1],hp.2⟩⟩

/-- Graph node BND-EXT, extension restriction
: a continued classical solution on
the relatively open development yields the complete positive-width
extension, with centre normalization, positive radius, old-solution
agreement and the same closed top data. The continuation and
comparison needed to supply D are still separate source obligations. -/
theorem bndExt_of_continued_solution
    {Λ a c X : ℝ} (hac : a < c) (hcX : c < X)
    {D : Set (ℝ × ℝ)} {Ω r φ ΩB rB φB : ℝ × ℝ → ℝ} {datum : ℝ → ℝ}
    (hopen : ∃ O, IsOpen O ∧ D = O ∩ bnc04Domain (a-1) c X)
    (hcontains : bnc04Domain a c X ⊆ D)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (heq : EqOn Ω ΩB (bnc04Domain a c X) ∧
      EqOn r rB (bnc04Domain a c X) ∧ EqOn φ φB (bnc04Domain a c X))
    (hc : ∀ p ∈ D ∩ centerLine,
      r p=0 ∧ partialV D r p=1/2 ∧ Ω p=1 ∧ φ p=datum p.1)
    (hpos : ∀ p ∈ D, p ∉ centerLine → 0 < r p) :
    ∃ σ > 0, σ < 1 ∧ ∃ Ωe re φe : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (bnc04Domain (a-σ) c X) Ωe re φe ∧
      (EqOn Ωe ΩB (bnc04Domain a c X) ∧
        EqOn re rB (bnc04Domain a c X) ∧ EqOn φe φB (bnc04Domain a c X)) ∧
      (∀ p ∈ bnc04Domain (a-σ) c X ∩ centerLine,
        re p=0 ∧ partialV (bnc04Domain (a-σ) c X) re p=1/2 ∧ Ωe p=1 ∧ φe p=datum p.1) ∧
      (∀ p ∈ bnc04Domain (a-σ) c X, p ∉ centerLine → 0 < re p) ∧
      (∀ ξ ∈ Icc c X, Ωe (c,ξ)=ΩB (c,ξ) ∧ re (c,ξ)=rB (c,ξ) ∧ φe (c,ξ)=φB (c,ξ)) := by
  obtain ⟨σ,hσ,hσ1,hsub⟩ := bndExt_positive_width hac hcX hopen hcontains
  have hK := Cext206.bn17_uniqueDiff (by linarith : a-σ<c) hcX
  refine ⟨σ,hσ,hσ1,Ω,r,φ,Model2.isDoubleNullSolution_mono hs hsub hK,heq,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hr,hv,hΩ,hφ⟩ := hc p ⟨hsub hp.1,hp.2⟩
    refine ⟨hr,?_,hΩ,hφ⟩
    rw [Model2.partialV_subset hsub hK hp.1
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hsub hp.1))]
    exact hv
  · exact fun p hp => hpos p (hsub hp)
  · intro ξ hξ
    have hp : (c,ξ) ∈ bnc04Domain a c X := ⟨hac.le,le_rfl,hξ.1,hξ.2⟩
    exact ⟨heq.1 hp,heq.2.1 hp,heq.2.2 hp⟩

end CriticalCollapse.BnChainE
