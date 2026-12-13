module

public import CriticalCollapse.Proofs.BnChainB.ActualPolygon
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Geom

/-- Graph node BNCD-U1 (BNCD-CLOSE §3.4), actual compact-family
assembly. The complete BN-05 conclusion uses one solution and its
derived second chart; R and Z retain all their clauses. The polygon
supplies every integration segment, closure-interior and regular-centre
input, including the vertices. Only continuity of the source endpoint
and its standing strict width are used to choose the common length.
The centre lapse derivatives are derived from the equations. -/
theorem bncdU1_of_source_family
    {E : Set ℝ} {Λ uIn εstar κ₁ : ℝ} {X a₀ : ℝ → ℝ}
    {I J : ℝ → Set ℝ} {χ : ℝ → ℝ → ℝ}
    {Dmax cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hE : IsCompact E) (huIn : uIn ∈ Ioo (-1 : ℝ) 0)
    (hRange : E ⊆ Ioo (0 : ℝ) (min εstar (Elem.eps1 uIn)))
    (hXc : ContinuousOn X E) (hX : ∀ ε ∈ E, Elem.uEps ε < X ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εstar,
      kM uIn (Elem.uEps ε) (X ε) ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartLapse (J ε) (χ ε) (Ω ε))
        (paperChartField (χ ε) (r ε)) (paperChartField (χ ε) (φ ε)) ∧
      (∀ p ∈ cone ε, Ω ε p = Ωd ε p ∧ r ε p = rd ε p ∧ φ ε p = φd ε p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p = 0 ∧ Ω ε p = 1 ∧
        partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p = 1/2 ∧
        hawkingMass Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p = 0 ∧
        φ ε p = (1-ε)*a₀ p.1) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
        0 < partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartField (χ ε) (r ε)) p))
    (hBncdR : ∃ m > 0, ∀ ε ∈ E, ∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
      m ≤ partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p ∧
      m*(p.2-p.1) ≤ r ε p ∧ ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ r ε p)
    (hBncdZ : ∃ M > 0, ∀ ε ∈ E, ∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
      M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
      |partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p|+
      |partialV (kM uIn (Elem.uEps ε) (X ε)) (φ ε) p|+
      |partialV (kM uIn (Elem.uEps ε) (X ε)) (fun q => Real.log (Ω ε q)) p|+
      |φ ε p| ≤ M) :
    ∃ C > 0, ∀ ε ∈ E,
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
        |partialU (kM uIn (Elem.uEps ε) (X ε)) (r ε) p|+
        |partialU (kM uIn (Elem.uEps ε) (X ε)) (φ ε) p|+
        |partialU (kM uIn (Elem.uEps ε) (X ε)) (fun q => Real.log (Ω ε q)) p| ≤ C) ∧
      (∀ t : ℝ, (t,t) ∈ kM uIn (Elem.uEps ε) (X ε) →
        partialU (kM uIn (Elem.uEps ε) (X ε)) (fun q => Real.log (Ω ε q)) (t,t) = 0 ∧
        partialV (kM uIn (Elem.uEps ε) (X ε)) (fun q => Real.log (Ω ε q)) (t,t) = 0) := by
  have hu : ∀ ε ∈ E, uIn < Elem.uEps ε := by
    intro ε hε
    exact ((Elem.bn01_between_iff huIn.2 huIn.1 (hRange hε).1).mpr
      ((hRange hε).2.trans_le (min_le_right _ _))).1
  obtain ⟨L,hL,hgeom⟩ := bncdU1_polygon_length hE hXc hu hX
  obtain ⟨m,hm,hR⟩ := hBncdR
  obtain ⟨M,hM,hZ⟩ := hBncdZ
  obtain ⟨C,hC,hbound⟩ := bncdU1_of_bounds Λ m M L hm hM hL
  obtain ⟨c₀,hc₀,hB⟩ := hBn05
  refine ⟨C,hC,?_⟩
  intro ε hε
  have he : ε ∈ Ioo (0 : ℝ) εstar :=
    ⟨(hRange hε).1,(hRange hε).2.trans_le (min_le_left _ _)⟩
  obtain ⟨_,hs,_,_,hcen,_,_,_,_⟩ := hB ε he
  have hrc := bncdU1_polygon_centre (hu ε hε) (hX ε hε) hs
    (fun t ht => (hcen (t,t) ⟨ht,rfl⟩).1)
    (fun t ht => (hcen (t,t) ⟨ht,rfl⟩).2.2.2.1)
    (fun p hp => (hZ ε hε p hp).2.2.1)
  have hn : ∀ t : ℝ, (t,t) ∈ kM uIn (Elem.uEps ε) (X ε) → Ω ε (t,t) = 1 :=
    fun t ht => (hcen (t,t) ⟨ht,rfl⟩).2.1
  have hcl := (bncdU1_polygon_geometry (hu ε hε) (hX ε hε)).1
  refine ⟨hbound (X ε) _ _ _ _ hs hcl hrc hn (hgeom ε hε) (hR ε hε) (hZ ε hε),?_⟩
  intro t ht
  exact bncdU1_centre_lapse_zero hs hrc hn ht (hcl ht)

end CriticalCollapse.BnChainB
