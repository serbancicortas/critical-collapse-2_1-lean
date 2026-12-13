module

public import CriticalCollapse.Proofs.CentreGauge2.Transport
public import CriticalCollapse.Proofs.BPIds2.Identities

@[expose] public section

namespace CriticalCollapse.CentreGauge2

open Set

/-- and L.278-283; WCC2 L.770-777: the trapped
region consists of points in the solution domain with negative outgoing expansion. -/
def trappedRegion (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ D ∧ partialV D r p < 0}

/-- and L.278-283; WCC2 L.770-777: the marginal
region consists of domain points with zero outgoing expansion. -/
def marginalRegion (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ D ∧ partialV D r p = 0}

/-- and L.278-283; WCC2 L.770-777: the regular
region consists of domain points with positive outgoing expansion. -/
def regularRegion (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ D ∧ 0 < partialV D r p}

/--: K is the causal past of the centre in
a development, equivalently those (u,v) in D with (v,v) in D. -/
def centreCausalPast (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | p ∈ D ∧ (p.2, p.2) ∈ D}

/-- Graph node GT-09(a): the three outgoing
expansion signs are equivalent to the three mass threshold comparisons. -/
theorem gt09_massCharacterization
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hΛ : Λ < 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    (p ∈ trappedRegion D r ↔ 1 + |Λ| * r p ^ 2 < hawkingMass Λ D Ω2 r p) ∧
    (p ∈ marginalRegion D r ↔ hawkingMass Λ D Ω2 r p = 1 + |Λ| * r p ^ 2) ∧
    (p ∈ regularRegion D r ↔ hawkingMass Λ D Ω2 r p < 1 + |Λ| * r p ^ 2) := by
  have hΩ := h.2.2.2.2.2.1.2.2.2.2.2.1 p hp
  have hu := BpMon4.gt08_duRadiusNegative h hΛ hp
  have hs := BPIds2.bpIds_regularTrapped_of_nonpos hΩ hu hΛ.le
  have hc : 4 * (Ω2 p)⁻¹ * partialU D r p < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by norm_num) (inv_pos.mpr hΩ)) hu
  have hm := Ident.gt01_hawkingMass_identity (D := D) (Ω2 := Ω2) (r := r)
    (p := p) hΛ.le
  refine ⟨by simpa [trappedRegion, hp] using hs.2, ?_,
    by simpa [regularRegion, hp] using hs.1⟩
  simp only [marginalRegion, mem_ofPred_eq, hp, true_and]
  constructor
  · intro hv
    rw [hv, mul_zero] at hm
    linarith
  · intro hm0
    have hprod : (4 * (Ω2 p)⁻¹ * partialU D r p) * partialV D r p = 0 := by
      linarith
    exact (mul_eq_zero.mp hprod).resolve_left hc.ne

/-- Graph node GT-09(b,c): nonpositive
expansion persists to the future; negative expansion stays negative; and a
strict increase of u makes a nonpositive expansion strictly negative. -/
theorem gt09_futureExpansion
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hΛ : Λ < 0) {p q : ℝ × ℝ} (hp : p ∈ D) (hq : q ∈ D) (hpq : p ≤ q)
    (hvp : partialV D r p ≤ 0) :
    partialV D r q ≤ 0 ∧
      (partialV D r p < 0 → partialV D r q < 0) ∧
      (p.1 < q.1 → partialV D r q < 0) := by
  have hlegs := gt09_twoLegPath h hp hq hpq
  have hz := hlegs.1 q.2 ⟨hpq.2, le_rfl⟩
  have hw := gt09_outgoingFlux_nonincreasing h hpq.2 hlegs.1
  have hu := gt09_incomingExpansion_decreasing h hΛ hpq.1 hlegs.2
  have hΩ := h.2.2.2.2.2.1.2.2.2.2.2.1
  have hpi : 0 < (Ω2 p)⁻¹ := inv_pos.mpr (hΩ p hp)
  have hzi : 0 < (Ω2 (p.1, q.2))⁻¹ := inv_pos.mpr (hΩ _ hz)
  have hw0 : (Ω2 p)⁻¹ * partialV D r p ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpi.le hvp
  have hvz : partialV D r (p.1, q.2) ≤ 0 := by nlinarith [hw]
  refine ⟨le_trans hu.1 hvz, ?_, ?_⟩
  · intro hneg
    have hwneg : (Ω2 p)⁻¹ * partialV D r p < 0 :=
      mul_neg_of_pos_of_neg hpi hneg
    have hvzneg : partialV D r (p.1, q.2) < 0 := by nlinarith [hw]
    exact lt_of_le_of_lt hu.1 hvzneg
  · intro hlt
    exact lt_of_lt_of_le (hu.2 hlt) hvz

/-- Graph node GT-09(d): the entire causal
past of the centre is regular, so neither trapped nor marginal points lie there. -/
theorem gt09_centrePast_regular
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hΛ : Λ < 0) :
    (trappedRegion D r ∪ marginalRegion D r) ∩ centreCausalPast D = ∅ ∧
      D ∩ centerLine ⊆ regularRegion D r := by
  constructor
  · apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hb := BpMon4.gt08_diagonalLowerBound h hΛ hp.2.1 hp.2.2
    rcases hp.1 with ht | ha
    · exact (not_lt_of_ge (hb.2.le.trans hb.1)) ht.2
    · have hv : 0 < partialV D r p := lt_of_lt_of_le hb.2 hb.1
      rw [ha.2] at hv
      exact (lt_irrefl 0) hv
  · intro p hp
    have hdiag : (p.2, p.2) ∈ D := by
      have heq : p = (p.2, p.2) := Prod.ext hp.2 rfl
      rw [← heq]
      exact hp.1
    have hb := BpMon4.gt08_diagonalLowerBound h hΛ hp.1 hdiag
    exact ⟨hp.1, lt_of_lt_of_le hb.2 hb.1⟩

/-- Graph node GT-09: the complete trapped
region characterization, future-set properties, strict marginal future, and
exclusion from the causal past of the centre. Λ<0 is the standing §0 convention. -/
theorem gt09_trappedRegion_of_neg
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hΛ : Λ < 0) :
    (∀ p ∈ D,
      (p ∈ trappedRegion D r ↔ 1 + |Λ| * r p ^ 2 < hawkingMass Λ D Ω2 r p) ∧
      (p ∈ marginalRegion D r ↔ hawkingMass Λ D Ω2 r p = 1 + |Λ| * r p ^ 2) ∧
      (p ∈ regularRegion D r ↔ hawkingMass Λ D Ω2 r p < 1 + |Λ| * r p ^ 2)) ∧
    (∀ p ∈ trappedRegion D r, ∀ q ∈ D, p ≤ q → q ∈ trappedRegion D r) ∧
    (∀ p ∈ marginalRegion D r,
      {q | q ∈ D ∧ p ≤ q} ⊆ trappedRegion D r ∪ marginalRegion D r ∧
      {q | q ∈ D ∧ p ≤ q ∧ p.1 < q.1} ⊆ trappedRegion D r) ∧
    (trappedRegion D r ∪ marginalRegion D r) ∩ centreCausalPast D = ∅ ∧
    D ∩ centerLine ⊆ regularRegion D r := by
  refine ⟨fun p hp => gt09_massCharacterization h hΛ hp, ?_, ?_,
    (gt09_centrePast_regular h hΛ).1, (gt09_centrePast_regular h hΛ).2⟩
  · intro p hp q hq hpq
    exact ⟨hq, (gt09_futureExpansion h hΛ hp.1 hq hpq hp.2.le).2.1 hp.2⟩
  · intro p hp
    constructor
    · intro q hq
      have hvp : partialV D r p ≤ 0 := hp.2.le
      have hvq := (gt09_futureExpansion h hΛ hp.1 hq.1 hq.2 hvp).1
      rcases lt_or_eq_of_le hvq with hlt | heq
      · exact Or.inl ⟨hq.1, hlt⟩
      · exact Or.inr ⟨hq.1, heq⟩
    · intro q hq
      exact ⟨hq.1, (gt09_futureExpansion h hΛ hp.1 hq.1 hq.2.1 hp.2.le).2.2 hq.2.2⟩

end CriticalCollapse.CentreGauge2
