module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import CriticalCollapse.Model.IsDevelopment

@[expose] public section

namespace CriticalCollapse
namespace Geom

/-- (L.38): the past box `P(x) := {y ∈ T : y ≤ x}` in the triangle
`T = domainOfDependence rIn`, for the product order `y ≤ x ↔ u_y ≤ u_x ∧ v_y ≤ v_x`. -/
def pastBox (rIn : ℝ) (x : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {y | y ∈ domainOfDependence rIn ∧ y.1 ≤ x.1 ∧ y.2 ≤ x.2}

/-- (L.41): a first singular point of `D` is a point `x ∈ T \ D` with
`P(x) \ {x} ⊆ D`. -/
def IsFirstSingularPoint (rIn : ℝ) (D : Set (ℝ × ℝ)) (x : ℝ × ℝ) : Prop :=
  x ∈ domainOfDependence rIn \ D ∧ pastBox rIn x \ {x} ⊆ D

/--: `x` is the lexicographic minimum of `K` (least `u`, then least
`v`). -/
def IsLexMin (K : Set (ℝ × ℝ)) (x : ℝ × ℝ) : Prop :=
  x ∈ K ∧ ∀ z ∈ K, x.1 < z.1 ∨ (x.1 = z.1 ∧ x.2 ≤ z.2)

theorem isClosed_domainOfDependence (rIn : ℝ) : IsClosed (domainOfDependence rIn) := by
  have h : domainOfDependence rIn =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p | p.1 ≤ p.2} ∩ {p | p.2 ≤ 2 * rIn}) := by
    ext p; simp [domainOfDependence]
  rw [h]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))

theorem isCompact_domainOfDependence (rIn : ℝ) : IsCompact (domainOfDependence rIn) := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * rIn)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * rIn))).of_isClosed_subset
    (isClosed_domainOfDependence rIn) ?_
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨⟨h1, by linarith⟩, ⟨by linarith, h3⟩⟩

theorem isClosed_pastBoxSet (rIn : ℝ) (y : ℝ × ℝ) : IsClosed (pastBox rIn y) := by
  have h : pastBox rIn y =
      domainOfDependence rIn ∩ ({p : ℝ × ℝ | p.1 ≤ y.1} ∩ {p | p.2 ≤ y.2}) := by
    ext p; simp only [pastBox, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [h]
  exact (isClosed_domainOfDependence rIn).inter
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_snd continuous_const))

/-- A compact nonempty subset of `ℝ × ℝ` has a lexicographic minimum. -/
theorem exists_isLexMin {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ x, IsLexMin K x := by
  obtain ⟨x0, hx0K, hx0⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
  set S := K ∩ {z : ℝ × ℝ | z.1 = x0.1} with hS
  have hSc : IsCompact S := hK.inter_right (isClosed_eq continuous_fst continuous_const)
  have hSne : S.Nonempty := ⟨x0, hx0K, rfl⟩
  obtain ⟨x, ⟨hxK, hx1⟩, hx⟩ := hSc.exists_isMinOn hSne continuous_snd.continuousOn
  refine ⟨x, hxK, fun z hz => ?_⟩
  have hz1 : x0.1 ≤ z.1 := hx0 hz
  simp only [Set.mem_ofPred_eq] at hx1
  rcases lt_or_eq_of_le hz1 with h | h
  · left; rw [hx1]; exact h
  · right
    refine ⟨by rw [hx1, h], ?_⟩
    exact hx (show z ∈ S from ⟨hz, h.symm⟩)

/-- For a relatively open `D` (`D = U ∩ T`, `U` open), `(T \ D) ∩ P(y)` is compact. -/
theorem isCompact_sdiff_inter_pastBox {rIn : ℝ} {D U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hD : D = U ∩ domainOfDependence rIn) (y : ℝ × ℝ) :
    IsCompact ((domainOfDependence rIn \ D) ∩ pastBox rIn y) := by
  have h : (domainOfDependence rIn \ D) ∩ pastBox rIn y = pastBox rIn y ∩ Uᶜ := by
    ext z
    simp only [hD, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff, pastBox,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hT, hn⟩, hP⟩
      exact ⟨hP, fun hu => hn ⟨hu, hT⟩⟩
    · rintro ⟨hP, hu⟩
      exact ⟨⟨hP.1, fun h => hu h.1⟩, hP⟩
  rw [h]
  exact (isCompact_domainOfDependence rIn).of_isClosed_subset
    ((isClosed_pastBoxSet rIn y).inter hU.isClosed_compl)
    (fun z hz => hz.1.1)

/-- Graph node BP-FSP: for a development `D` and `y ∈ T \ D`, the
set `K := (T \ D) ∩ P(y)` is compact and nonempty; its lexicographic minimum exists, and every
lexicographic minimum `x` of `K` is a first singular point with `x ≤ y`. -/
theorem bpFsp_firstSingularPoint {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {y : ℝ × ℝ} (hy : y ∈ domainOfDependence rIn \ D) :
    IsCompact ((domainOfDependence rIn \ D) ∩ pastBox rIn y) ∧
    ((domainOfDependence rIn \ D) ∩ pastBox rIn y).Nonempty ∧
    (∃ x, IsLexMin ((domainOfDependence rIn \ D) ∩ pastBox rIn y) x) ∧
    ∀ x, IsLexMin ((domainOfDependence rIn \ D) ∩ pastBox rIn y) x →
      IsFirstSingularPoint rIn D x ∧ x.1 ≤ y.1 ∧ x.2 ≤ y.2 := by
  obtain ⟨-, -, ⟨U, hU, hDU⟩, -⟩ := hD
  have hK := isCompact_sdiff_inter_pastBox hU hDU y
  have hne : ((domainOfDependence rIn \ D) ∩ pastBox rIn y).Nonempty :=
    ⟨y, hy, hy.1, le_rfl, le_rfl⟩
  refine ⟨hK, hne, exists_isLexMin hK hne, fun x hx => ?_⟩
  obtain ⟨⟨hxTD, hxP⟩, hmin⟩ := hx
  refine ⟨⟨hxTD, fun z hz => ?_⟩, hxP.2.1, hxP.2.2⟩
  obtain ⟨⟨hzT, hz1, hz2⟩, hzx⟩ := hz
  by_contra hzD
  have hzK : z ∈ (domainOfDependence rIn \ D) ∩ pastBox rIn y :=
    ⟨⟨hzT, hzD⟩, hzT, le_trans hz1 hxP.2.1, le_trans hz2 hxP.2.2⟩
  rcases hmin z hzK with h | ⟨h1, h2⟩
  · exact absurd hz1 (not_le.mpr h)
  · exact hzx (Prod.ext (le_antisymm hz1 (h1 ▸ le_rfl)) (le_antisymm hz2 h2))

/-- Graph node MG-FIRST: let `D` be a development of data on the cone
of radius `R` (so `T_R = domainOfDependence R`), `ρ₀ ∈ (0, R]`, and suppose
`K := (T_R \ D) ∩ {v ≤ 2ρ₀}` is nonempty. Then `u* := min {u : (u,v) ∈ K}` and
`v_p := min {v : (u*,v) ∈ K}` exist, and for them `p := (u*, v_p)` satisfies: `u* > 0`;
`p` is a first singularity (`p ∈ T_R \ D` and `P(p) \ {p} ⊆ D`); and
`T_R ∩ {u < u*, v ≤ 2ρ₀} ⊆ D`. -/
theorem mgFirst_lexFirstSingularity {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : IsDevelopment k Λ R φd D Ω2 r φ)
    {ρ₀ : ℝ} (_hρ₀ : 0 < ρ₀) (_hρ₀R : ρ₀ ≤ R)
    (hK : ((domainOfDependence R \ D) ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}).Nonempty) :
    (∃ uStar vp : ℝ,
      IsLeast {u | ∃ v, (u, v) ∈ (domainOfDependence R \ D) ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} uStar ∧
      IsLeast {v | (uStar, v) ∈ (domainOfDependence R \ D) ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp) ∧
    ∀ uStar vp : ℝ,
      IsLeast {u | ∃ v, (u, v) ∈ (domainOfDependence R \ D) ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} uStar →
      IsLeast {v | (uStar, v) ∈ (domainOfDependence R \ D) ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp →
      0 < uStar ∧ IsFirstSingularPoint R D (uStar, vp) ∧
      {q | q ∈ domainOfDependence R ∧ q.1 < uStar ∧ q.2 ≤ 2 * ρ₀} ⊆ D := by
  obtain ⟨-, -, ⟨U, hU, hDU⟩, -, hC, -⟩ := hD
  set K := (domainOfDependence R \ D) ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀} with hKdef
  have hKc : IsCompact K := by
    have h : K = (domainOfDependence R ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}) ∩ Uᶜ := by
      ext z
      simp only [hKdef, hDU, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hT, hn⟩, hP⟩
        exact ⟨⟨hT, hP⟩, fun hu => hn ⟨hu, hT⟩⟩
      · rintro ⟨⟨hT, hP⟩, hu⟩
        exact ⟨⟨hT, fun h => hu h.1⟩, hP⟩
    rw [h]
    exact (isCompact_domainOfDependence R).of_isClosed_subset
      (((isClosed_domainOfDependence R).inter
        (isClosed_le continuous_snd continuous_const)).inter hU.isClosed_compl)
      (fun z hz => hz.1.1)
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hxK, hx⟩ := exists_isLexMin hKc hK
    refine ⟨x.1, x.2, ⟨⟨x.2, hxK⟩, ?_⟩, ⟨hxK, ?_⟩⟩
    · rintro u ⟨v, huv⟩
      rcases hx (u, v) huv with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
    · intro v hv
      rcases hx (x.1, v) hv with h | ⟨-, h⟩
      · exact absurd h (lt_irrefl _)
      · exact h
  · intro uStar vp hu hv
    have hpK : (uStar, vp) ∈ K := hv.1
    have hmin : ∀ z ∈ K, uStar ≤ z.1 := fun z hz => hu.2 ⟨z.2, hz⟩
    refine ⟨?_, ⟨hpK.1, ?_⟩, ?_⟩
    · obtain ⟨⟨⟨h0, h1, h2⟩, hnD⟩, -⟩ := hpK
      rcases lt_or_eq_of_le h0 with h | h
      · exact h
      · exfalso
        exact hnD (hC ⟨h.symm, le_trans h0 h1, h2⟩)
    · rintro z ⟨⟨hzT, hz1, hz2⟩, hzp⟩
      by_contra hzD
      have hzK : z ∈ K := ⟨⟨hzT, hzD⟩, le_trans hz2 hpK.2⟩
      have h1 : z.1 = uStar := le_antisymm hz1 (hmin z hzK)
      have hzK' : (uStar, z.2) ∈ K := by rw [← h1]; exact hzK
      have h2 : vp ≤ z.2 := hv.2 hzK'
      exact hzp (Prod.ext h1 (le_antisymm hz2 h2))
    · rintro z ⟨hzT, hz1, hz2⟩
      by_contra hzD
      exact absurd (hmin z ⟨⟨hzT, hzD⟩, hz2⟩) (not_le.mpr hz1)

end Geom
end CriticalCollapse
