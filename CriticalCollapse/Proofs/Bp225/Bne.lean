module

public import CriticalCollapse.Proofs.Geom2.FirstSingularBNE
public import CriticalCollapse.Proofs.Gt222.FirstSingularity
public import CriticalCollapse.Model.SingularBoundary

@[expose] public section
namespace CriticalCollapse.Bp225
open Set Geom

/-- Graph node BP-BNE: let `D` be a maximal development with
`b_Γ(D) = (v_*, v_*)`, `v_* < 2 r_in`, `D ⊆ {u < v_*}`, `T_{ρ_*} \ {b_Γ} ⊆ D`
(`T_{ρ_*} = domainOfDependence (v_*/2)`, `ρ_* = v_*/2`) and `𝓑₀(D) = ∅`. Then there is a first
singular point `x* = (u*, v*)` with `0 < u* < v_* < v* < 2 r_in`, `x* ∈ closure D \ D`,
`x* ∉ 𝓑₀` and `x* ∉ b_Γ`, with `liminf_{y → x*, y ∈ D} r(y) = 0` in the `∀ δ` form
(`∀ δ > 0, ∃ p ∈ D, dist p x* < δ ∧ r p < δ`), and `x* ∈ 𝓑 = singularBoundary rIn D`; in
particular `𝓑` is nonempty (the last conjunct). Steps 1-3 are the landed
`Geom2.bpBne_firstSingularPoint`; step 4 is GT-24 on the rectangle below `x*`. The standing
hypothesis `Λ < 0` of the section is the
hypothesis of GT-24 and the only addition to the node's source hypotheses. -/
theorem bpBne_singularBoundaryNonempty {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {vS : ℝ} (hb : centerEndpoint D = {(vS, vS)}) (hvS : vS < 2 * rIn)
    (hDu : ∀ p ∈ D, p.1 < vS)
    (hT : domainOfDependence (vS / 2) \ {(vS, vS)} ⊆ D)
    (hB0 : centralSingularBoundary D = ∅) :
    ∃ x : ℝ × ℝ, IsFirstSingularPoint rIn D x ∧
      0 < x.1 ∧ x.1 < vS ∧ vS < x.2 ∧ x.2 < 2 * rIn ∧
      x ∈ closure D \ D ∧ x ∉ centralSingularBoundary D ∧ x ∉ centerEndpoint D ∧
      (∀ δ : ℝ, 0 < δ → ∃ p ∈ D, dist p x < δ ∧ r p < δ) ∧
      x ∈ singularBoundary rIn D := by
  have hT' : {p | p ∈ domainOfDependence rIn ∧ p.2 ≤ vS} \ {(vS, vS)} ⊆ D := by
    intro p hp
    apply hT
    refine ⟨⟨hp.1.1.1, hp.1.1.2.1, ?_⟩, hp.2⟩
    show p.2 ≤ 2 * (vS / 2)
    linarith [hp.1.2]
  have hv'1 : vS < (vS + 2 * rIn) / 2 := by linarith
  have hv'2 : (vS + 2 * rIn) / 2 < 2 * rIn := by linarith
  obtain ⟨-, -, -, -, x, hfs, -, -, hx0, hx1, hx2, hx3, hxcl, hxB0, hxb⟩ :=
    Geom2.bpBne_firstSingularPoint hD hb hvS hDu hT' hB0 hv'1 hv'2
  have hxd : ∀ δ : ℝ, 0 < δ → ∃ p ∈ D, dist p x < δ ∧ r p < δ := by
    intro δ hδ
    obtain ⟨uq, huq1, huqδ⟩ : ∃ uq : ℝ, uq < x.1 ∧ x.1 - δ / 2 ≤ uq :=
      ⟨max (x.1 / 2) (x.1 - δ / 2), max_lt (by linarith) (by linarith), le_max_right _ _⟩
    obtain ⟨vq, hvq2, hvqδ⟩ : ∃ vq : ℝ, vq < x.2 ∧ x.2 - δ / 2 ≤ vq :=
      ⟨max ((x.1 + x.2) / 2) (x.2 - δ / 2), max_lt (by linarith) (by linarith),
        le_max_right _ _⟩
    obtain ⟨p, hp, hpr⟩ := Gt222.gt24_smallRadius hD hΛ hfs (by linarith) (q := (uq, vq))
      huq1 hvq2 hδ
    have hpast : p ∈ pastBox rIn x \ {x} := ⟨⟨hp.1.2, hp.1.1.1.2, hp.1.1.2.2⟩, hp.2⟩
    refine ⟨p, hfs.2 hpast, ?_, hpr⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt ?_ ?_
    · rw [abs_lt]; constructor <;> linarith [hp.1.1.1.1, hp.1.1.1.2]
    · rw [abs_lt]; constructor <;> linarith [hp.1.1.2.1, hp.1.1.2.2]
  exact ⟨x, hfs, hx0, hx1, hx2, hx3, hxcl, hxB0, hxb, hxd, ⟨hxcl, hxb, hxB0, hx3⟩⟩

end CriticalCollapse.Bp225
