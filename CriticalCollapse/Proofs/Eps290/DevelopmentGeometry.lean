module

public import CriticalCollapse.Proofs.Eps290.RadiusWaveBridge
public import CriticalCollapse.Proofs.GT03.Triangle
public import CriticalCollapse.Model.IsDevelopment

@[expose] public section
namespace CriticalCollapse.Eps290
open Set

/-- Graph node P:non-collapsing-data-on-uepsilon-definition (source L2330,
Definition 2.3; frozen IsDevelopment): relative openness in the finite
characteristic triangle supplies the closure-interior geometry needed by
within-domain mixed derivatives, including on the initial cone. -/
theorem development_subset_closureInterior
    {k : ℕ} {Lambda R : ℝ} {phiD : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} (h : IsDevelopment k Lambda R phiD D O r phi) :
    D ⊆ closure (interior D) := by
  obtain ⟨U, hU, hD⟩ := h.2.2.1
  intro p hp
  rw [hD] at hp ⊢
  exact GT03.mem_closure_interior_centreTriangle (by linarith [h.1] : (0 : ℝ) < 2 * R) hU hp

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-interior
(source L2330, L2351–2352): in the original negative-v chart, relative
openness in the source future triangle a≤u≤v<0 implies the closure-interior
property. This is a geometric intermediate, not an assumption about an
arbitrary frozen solution domain. -/
theorem futureConeDomain_subset_closureInterior {a : ℝ} (ha : a < 0)
    {D : Set (ℝ × ℝ)}
    (hD : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      D = U ∩ {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}) :
    D ⊆ closure (interior D) := by
  obtain ⟨U, hU, hDU⟩ := hD
  let V := U ∩ {p : ℝ × ℝ | p.2 < 0}
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_snd continuous_const)
  have heq : D = V ∩ {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 0} := by
    rw [hDU]
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, V]
    constructor
    · rintro ⟨hpU, hpa, hpv, hp0⟩
      exact ⟨⟨hpU, hp0⟩, hpa, hpv, hp0.le⟩
    · rintro ⟨⟨hpU, hp0⟩, hpa, hpv, _⟩
      exact ⟨hpU, hpa, hpv, hp0⟩
  intro p hp
  rw [heq] at hp ⊢
  exact GT03.mem_closure_interior_centreTriangle ha hV hp

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-interior
(source L2351–2352): the exact wave-equation integral on an original-chart
future development. Relative openness supplies mixed-partial commutation;
the vertex normalization is the source datum. Instantiating the original
chart's development domain is a remaining interface to Definition 6.1. -/
theorem incomingRadiusTrace_eq_partialU_of_futureDevelopment
    {a eps Lambda : ℝ} (D : GammaCe.NonCollapsingInteriorData a eps Lambda)
    (hvertex : partialU D.domainEps D.radiusEps (a,a) = -1 / 2)
    (hfuture : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      D.domainEps = U ∩ {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}) :
    ∀ v ∈ Ico a 0,
      partialU D.domainEps D.radiusEps (a,v) =
        incomingRadiusTrace a Lambda eps
          (fun t => D.OmegaSq (a,t) / partialV D.domain D.radius (a,t))
          (fun t => D.radius (a,t)) (fun t => partialV D.domain D.radius (a,t)) v := by
  exact incomingRadiusTrace_eq_partialU_of_solution D hvertex
    (fun t ht => futureConeDomain_subset_closureInterior D.ha hfuture (D.coneEps t ht))

end CriticalCollapse.Eps290
