module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Model.HawkingMass

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set

/-- Graph nodes P:future-non-collapsing-proposition#du-r-epsilon-exterior
and #hawking-mass-on-c-eps (source L2303, L2353–2357), chart component.
An outgoing coordinate change leaves the incoming partial unchanged.
Equality of the original fields on an incoming segment proves the equality
of their frozen derivatives at its closed endpoint. -/
theorem incomingRadius_chart_change
    {D DV : Set (ℝ × ℝ)} {r rV : ℝ × ℝ → ℝ} {b a v V : ℝ}
    (hba : b < a)
    (hcone : ∀ t ∈ Icc b a, (t,v) ∈ D)
    (hconeV : ∀ t ∈ Icc b a, (t,V) ∈ DV)
    (hr : DifferentiableWithinAt ℝ r D (a,v))
    (hrV : DifferentiableWithinAt ℝ rV DV (a,V))
    (hdata : ∀ t ∈ Icc b a, rV (t,V) = r (t,v)) :
    partialU DV rV (a,V) = partialU D r (a,v) := by
  have hx : a ∈ Icc b a := ⟨hba.le,le_rfl⟩
  have hd := hr.hasFDerivWithinAt.comp_hasDerivWithinAt a
    ((hasDerivWithinAt_id a (Icc b a)).prodMk (hasDerivWithinAt_const a (Icc b a) v)) hcone
  have hdV := hrV.hasFDerivWithinAt.comp_hasDerivWithinAt a
    ((hasDerivWithinAt_id a (Icc b a)).prodMk (hasDerivWithinAt_const a (Icc b a) V)) hconeV
  exact (uniqueDiffOn_Icc hba a hx).eq_deriv _ hdV (hd.congr_of_mem hdata hx)

/-- Graph node P:future-non-collapsing-proposition#hawking-mass-on-c-eps
(source L2356–2357), exact frozen-mass covariance. The outgoing Jacobian
cancels from the squared lapse and outgoing radius derivative. -/
theorem hawkingMass_outgoingChart_invariant
    {D DV : Set (ℝ × ℝ)} {O OV r rV : ℝ × ℝ → ℝ}
    {Lambda a v V J : ℝ} (hJ : J ≠ 0)
    (hO : OV (a,V) = J*O (a,v)) (hR : rV (a,V) = r (a,v))
    (hU : partialU DV rV (a,V) = partialU D r (a,v))
    (hV : partialV DV rV (a,V) = J*partialV D r (a,v)) :
    hawkingMass Lambda DV OV rV (a,V) = hawkingMass Lambda D O r (a,v) := by
  simp only [hawkingMass,hO,hR,hU,hV,mul_inv_rev]
  congr 2
  calc
    _ = (J⁻¹*J)*(4*(O (a,v))⁻¹*partialU D r (a,v)*partialV D r (a,v)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hJ,one_mul]

/-- Graph node P:future-non-collapsing-proposition#hawking-mass-on-c-eps
(source L2303, L2326, L2356–2357), source-chart covariance with neither
radius derivative match assumed. Both follow by differentiating the same
radius identity on the two closed sides of the overlap rectangle. -/
theorem hawkingMass_outgoingChart_of_sourceIdentity
    {D DV : Set (ℝ × ℝ)} {O OV r rV : ℝ × ℝ → ℝ}
    {Lambda b a VC W J : ℝ} {chart : ℝ → ℝ}
    (hba : b < a) (hVW : VC < W) (hJ : J ≠ 0)
    (hmap : ∀ t ∈ Icc b a, ∀ V ∈ Icc VC W, (t,chart V) ∈ D)
    (hmapV : ∀ t ∈ Icc b a, ∀ V ∈ Icc VC W, (t,V) ∈ DV)
    (hr : DifferentiableWithinAt ℝ r D (a,chart VC))
    (hrV : DifferentiableWithinAt ℝ rV DV (a,VC))
    (hchart : HasDerivAt chart J VC)
    (hdata : ∀ t ∈ Icc b a, ∀ V ∈ Icc VC W, rV (t,V) = r (t,chart V))
    (hO : OV (a,VC) = J*O (a,chart VC)) :
    partialU DV rV (a,VC) = partialU D r (a,chart VC) ∧
    hawkingMass Lambda DV OV rV (a,VC) = hawkingMass Lambda D O r (a,chart VC) := by
  have ha : a ∈ Icc b a := ⟨hba.le,le_rfl⟩
  have hVC : VC ∈ Icc VC W := ⟨le_rfl,hVW.le⟩
  have hU := incomingRadius_chart_change hba
    (fun t ht => hmap t ht VC hVC) (fun t ht => hmapV t ht VC hVC)
    hr hrV (fun t ht => hdata t ht VC hVC)
  have hV := GammaCe.partialV_chart_change hVW
    (fun V hV => hmap a ha V hV) (fun V hV => hmapV a ha V hV)
    hr hrV hchart (hdata a ha)
  exact ⟨hU,hawkingMass_outgoingChart_invariant hJ hO (hdata a ha VC hVC) hU hV⟩

end CriticalCollapse.EpsChainA
