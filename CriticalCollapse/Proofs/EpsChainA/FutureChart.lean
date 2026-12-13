module

public import CriticalCollapse.Proofs.EpsChainA.IncomingChart

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set

/-- Graph nodes P:future-non-collapsing-proposition#du-r-epsilon-exterior
and #hawking-mass-on-c-eps (L2353–2357): the incoming derivative is unchanged
under the outgoing chart change, using only a segment to the FUTURE of the
initial cone. One-sided differentiation is at its left endpoint u=a. -/
theorem incomingRadius_chart_change_future
    {D DV : Set (ℝ × ℝ)} {r rV : ℝ × ℝ → ℝ} {a b v V : ℝ}
    (hab : a < b)
    (hcone : ∀ t ∈ Icc a b, (t,v) ∈ D)
    (hconeV : ∀ t ∈ Icc a b, (t,V) ∈ DV)
    (hr : DifferentiableWithinAt ℝ r D (a,v))
    (hrV : DifferentiableWithinAt ℝ rV DV (a,V))
    (hdata : ∀ t ∈ Icc a b, rV (t,V) = r (t,v)) :
    partialU DV rV (a,V) = partialU D r (a,v) := by
  have hx : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hd := hr.hasFDerivWithinAt.comp_hasDerivWithinAt a
    ((hasDerivWithinAt_id a (Icc a b)).prodMk (hasDerivWithinAt_const a (Icc a b) v)) hcone
  have hdV := hrV.hasFDerivWithinAt.comp_hasDerivWithinAt a
    ((hasDerivWithinAt_id a (Icc a b)).prodMk (hasDerivWithinAt_const a (Icc a b) V)) hconeV
  exact (uniqueDiffOn_Icc hab a hx).eq_deriv _ hdV (hd.congr_of_mem hdata hx)

/-- Graph node P:future-non-collapsing-proposition#hawking-mass-on-c-eps
(L2303,L2326,L2356–2357): the full mass covariance on a future overlap
rectangle, at its incoming and outgoing closed endpoints. Both derivative
identities follow from the raw radius chart identity, without a past collar. -/
theorem hawkingMass_outgoingChart_of_futureIdentity
    {D DV : Set (ℝ × ℝ)} {O OV r rV : ℝ × ℝ → ℝ}
    {Lambda a b VC W J : ℝ} {chart : ℝ → ℝ}
    (hab : a < b) (hVW : VC < W) (hJ : J ≠ 0)
    (hmap : ∀ t ∈ Icc a b, ∀ V ∈ Icc VC W, (t,chart V) ∈ D)
    (hmapV : ∀ t ∈ Icc a b, ∀ V ∈ Icc VC W, (t,V) ∈ DV)
    (hr : DifferentiableWithinAt ℝ r D (a,chart VC))
    (hrV : DifferentiableWithinAt ℝ rV DV (a,VC))
    (hchart : HasDerivAt chart J VC)
    (hdata : ∀ t ∈ Icc a b, ∀ V ∈ Icc VC W, rV (t,V) = r (t,chart V))
    (hO : OV (a,VC) = J*O (a,chart VC)) :
    partialU DV rV (a,VC) = partialU D r (a,chart VC) ∧
    partialV DV rV (a,VC) = J*partialV D r (a,chart VC) ∧
    hawkingMass Lambda DV OV rV (a,VC) = hawkingMass Lambda D O r (a,chart VC) := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hVC : VC ∈ Icc VC W := ⟨le_rfl,hVW.le⟩
  have hU := incomingRadius_chart_change_future hab
    (fun t ht => hmap t ht VC hVC) (fun t ht => hmapV t ht VC hVC)
    hr hrV (fun t ht => hdata t ht VC hVC)
  have hV := GammaCe.partialV_chart_change hVW
    (fun V hV => hmap a ha V hV) (fun V hV => hmapV a ha V hV)
    hr hrV hchart (hdata a ha)
  exact ⟨hU,hV,hawkingMass_outgoingChart_invariant hJ hO (hdata a ha VC hVC) hU hV⟩

end CriticalCollapse.EpsChainA
