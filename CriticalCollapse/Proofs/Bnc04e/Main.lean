module

public import CriticalCollapse.Proofs.Bnc04e.Local
public import CriticalCollapse.Proofs.Bnc04e.ActualFixedPoint
public import CriticalCollapse.Proofs.Bnc04e.Stability
public import CriticalCollapse.Proofs.Bnc04e.ForcingOfData

@[expose] public section

/-!
BNC09-04 under  .

The quantitative space `Bnc04e.QuadrantBorel` is the closed subspace of
Borel measurable pointwise bounded functions on the punctured closed
quadrant, with the inherited supremum norm. `borelRow` is defined by
`rowValue`, an ordinary weighted Lebesgue integral on EVERY allowed input.
`bnc0904_row_integrable` and `bnc0904_row_measurable` prove existence and
preservation. No extension of a row functional is used in these definitions
or in the new one-step, positive-majorant, or composition estimates.

Local exports: `bnc0904_local_differential` includes both first commutations
and all three second commutations; `bnc0904_local01` is the specific export
needed by BNC09-10. The existing positive-radius transport and segment
integral theorems `Bnc04c.bnc0904_transport_punctured` and
`Bnc04c.bnc0904_integrals_on_patch` remain applicable unchanged.

Actual corner integrals, including the punctured axes, are reused from
`Bnc04d.bnc0904_actual_corner_integrals`. `actualBorelJet` and the actual
edge/source constructors establish Borel carrier membership by closed-domain
continuity and compactness. `bnc0904_actualBorelJet_canonical` identifies the
canonical within-domain third jet, and `bnc0904_actual_borel_fixedPoint`
assembles the ordinary affine system directly from the corner integrals.

The quantitative exports are `bnc0904_borel_source_row_norms`,
`bnc0904_borel_operator_shape`, `bnc0904_borel_quantitative_operator`, and
`bnc0904_borel_unique_fixedPoint`. They prove the sharp squared-loop bound,
invertibility, resolvent bound 4+17c+20c^2+50c^3, and existence/uniqueness for
every Borel forcing. `borelForcingOfData` accepts bounded Borel data on the
one-dimensional edges and D. `bnc0904_borel_affine_stability` proves the
resolvent difference identity and convergence under the same uniform bounds.

All regularity hypotheses on a closed quadrant use `ContDiffOn`; every jet
uses the frozen `partialU`/`partialV` within-domain derivatives. The constant
depends only on c=c_theta, with no qualitative actual-jet bound involved.
-/
