module

public import CriticalCollapse.Proofs.Bnc04d.Local
public import CriticalCollapse.Proofs.Bnc04d.Operator

@[expose] public section

/-!
BNC09-04 as amended by .

The local clause is `bnc0904_local_differential`, together with the imported
`Bnc04c.bnc0904_transport_punctured` and `Bnc04c.bnc0904_integrals_on_patch`.
The actual-jet clause is `bnc0904_actual_corner_integrals`,
`bnc0904_weighted_corner_limit`, `bnc0904_actual_jet_bounded`,
`bnc0904_actualJet_canonical`, and `bnc0904_actual_fixedPoint`.
The quantitative clause is `bnc0904_source_row_norms`,
`bnc0904_cornerOperator_shape`, and `bnc0904_quantitative_operator`.
All new declarations are in `CriticalCollapse.Bnc04d`.
-/
