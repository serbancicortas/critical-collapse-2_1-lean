module

public import CriticalCollapse.Data.FamilyRegularity
public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Model.IsLocallyNaked
public import CriticalCollapse.Model.HasSpacelikeOnlySingularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CriticalCollapse.Proofs.SealMAIN.Owner

namespace CriticalCollapse.Internal

set_option linter.defProp false in
public def ownerMain :=
  CriticalCollapse.SealMAIN.mainTheorem_doubleNull_centre_proof

end CriticalCollapse.Internal
