module

public import CriticalCollapse.Proofs.BnChainD.SecondOperator
public import CriticalCollapse.Proofs.Bnc04e.ActualRows
public import CriticalCollapse.Proofs.Axc2b167.Assembly

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology MeasureTheory Bnc04b Bnc04c Bnc04d Bnc04e

/-- Graph node BNC09-06: the ordinary Borel
row agrees pointwise with the landed AXC2b geometric row on the
same bounded measurable field. Integrability is proved by the row
estimate; no measurability of an arbitrary Banach extension is used. -/
theorem bnc0906_borel_geometric_row {c η m M q l : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M)
    (vertical : Bool) (hq : 0 < q) (hl : 0 ≤ l)
    (f : QuadrantBorel c η) (p : bncPuncturedQuadrant c η) :
    borelRow hη g vertical hq hl f p = geometricRow hη g vertical hq hl f.val p := by
  have hi := bnc0904_row_integrable hη g vertical hq hl f p
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (bnc0904_characteristicLength_nonneg vertical p.property.1)).mp hi
  rw [bnc0904_geometricRow_integral hη g vertical hq hl f.val p hi']
  rfl

/-- Graph node BNC09-06: the ordinary source
row agrees with AXC2b after dividing by the positive cross slope. -/
theorem bnc0906_borel_geometric_source {c η m M q : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M)
    (vertical : Bool) (hq : 0 < q)
    (f : QuadrantBorel c η) (p : bncPuncturedQuadrant c η) :
    borelSourceRow hη g vertical hq f p = sourceRow hη g vertical hq f.val p := by
  exact bnc0906_borel_geometric_row hη g vertical hq (by norm_num : (0:ℝ)≤1)
    (borelDivideSlope hη g vertical f) p

end CriticalCollapse.BnChainD
