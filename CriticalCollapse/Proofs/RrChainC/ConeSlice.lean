module

public import CriticalCollapse.Proofs.RrChainC.SupplierDomainGeneral
public import CriticalCollapse.Proofs.RrChainC.Comparability
public import CriticalCollapse.Section4.VCurve

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set NCData

/-- Graph node P:region-ii-epsilon-part-2-proposition#tilde-v-comparability
(source L.1685--1688): a terminal subinterval of every actual negative
outgoing cone is in the background Region II. This local inclusion is
compatible with the proved failure of inclusion of the whole cone. -/
theorem tildeVComparability_terminalSlice {n : ℕ} (hn : 1 ≤ n)
    {c Λ uIn uEnd VC : ℝ} (hΛ : Λ < 0) (hc : c ≠ 0)
    (huIn : uIn ≤ uEnd) (huEnd : uEnd < 0) (hVC : VC < 0) :
    ∃ left < 0, VC ≤ left ∧
      ∀ V ∈ Ico left 0, (uEnd,V) ∈ regionIIV n c Λ uIn := by
  have hcurve : vCurve c Λ uEnd = vCurveEps c Λ 0 uEnd :=
    (strip2Dt_backgroundCurve c Λ uEnd).symm
  have hce : cEps c 0 ≠ 0 := by simpa only [cEps,sub_zero,one_mul] using hc
  have hv : vCurve c Λ uEnd < 0 := hcurve ▸ vCurveEps_neg c Λ 0 uEnd hΛ hce huEnd
  let left := max VC (coordV n (vCurve c Λ uEnd))
  have hleft : left < 0 := max_lt hVC (B0.b0Vchart_neg (n := n) hv)
  refine ⟨left,hleft,le_max_left _ _,?_⟩
  intro V hV
  have hvinv : B0.b0vOfV n V < 0 := B0.b0vOfV_neg hV.2
  have horder : vCurve c Λ uEnd ≤ B0.b0vOfV n V := by
    apply (B0.b0Vchart_le_iff hn hv hvinv).mp
    rw [B0.b0Vchart_b0vOfV hn hV.2]
    exact (le_max_right VC (coordV n (vCurve c Λ uEnd))).trans hV.1
  refine ⟨(uEnd,B0.b0vOfV n V),⟨huIn,huEnd,horder,hvinv⟩,?_⟩
  exact Prod.ext rfl (B0.b0Vchart_b0vOfV hn hV.2)

end CriticalCollapse.RrChainC
