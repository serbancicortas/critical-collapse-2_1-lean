module

public import CriticalCollapse.Proofs.Core239.Constants

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GtCt14 ReadyD179

/-- Graph node GT-CT-CORE: the source
trace ball supplies the GT-CT-14 admissibility bound at the free radius M_K. -/
theorem traceBall_admissible {Λ β δ K a : ℝ} {F : ℝ → ℝ}
    (hK : 0 ≤ K) (hF : F ∈ traceBall β δ K a) :
    fC2Norm 0 δ F ≤ K ∧ 4 * (1 + |Λ| + fC2Norm 0 δ F ^ 2) ≤ bigM2 Λ K := by
  have hc : ckNorm 2 δ F ≤ K :=
    (le_add_of_nonneg_right Inv216.norm_two_nonneg_holder).trans hF.2.2
  have hb := (Inv216.fC2Norm_le_ckNorm hF.1.1).trans hc
  refine ⟨hb, ?_⟩
  have h0 := fC2Norm_nonneg 0 δ F
  unfold bigM2
  nlinarith

end CriticalCollapse.Core239
