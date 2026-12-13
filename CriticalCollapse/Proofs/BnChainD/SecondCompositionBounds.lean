module

public import CriticalCollapse.Proofs.BnChainD.SecondRowBridge
public import CriticalCollapse.Proofs.Defs146.Axc2bKernels

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Bnc04b Bnc04c Bnc04d Bnc04e Defs146

/-- Graph node BNC09-06: transfer the landed
AXC2b two-row composition norm to ordinary bounded Borel fields.
This avoids assuming a norm estimate for the actual second-jet
operator. The radius slope ratio is preserved. -/
theorem bnc0906_second_composition_bound {c η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M) :
    ‖(borelRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num)).comp
      (borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num))‖ ≤
      Ready141.gtCtAxc2bFlatFactor*(M/m)^3 := by
  let P := geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num)
  let Q := geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num)
  let BP := borelRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num)
  let BQ := borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num)
  have hP (f : QuadrantBorel c η) : (BP f).val=P f.val := by
    apply lp.ext
    funext p
    exact bnc0906_borel_geometric_row hη g true (by norm_num) (by norm_num) f p
  have hQ (f : QuadrantBorel c η) : (BQ f).val=Q f.val := by
    apply lp.ext
    funext p
    exact bnc0906_borel_geometric_row hη g false (by norm_num) (by norm_num) f p
  have hb : ‖BP.comp BQ‖ ≤ ‖P.comp Q‖ := by
    apply (BP.comp BQ).opNorm_le_bound (norm_nonneg _)
    intro f
    change ‖(BP (BQ f)).val‖ ≤ ‖P.comp Q‖*‖f.val‖
    rw [hP,hQ]
    exact (P.comp Q).le_opNorm f.val
  exact hb.trans (gtCtAxc2b_twoStep_norm hη g)

end CriticalCollapse.BnChainD
