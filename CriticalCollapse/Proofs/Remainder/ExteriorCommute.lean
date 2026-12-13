module

public import CriticalCollapse.Proofs.Trans.H4Commuted

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull

/-- EXT-D2 (EXTE-CLOSE L247–250): the exact once-commuted
inhomogeneous scalar difference equation. All derivatives are frozen
within-domain derivatives, including at closed rectangle endpoints. -/
theorem exterior_scalar_commuted {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {Φ a b F : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 Φ D) (ha : ContDiffOn ℝ 1 a D) (hb : ContDiffOn ℝ 1 b D)
    (he : EqOn (fun p => 2*partialU D (partialV D Φ) p+
      a p*partialV D Φ p+b p*partialU D Φ p) F D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    2*partialU D (partialV D (partialV D Φ)) p+a p*partialV D (partialV D Φ) p =
      partialV D F p-partialV D a p*partialV D Φ p-
        partialV D b p*partialU D Φ p-b p*partialU D (partialV D Φ) p := by
  have hV2 : ContDiffOn ℝ 2 (partialV D Φ) D := Calc.contDiffOn_partialV hD hf
  have hU2 : ContDiffOn ℝ 2 (partialU D Φ) D := Calc.contDiffOn_partialU hD hf
  have hUV1 : ContDiffOn ℝ 1 (partialU D (partialV D Φ)) D :=
    Calc.contDiffOn_partialU hD hV2
  have dUV := hUV1.differentiableOn one_ne_zero p hp
  have da := ha.differentiableOn one_ne_zero p hp
  have db := hb.differentiableOn one_ne_zero p hp
  have dV := hV2.differentiableOn (by norm_num) p hp
  have dU := hU2.differentiableOn (by norm_num) p hp
  have H := partialV_congr he hp
  rw [partialV_add (hD p hp) (Trans.h4c_dadd (Trans.h4c_dcmul 2 dUV) (Trans.h4c_dmul da dV)) (Trans.h4c_dmul db dU),
    partialV_add (hD p hp) (Trans.h4c_dcmul 2 dUV) (Trans.h4c_dmul da dV),
    Trans.h4c_partialV_const_mul hD 2 hp dUV,
    partialV_mul (hD p hp) da dV, partialV_mul (hD p hp) db dU,
    ← partialU_partialV_comm hV2 hD hp (hcl hp),
    ← partialU_partialV_comm (hf.of_le (by norm_num)) hD hp (hcl hp)] at H
  linarith only [H]

end CriticalCollapse.Remainder
