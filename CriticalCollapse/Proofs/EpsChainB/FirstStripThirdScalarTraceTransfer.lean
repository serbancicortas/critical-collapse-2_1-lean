module

public import CriticalCollapse.Proofs.RrChainC.CurveJetTransfer
public import CriticalCollapse.Proofs.GarfEight.Chart

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set GarfEight RrChainB

/-- RR-F1-T2, RR-64-B-C23 §5.3. On a smooth side at the matching
point, subtract the Garfinkle third scalar jet with the exact
Jacobian. The two lower-jet corrections fit the same error weight
as the original scalar remainder. -/
theorem firstStrip_thirdScalarTraceTransfer {S : Set ℝ} {H f : ℝ → ℝ}
    {b V c m C K : ℝ}
    (hS : UniqueDiffOn ℝ S) (hH : ContDiffOn ℝ 2 H S) (hf : ContDiffOn ℝ 3 f S)
    (hV : V ∈ S) (hV₀ : V < 0) (hW : |V| ≤ 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hH₀ : |H V| ≤ Real.log 2)
    (hH₁ : |derivWithin H S V| ≤ K)
    (hH₂ : |derivWithin (derivWithin H S) S V| ≤ K/|V|)
    (h₁ : |derivWithin f S V| ≤ C*(|V|^(m-1)*|b|^(-(1/2):ℝ)))
    (h₂ : |derivWithin (derivWithin f S) S V| ≤ C*(|V|^(m-2)*|b|^(-(1/2):ℝ)))
    (h₃ : |derivWithin (derivWithin (derivWithin f S) S) S V -
        iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) V| ≤
      C*(|V|^(m-2)*|b|^(-(1/2):ℝ))) :
    |hatDerivative H S (hatDerivative H S (hatDerivative H S f)) V -
        Real.exp (-3*H V)*iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) V| ≤
      8*(1+4*K+2*K^2)*C*(|V|^(m-2)*|b|^(-(1/2):ℝ)) := by
  let Cb := C*|b|^(-(1/2):ℝ)
  have hCb : 0 ≤ Cb := by dsimp only [Cb]; positivity
  have scale (j : ℝ) : C*(|V|^j*|b|^(-(1/2):ℝ)) = Cb*|V|^j := by
    dsimp only [Cb]
    ring
  have h := RrChainC.rrF1T2_curveLapseTransfer hS hH hf hV (abs_pos.mpr hV₀.ne) hW
    hCb hK hH₀ hH₁ hH₂
    (h₁.trans_eq (scale _)) (h₂.trans_eq (scale _)) (h₃.trans_eq (scale _))
  exact h.2.2.trans_eq (by dsimp only [Cb]; ring)

end CriticalCollapse.EpsChainB
