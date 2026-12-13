module

public import CriticalCollapse.Proofs.RrChainB.OutgoingPowerCalculus
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section

namespace CriticalCollapse.Cond

open Set GammaCe RrChainB

set_option autoImplicit false

/-- Agreement on the perturbed centre cone determines the background
radius derivative and therefore the normalized anomaly on its full
clipped interval. -/
theorem rr64b2Seam_anomalyEqOfCone {t X eps Λ m : ℝ} (ht : t < 0) (hX : X < 0)
    (hm : 0 < m) (s₁ s₂ : NonCollapsingSolutionData t X eps Λ)
    (hEq : ∀ v ∈ Icc t X, s₁.radiusEps (t,v) = s₂.radiusEps (t,v)) :
    let σ := -|t|^(1/(2*m))
    let Vend := -|X|^(1/(2*m))
    let H := fun (s : NonCollapsingSolutionData t X eps Λ) W =>
      let v := outgoingPowerInverse m (if σ < W then W else σ)
      eps*(2-eps)*Real.log (2*partialV s.domain s.radius (t,v))
    EqOn (H s₁) (H s₂) (Iic Vend) := by
  intro σ Vend H W hW
  have hσ : σ < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)
  have hV : Vend < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hX.ne) _)
  have hσV : σ < Vend := by
    change -|t|^(1/(2*m)) < -|X|^(1/(2*m))
    rw [abs_of_neg ht,abs_of_neg hX]
    exact neg_lt_neg (Real.rpow_lt_rpow (by linarith) (neg_lt_neg s₁.hab) (by positivity))
  have htInv : outgoingPowerInverse m σ = t := rrF1ChDef_powerInverse_left hm ht
  have hXInv : outgoingPowerInverse m Vend = X := rrF1ChDef_powerInverse_left hm hX
  let W₀ := if σ < W then W else σ
  have hW₀ : W₀ ∈ Icc σ Vend := by
    by_cases hh : σ < W
    · exact ⟨by simpa [W₀,hh] using hh.le,by simpa [W₀,hh] using hW⟩
    · simpa [W₀,hh] using hσV.le
  have hMono := (rrF1ChDef_powerInverseGeometry hm).2.monotoneOn
  let v := outgoingPowerInverse m W₀
  have hv : v ∈ Icc t X := by
    rw [← htInv,← hXInv]
    exact ⟨hMono hσ (hW₀.2.trans_lt hV) hW₀.1,hMono (hW₀.2.trans_lt hV) hV hW₀.2⟩
  have hCone : ∀ v ∈ Icc t X, s₁.radius (t,v) = s₂.radius (t,v) :=
    fun w hw => (s₁.radius_data w hw).symm.trans ((hEq w hw).trans (s₂.radius_data w hw))
  have hTrace (s : NonCollapsingSolutionData t X eps Λ) :
      HasDerivWithinAt (fun w => s.radius (t,w)) (partialV s.domain s.radius (t,v)) (Icc t X) v :=
    trace_hasDerivWithinAt s.cone
      (s.solution.2.2.2.1.differentiableOn (by norm_num) _ (s.cone v hv))
  have heq := (uniqueDiffOn_Icc s₁.hab v hv).eq_deriv _ (hTrace s₁)
    ((hTrace s₂).congr_of_mem hCone hv)
  change eps*(2-eps)*Real.log (2*partialV s₁.domain s₁.radius (t,v)) =
    eps*(2-eps)*Real.log (2*partialV s₂.domain s₂.radius (t,v))
  rw [heq]

end CriticalCollapse.Cond
