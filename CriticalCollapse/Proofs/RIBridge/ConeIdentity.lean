module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.RrChainA.CurveComparison
public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Section3.GarfinkleGamma

@[expose] public section

namespace CriticalCollapse.RIBridge

open Set DoubleNull GammaCe NCData

/-- Graph node P:region-i-epsilon-proposition (L2509–2511): every prescribed
Region I record satisfies the signed logarithmic cone identity, including a
record obtained by packaging the three frozen fields. -/
theorem regionI_signedCone {c Λ uIn t ε : ℝ}
    (hΛ : Λ < 0) (ht : t < 0) (hc : cEps c ε ≠ 0)
    (S : NonCollapsingSolutionData t (vCurveEps c Λ ε t) ε Λ)
    (hD : S.domainEps = regionIEps uIn t c Λ ε) :
    ∀ v, (t,v) ∈ regionIEps uIn t c Λ ε →
      Real.log (Model2.renormLapse (regionIEps uIn t c Λ ε) S.OmegaEpsSq S.radiusEps (t,v)) -
        Real.log (garfinkleGamma (cEps c ε) (t,v)) =
      (1-ε)^2 * (Real.log (Model2.renormLapse S.domain S.OmegaSq S.radius (t,v)) -
        Real.log (garfinkleGamma c (t,v))) := by
  intro v hv
  have hvI : v ∈ Icc t (vCurveEps c Λ ε t) := ⟨hv.2.2.1,hv.2.2.2⟩
  have hv0 := hvI.2.trans_lt (vCurveEps_neg c Λ ε t hΛ hc ht)
  have hs : 0 < Real.sqrt (v/t) := Real.sqrt_pos.mpr (div_pos_of_neg_of_neg hv0 ht)
  have hlog (x : ℝ) : Real.log (garfinkleGamma x (t,v)) =
      Real.log 2 + (2*x^2)*Real.log ((1+Real.sqrt (v/t))^2/(4*Real.sqrt (v/t))) := by
    unfold garfinkleGamma
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_rpow (by positivity)]
  rw [← hD, hlog, hlog, Model2.renormLapse, Model2.renormLapse,
    gammaFormulaOnCEps_of_solutionData S hvI]
  simp only [cEps, mul_pow]
  ring

end CriticalCollapse.RIBridge
