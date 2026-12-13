module

public import CriticalCollapse.Proofs.DoubleNull.Diffeo
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set DoubleNull

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-F1-CH and RR64B-CLOSE section 4.4: subtracting the actual outgoing
chart correction H(V) leaves the incoming logarithmic lapse derivative
unchanged and subtracts precisely H-prime from the outgoing derivative.
All derivatives are within their original domains, including endpoints. -/
theorem logLapse_outgoingCorrection {Λ : ℝ} {D : Set (ℝ × ℝ)} {J : Set ℝ}
    {O R Φ : ℝ × ℝ → ℝ} {H : ℝ → ℝ} {H' : ℝ} {q : ℝ × ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D O R Φ) (hq : q ∈ D)
    (hJ : MapsTo Prod.snd D J) (hH : HasDerivWithinAt H H' J q.2) :
    partialU D (fun z => Real.log (O z)-H z.2) q =
      partialU D (fun z => Real.log (O z)) q ∧
    partialV D (fun z => Real.log (O z)-H z.2) q =
      partialV D (fun z => Real.log (O z)) q-H' := by
  have hlog : ContDiffOn ℝ 2 (fun z => Real.log (O z)) D :=
    hsol.2.2.1.log (fun z hz => (hsol.2.2.2.2.2.1 z hz).ne')
  have hHd : HasFDerivWithinAt (fun z : ℝ × ℝ => H z.2)
      (H' • ContinuousLinearMap.snd ℝ ℝ ℝ) D q :=
    hH.comp_hasFDerivWithinAt q hasFDerivWithinAt_snd hJ
  have hc := partialV_comp_snd (hsol.2.1 q hq) hJ hH
  rw [partialU_sub (hsol.2.1 q hq) (hlog.differentiableOn (by norm_num) q hq)
      hHd.differentiableWithinAt,
    partialV_sub (hsol.2.1 q hq) (hlog.differentiableOn (by norm_num) q hq)
      hHd.differentiableWithinAt,hc.1,hc.2,sub_zero]
  exact ⟨rfl,rfl⟩

end CriticalCollapse.EpsChainB
