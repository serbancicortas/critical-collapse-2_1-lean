module

public import CriticalCollapse.Proofs.RiEps.GammaTransport

@[expose] public section
namespace CriticalCollapse.EpsChainB
open Set DoubleNull

/-- Graph node P:region-ii-epsilon-part-1-proposition#c1-difference-double-null,
II-F-CLOSE §5, equation (5.1): the exact chart-invariant gamma difference
identity follows from the two primitive Raychaudhuri equations. The
coefficient is expressed through the relative radius and gamma errors
and delta-m-prime; the source chart multiplier cancels from the final
relative coefficient. No numerical gamma-difference estimate is assumed. -/
theorem gammaDifference_chartInvariantIdentity
    {D : Set (ℝ × ℝ)} {Λ ε m : ℝ}
    {Ω Ωε r rε φ φε : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hsolε : IsDoubleNullSolution 2 Λ D Ωε rε φε)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : 0 < r p)
    (hv : 0 < partialV D r p) (hvε : 0 < partialV D rε p) (hm : 0 < m) :
    let γ := fun q => Ω q/partialV D r q
    let γε := fun q => Ωε q/partialV D rε q
    let W := γ p*r p/partialV D r p
    let a := γε p/γ p-1
    let δr := rε p-r p
    let δm := Real.log (m*partialV D rε p/partialV D r p)
    let K := (1+a)*(1+δr/r p)*Real.exp (-δm)
    let P := m*partialV D φε p-(1-ε)*partialV D φ p
    m*partialV D γε p-partialV D γ p =
      W*((K*(1-ε)^2-1)*(partialV D φ p)^2+
        K*(2*(1-ε)*P*partialV D φ p+P^2)) := by
  intro γ γε W a δr δm K P
  have hγ : 0 < γ p := div_pos (hsol.2.2.2.2.2.1 p hp) hv
  have hlog : 0 < m*partialV D rε p/partialV D r p := div_pos (mul_pos hm hvε) hv
  have hK : K = γε p*rε p/(m*partialV D rε p)/W := by
    dsimp only [K,a,δr,δm,W]
    rw [Real.exp_neg, Real.exp_log hlog]
    field_simp [hγ.ne',hr.ne',hv.ne',hvε.ne',hm.ne']
    ring
  have he := RiEps.gamma_partialV_of_solution hsolε hp hvε
  have hb := RiEps.gamma_partialV_of_solution hsol hp hv
  change partialV D γε p = γε p*(rε p*(partialV D φε p)^2/partialV D rε p) at he
  change partialV D γ p = γ p*(r p*(partialV D φ p)^2/partialV D r p) at hb
  rw [he,hb,hK]
  dsimp only [P,W]
  field_simp [hγ.ne',hr.ne',hv.ne',hvε.ne',hm.ne']
  ring

end CriticalCollapse.EpsChainB
