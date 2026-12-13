module

public import CriticalCollapse.Proofs.H4Glue.DomainAlgebra

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-RII#exponent-bookkeeping (H4MG-CLOSE L43–52):
the thirteen-product source identity on the actual smooth solution
domain. All derivatives are frozen within-domain derivatives, including
on its boundary. The mixed formula is derived from the wave equation. -/
theorem h4Rii_source_thirteen_products_domain {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 4 Λ D Ω r φ)
    (hint : D ⊆ closure (interior D))
    (hr : ∀ q ∈ D, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ D) :
    let s := Real.sqrt (r p)
    let rV := ((partialV D)^[1] r) p
    let rVV := ((partialV D)^[2] r) p
    let rVVV := ((partialV D)^[3] r) p
    let rVVVV := ((partialV D)^[4] r) p
    let rU := partialU D r p
    let rUV := ((partialV D)^[1] (partialU D r)) p
    let rUVV := ((partialV D)^[2] (partialU D r)) p
    let φU := partialU D φ p
    let φV := ((partialV D)^[1] φ) p
    let φVV := ((partialV D)^[2] φ) p
    let φVVV := ((partialV D)^[3] φ) p
    let φUV := ((partialV D)^[1] (partialU D φ)) p
    let φUVV := ((partialV D)^[2] (partialU D φ)) p
    (partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) p =
      φU*rVVVV/(2*s)-2*φUVV*rV^2/s^3-15*φU*rV^4/(16*s^7)-3*φU*rVV^2/(4*s^3)+
      3*φUV*rVVV/(2*s)+3*φUVV*rVV/(2*s)+9*φUV*rV^3/(8*s^5)-
      13*φUV*rV*rVV/(4*s^3)-5*φU*rV*rVVV/(4*s^3)-φVV*rV*rUV/(2*s^3)-
      φV*rV*rUVV/(4*s^3)-φVVV*rV*rU/(4*s^3)+9*φU*rV^2*rVV/(4*s^5) := by
  have hmix := h4Mix_domain hsol hint hr hp
  have hexp := Trans.h4Trans_expansion hsol le_rfl hr hp
  change 2*(partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) p = _ at hexp
  change ((partialV D)^[3] (partialU D φ)) p = _ at hmix
  change 2*(partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) p =
    ((partialV D)^[4] r) p*partialU D φ p/Real.sqrt (r p)+
    ((partialV D)^[1] r) p*((partialV D)^[3] (partialU D φ)) p/Real.sqrt (r p)+
    3*((partialV D)^[3] r) p*((partialV D)^[1] (partialU D φ)) p/Real.sqrt (r p)+
    3*((partialV D)^[2] r) p*((partialV D)^[2] (partialU D φ)) p/Real.sqrt (r p)-
    3/2*((partialV D)^[1] r) p^2*((partialV D)^[2] (partialU D φ)) p/Real.sqrt (r p)^3-
    3/2*((partialV D)^[2] r) p^2*partialU D φ p/Real.sqrt (r p)^3-
    2*((partialV D)^[1] r) p*((partialV D)^[3] r) p*partialU D φ p/Real.sqrt (r p)^3-
    9/2*((partialV D)^[1] r) p*((partialV D)^[2] r) p*((partialV D)^[1] (partialU D φ)) p/Real.sqrt (r p)^3+
    9/4*((partialV D)^[1] r) p^3*((partialV D)^[1] (partialU D φ)) p/Real.sqrt (r p)^5+
    9/2*((partialV D)^[1] r) p^2*((partialV D)^[2] r) p*partialU D φ p/Real.sqrt (r p)^5-
    15/8*((partialV D)^[1] r) p^4*partialU D φ p/Real.sqrt (r p)^7 at hexp
  rw [hmix] at hexp
  have hs : Real.sqrt (r p) ≠ 0 := (Real.sqrt_pos.mpr (hr p hp)).ne'
  have hs2 : Real.sqrt (r p)^2=r p := Real.sq_sqrt (hr p hp).le
  dsimp only
  have heq : 2*(partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) p =
      2*(partialU D φ p*((partialV D)^[4] r) p/(2*Real.sqrt (r p))-
        2*((partialV D)^[2] (partialU D φ)) p*((partialV D)^[1] r) p^2/Real.sqrt (r p)^3-
        15*partialU D φ p*((partialV D)^[1] r) p^4/(16*Real.sqrt (r p)^7)-
        3*partialU D φ p*((partialV D)^[2] r) p^2/(4*Real.sqrt (r p)^3)+
        3*((partialV D)^[1] (partialU D φ)) p*((partialV D)^[3] r) p/(2*Real.sqrt (r p))+
        3*((partialV D)^[2] (partialU D φ)) p*((partialV D)^[2] r) p/(2*Real.sqrt (r p))+
        9*((partialV D)^[1] (partialU D φ)) p*((partialV D)^[1] r) p^3/(8*Real.sqrt (r p)^5)-
        13*((partialV D)^[1] (partialU D φ)) p*((partialV D)^[1] r) p*((partialV D)^[2] r) p/(4*Real.sqrt (r p)^3)-
        5*partialU D φ p*((partialV D)^[1] r) p*((partialV D)^[3] r) p/(4*Real.sqrt (r p)^3)-
        ((partialV D)^[2] φ) p*((partialV D)^[1] r) p*((partialV D)^[1] (partialU D r)) p/(2*Real.sqrt (r p)^3)-
        ((partialV D)^[1] φ) p*((partialV D)^[1] r) p*((partialV D)^[2] (partialU D r)) p/(4*Real.sqrt (r p)^3)-
        ((partialV D)^[3] φ) p*((partialV D)^[1] r) p*partialU D r p/(4*Real.sqrt (r p)^3)+
        9*partialU D φ p*((partialV D)^[1] r) p^2*((partialV D)^[2] r) p/(4*Real.sqrt (r p)^5)) := by
    rw [hexp]
    rw [show (2*r p)⁻¹=(2*Real.sqrt (r p)^2)⁻¹ by rw [hs2]]
    simp only [Function.iterate_one]
    field_simp [hs]
    ring
  linarith only [heq]


end CriticalCollapse.H4Glue
