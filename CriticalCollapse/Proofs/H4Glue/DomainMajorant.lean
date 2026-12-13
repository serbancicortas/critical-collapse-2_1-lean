module

public import CriticalCollapse.Proofs.H4Glue.FactorMajorant
public import CriticalCollapse.Proofs.H4Glue.SqrtBound
public import CriticalCollapse.Proofs.H4Glue.DomainSource

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set Upg277 B0.Hyp51

/-- Graph node H4-RII#exponent-bookkeeping, actual commuted source
(H4MG-CLOSE L31–45,52): apply the printed physical derivative bounds
to the genuine thirteen-product identity. The monomial majorant is
proved here, rather than supplied as a new premise. The only remaining
quantitative inputs are the B0-IN41 table and H4-R4II fourth-radius row. -/
theorem h4Rii_sourceMajorant_domain_of_inputs {D : Set (ℝ × ℝ)} {Λ n U V W C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hB0IN41_smooth : IsDoubleNullSolution 4 Λ D Ω r φ)
    (hint : D ⊆ closure (interior D))
    (hr : ∀ q ∈ D, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ D)
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 2 ≤ C)
    (hB0IN41_radius : U/4 ≤ r p) :
    let c2 := (2*n-1)/(2*n)
    let pu := partialU D φ p
    let r4 := ((partialV D)^[4] r) p
    let z := (Real.sqrt (r p))⁻¹
    let r1 := ((partialV D)^[1] r) p
    let r2 := ((partialV D)^[2] r) p
    let r3 := ((partialV D)^[3] r) p
    let ru := partialU D r p
    let ruv := ((partialV D)^[1] (partialU D r)) p
    let ruvv := ((partialV D)^[2] (partialU D r)) p
    let pv := ((partialV D)^[1] φ) p
    let puv := ((partialV D)^[1] (partialU D φ)) p
    let pvv := ((partialV D)^[2] φ) p
    let puvv := ((partialV D)^[2] (partialU D φ)) p
    let pvvv := ((partialV D)^[3] φ) p
    ∀ (hB0IN41_pu : |pu| ≤ C*(sourceMonomial U V W (-1,0,0)+sourceMonomial U V W (1-c2*(c2+1),0,0))),
    ∀ (hH4R4II : |r4| ≤ C*(sourceMonomial U V W (4*c2+5,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0))),
    ∀ (hB0IN41_r1 : |r1| ≤ C*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))),
    ∀ (hB0IN41_r2 : |r2| ≤ C*(sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0))),
    ∀ (hB0IN41_r3 : |r3| ≤ C*(sourceMonomial U V W (3*c2+4,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,2*n-3,0))),
    ∀ (hB0IN41_ru : |ru| ≤ C*(sourceMonomial U V W (0,0,0))),
    ∀ (hB0IN41_ruv : |ruv| ≤ C*(sourceMonomial U V W (c2+1,0,0))),
    ∀ (hB0IN41_ruvv : |ruvv| ≤ C*(sourceMonomial U V W (2*c2+2,0,0)+sourceMonomial U V W (c2+1,n-1,-1/2))),
    ∀ (hB0IN41_pv : |pv| ≤ C*(sourceMonomial U V W (-1/2,n-1,0)+sourceMonomial U V W (c2+1,0,0))),
    ∀ (hB0IN41_puv : |puv| ≤ C*(sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0))),
    ∀ (hB0IN41_pvv : |pvv| ≤ C*(sourceMonomial U V W (-1/2,n-2,0)+sourceMonomial U V W (2*c2+2,0,0))),
    ∀ (hB0IN41_puvv : |puvv| ≤ C*(sourceMonomial U V W (-3/2,n-2,0)+sourceMonomial U V W (2*c2+1,0,0))),
    ∀ (hB0IN41_pvvv : |pvvv| ≤ C*(sourceMonomial U V W (3*c2+3,0,0)+sourceMonomial U V W (-1/2,n-3,0)+sourceMonomial U V W (c2+1,n-2,-1/2))),
    |(partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) p| ≤ 1000*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hB0IN41_pu hH4R4II hB0IN41_r1 hB0IN41_r2 hB0IN41_r3 hB0IN41_ru hB0IN41_ruv hB0IN41_ruvv hB0IN41_pv hB0IN41_puv hB0IN41_pvv hB0IN41_puvv hB0IN41_pvvv
  let pu := partialU D φ p
  let r4 := ((partialV D)^[4] r) p
  let z := (Real.sqrt (r p))⁻¹
  let r1 := ((partialV D)^[1] r) p
  let r2 := ((partialV D)^[2] r) p
  let r3 := ((partialV D)^[3] r) p
  let ru := partialU D r p
  let ruv := ((partialV D)^[1] (partialU D r)) p
  let ruvv := ((partialV D)^[2] (partialU D r)) p
  let pv := ((partialV D)^[1] φ) p
  let puv := ((partialV D)^[1] (partialU D φ)) p
  let pvv := ((partialV D)^[2] φ) p
  let puvv := ((partialV D)^[2] (partialU D φ)) p
  let pvvv := ((partialV D)^[3] φ) p
  have hz : |z| ≤ C*sourceMonomial U V W (-1/2,0,0) := by
    simpa only [sourceMonomial,Real.rpow_zero,mul_one,z,neg_div] using h4Rii_invSqrt_bound hU hC hB0IN41_radius
  have hm := h4Rii_factor_majorant hn hU hV hW (le_trans (by norm_num : (1:ℝ)≤2) hC) hB0IN41_pu hH4R4II hz hB0IN41_r1 hB0IN41_r2 hB0IN41_r3 hB0IN41_ru hB0IN41_ruv hB0IN41_ruvv hB0IN41_pv hB0IN41_puv hB0IN41_pvv hB0IN41_puvv hB0IN41_pvvv
  have he := h4Rii_source_thirteen_products_domain hB0IN41_smooth hint hr hp
  dsimp only at he
  have heq : (partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) p = (1/2:ℝ)*pu*r4*z-(2:ℝ)*puvv*r1*r1*z*z*z-(15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z-(3/4:ℝ)*pu*r2*r2*z*z*z+(3/2:ℝ)*puv*r3*z+(3/2:ℝ)*puvv*r2*z+(9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z-(13/4:ℝ)*puv*r1*r2*z*z*z-(5/4:ℝ)*pu*r1*r3*z*z*z-(1/2:ℝ)*pvv*r1*ruv*z*z*z-(1/4:ℝ)*pv*r1*ruvv*z*z*z-(1/4:ℝ)*pvvv*r1*ru*z*z*z+(9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z := by
    rw [he]
    dsimp [pu,r4,z,r1,r2,r3,ru,ruv,ruvv,pv,puv,pvv,puvv,pvvv]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [heq]
  exact hm

end CriticalCollapse.H4Glue
