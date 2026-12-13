module

public import CriticalCollapse.Proofs.RiiOwnerC.CanonicalSource
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdAlgebra

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set

/-- Auxiliary source-jet estimate for RII-D3PHI (RII-MAIN-GAPS 7.4):
the actual within-domain integrand is controlled by the literal six-group
kernel. Each premise is a pointwise component bound used only in this
analysis helper; the full source adapter supplies these from predecessors. -/
theorem scalarThird_source_kernel {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (regionIIV n c Λ uIn) Ω2 r φ)
    (hpos : ∀ p ∈ regionIIV n c Λ uIn, 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ regionIIV n c Λ uIn)
    {X Y m B : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (hm : 0 ≤ m) (hB : 1 ≤ B)
    (hi5 : |(r p)^(-5/2:ℝ)| ≤ B*X^(-5/2:ℝ))
    (hi3 : |(r p)^(-3/2:ℝ)| ≤ B*X^(-3/2:ℝ))
    (hi1 : |(r p)^(-1/2:ℝ)| ≤ B*X^(-1/2:ℝ))
    (hh : |partialV (regionIIV n c Λ uIn) r p| ≤ B*(X^(c^2+2)+Y^(2*(n:ℝ)-1)))
    (hh' : |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) r) p| ≤
      B*(X^(2*c^2+3)+X^(c^2+2)*Y^((n:ℝ)-1)*m^(-1/2:ℝ)+Y^(2*(n:ℝ)-2)))
    (hh'' : |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn)
      (partialV (regionIIV n c Λ uIn) r)) p| ≤
      B*(X^(3*c^2+4)+X^(c^2+2)*Y^((n:ℝ)-2)*m^(-1/2:ℝ)+Y^(2*(n:ℝ)-3)))
    (hpu : |partialU (regionIIV n c Λ uIn) φ p| ≤ B*X^(-1:ℝ))
    (hpuv : |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ) p| ≤
      B*(X^(c^2)+Y^((n:ℝ)-1)*X^(-3/2:ℝ)))
    (hpuvv : |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn)
      (partialV (regionIIV n c Λ uIn) φ)) p| ≤ B*(X^(2*c^2+1)+Y^((n:ℝ)-2)*X^(-3/2:ℝ))) :
    let q := c^2
    let N := (n:ℝ)
    |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn)
      (fun q => (1/(2*Real.sqrt (r q))) * partialV (regionIIV n c Λ uIn) r q *
        partialU (regionIIV n c Λ uIn) φ q)) p| ≤ B^5 * (X ^ (-7/2 : ℝ) * (X^(q+2)+Y^(2*N-1))^3 +
        3*X^(-5/2:ℝ)*(X^(q+2)+Y^(2*N-1))*
          (X^(2*q+3)+X^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2)) +
        X^(-3/2:ℝ)*(X^(q+2)+Y^(2*N-1))^2*(X^q+Y^(N-1)*X^(-3/2:ℝ)) +
        X^(-3/2:ℝ)*(X^(3*q+4)+X^(q+2)*Y^(N-2)*m^(-1/2:ℝ)+Y^(2*N-3)) +
        2*X^(-1/2:ℝ)*(X^(2*q+3)+X^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2))*
          (X^q+Y^(N-1)*X^(-3/2:ℝ)) +
        X^(-1/2:ℝ)*(X^(q+2)+Y^(2*N-1))*(X^(2*q+1)+Y^(N-2)*X^(-3/2:ℝ))) := by
  intro q N
  rw [riiD3Phi_integrand_source hn hc hΛ hsol hpos hp]
  have H := scalarThird_polynomial_bound hB
    (by positivity : 0 ≤ X^(-5/2:ℝ)) (by positivity : 0 ≤ X^(-3/2:ℝ))
    (by positivity : 0 ≤ X^(-1/2:ℝ))
    (by positivity : 0 ≤ X^(q+2)+Y^(2*N-1))
    (by positivity : 0 ≤ X^(2*q+3)+X^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2))
    (by positivity : 0 ≤ X^(3*q+4)+X^(q+2)*Y^(N-2)*m^(-1/2:ℝ)+Y^(2*N-3))
    (by positivity : 0 ≤ X^(-1:ℝ))
    (by positivity : 0 ≤ X^q+Y^(N-1)*X^(-3/2:ℝ))
    (by positivity : 0 ≤ X^(2*q+1)+Y^(N-2)*X^(-3/2:ℝ))
    hi5 hi3 hi1 hh hh' hh'' hpu hpuv hpuvv
  apply H.trans_eq
  have he1 : X^(-7/2:ℝ) = X^(-5/2:ℝ)*X^(-1:ℝ) := by
    rw [← Real.rpow_add hX]; congr 1; norm_num
  have he2 : X^(-5/2:ℝ) = X^(-3/2:ℝ)*X^(-1:ℝ) := by
    rw [← Real.rpow_add hX]; congr 1; norm_num
  have he3 : X^(-3/2:ℝ) = X^(-1/2:ℝ)*X^(-1:ℝ) := by
    rw [← Real.rpow_add hX]; congr 1; norm_num
  simp only [he1,he2,he3]
  ring

end CriticalCollapse.RiiOwnerC
