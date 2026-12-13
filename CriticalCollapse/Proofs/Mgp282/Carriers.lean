module

public import CriticalCollapse.Proofs.Mgw281.Main

@[expose] public section

namespace CriticalCollapse.Mgp282

/-- and L582: `Ψ = r^(3/2) ∂_r w`, with the radial
partial taken within the Bondi domain `U`. -/
noncomputable def psi (U : Set (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => q.2 ^ (3 / 2 : ℝ) * partialV U w q

/-- and L580: `B = r ∂_u γ̄`, on the Bondi domain `U`. -/
noncomputable def sourceB (U : Set (ℝ × ℝ)) (gb : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => q.2 * partialU U gb q

/-- and L583: `G = √r ∂_r²(B X)`. -/
noncomputable def sourceG (U : Set (ℝ × ℝ)) (gb X : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => Real.sqrt q.2 * partialV U (partialV U (fun p => sourceB U gb p * X p)) q

/-- and L584: the continuous right side `H` of `2n(∂_r Ψ) = H`. -/
noncomputable def sourceH (Λ : ℝ) (U : Set (ℝ × ℝ))
    (gb gam X w : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => -(gb q / q.2) * partialV U (psi U w) q +
    (3 * gb q / (4 * q.2 ^ 2)) * psi U w q +
    2 * partialV U gb q * partialV U (psi U w) q +
    |Λ| * gam q * q.2 ^ 2 * X q ^ 2 * psi U w q + sourceG U gb X q

end CriticalCollapse.Mgp282
