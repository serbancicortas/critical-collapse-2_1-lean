module

public import CriticalCollapse.Proofs.Cont180.BondiAvg

@[expose] public section

namespace CriticalCollapse.Cont180

open Set Mg155

/-- Graph node MG-BONDI-EQ (WCC2 l.927-934), in the Bondi
chart `Φ(u,v) = (u_B(u), r(u,v))` of MG-BONDI-GAUGE on `Δ_p = Δ(0,a)∖{(a,a)} ⊆ D` with
`∂_v r > 0`. All partials `∂_u, ∂_r` are within the Bondi domain `Φ(Δ_p)` of the pulled-back
fields (`φ ∘ Φ⁻¹`, `Φ⁻¹ = invFunOn`), `X = ∂_r φ`, `w = ∂_u φ`, `Y = nφ = w - (γ̄/2) X`,
`n = ∂_u - (γ̄/2) ∂_r`, `γ = Ω²/(u_B' ∂_v r)`, `γ̄ = -2 ∂_u r/u_B'`, `m` the Hawking mass.
Conclusions, for every point `q = (u,r)` of `Φ(Δ_p)` (`r > 0` where `r⁻¹` occurs):
(B1) `2 ∂_u∂_rφ + r⁻¹∂_uφ - r⁻¹∂_r(r γ̄ X) = 0`; (B2) `∂_r log γ = r X²`;
(B3) `∂_r γ̄ = |Λ| r γ`; (B4) `n m = -4 r γ⁻¹ Y²`; (B5) `∂_r m = 2 r (γ̄/γ) X²`;
(B6) `m = 1 - 2γ̄/γ + |Λ| r²`; on `Γ` (`r = 0`): `γ̄ = 1`, `γ = 2`;
(B1-out) `2r∂_rY + Y = (γ̄/2)X` and `Y = ½ avg_r(γ̄ X)` (`r > 0`, `avg_r f = (2√r)⁻¹ ∫_0^r f s^{-1/2} ds`
along the radial section `{u} × [0,r]`); (B1-in) `nX = ∂_rY + ½(∂_rγ̄)X = (γ̄X - 2Y)/(4r) + ½(∂_rγ̄)X`;
(B1-ξ) `ξ := w - γ̄X` satisfies `∂_r(rξ) = -r∂_r w` and `ξ(u,0) = 0`.
-/
theorem mgBondiEq {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) {a : ℝ} (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    (∀ q ∈ bondiImage D r a, 0 < q.2 →
      2 * partialU (bondiImage D r a) (bondiX D r φ a) q + q.2⁻¹ * bondiW D r φ a q -
        q.2⁻¹ * partialV (bondiImage D r a)
          (fun s => s.2 * bondiGamBar D r a s * bondiX D r φ a s) q = 0) ∧
    (∀ q ∈ bondiImage D r a,
      partialV (bondiImage D r a) (fun s => Real.log (bondiGam D Ω2 r a s)) q =
        q.2 * bondiX D r φ a q ^ 2) ∧
    (∀ q ∈ bondiImage D r a, partialV (bondiImage D r a) (bondiGamBar D r a) q =
      |Λ| * q.2 * bondiGam D Ω2 r a q) ∧
    (∀ q ∈ bondiImage D r a,
      partialU (bondiImage D r a) (bondiMass Λ D Ω2 r a) q -
        1 / 2 * bondiGamBar D r a q * partialV (bondiImage D r a) (bondiMass Λ D Ω2 r a) q =
      -4 * q.2 * (bondiGam D Ω2 r a q)⁻¹ * bondiY D r φ a q ^ 2) ∧
    (∀ q ∈ bondiImage D r a, partialV (bondiImage D r a) (bondiMass Λ D Ω2 r a) q =
      2 * q.2 * (bondiGamBar D r a q / bondiGam D Ω2 r a q) * bondiX D r φ a q ^ 2) ∧
    (∀ q ∈ bondiImage D r a, bondiMass Λ D Ω2 r a q =
      1 - 2 * bondiGamBar D r a q / bondiGam D Ω2 r a q + |Λ| * q.2 ^ 2) ∧
    (∀ q ∈ bondiImage D r a, q.2 = 0 →
      bondiGamBar D r a q = 1 ∧ bondiGam D Ω2 r a q = 2) ∧
    (∀ q ∈ bondiImage D r a,
      2 * q.2 * partialV (bondiImage D r a) (bondiY D r φ a) q + bondiY D r φ a q =
        bondiGamBar D r a q / 2 * bondiX D r φ a q) ∧
    (∀ q ∈ bondiImage D r a, 0 < q.2 →
      bondiY D r φ a q = 1 / 2 * ((2 * Real.sqrt q.2)⁻¹ *
        ∫ s in (0 : ℝ)..q.2,
          bondiGamBar D r a (q.1, s) * bondiX D r φ a (q.1, s) * (Real.sqrt s)⁻¹)) ∧
    (∀ q ∈ bondiImage D r a, 0 < q.2 →
      partialU (bondiImage D r a) (bondiX D r φ a) q -
          bondiGamBar D r a q / 2 * partialV (bondiImage D r a) (bondiX D r φ a) q =
        partialV (bondiImage D r a) (bondiY D r φ a) q +
          1 / 2 * partialV (bondiImage D r a) (bondiGamBar D r a) q * bondiX D r φ a q ∧
      partialU (bondiImage D r a) (bondiX D r φ a) q -
          bondiGamBar D r a q / 2 * partialV (bondiImage D r a) (bondiX D r φ a) q =
        (bondiGamBar D r a q * bondiX D r φ a q - 2 * bondiY D r φ a q) / (4 * q.2) +
          1 / 2 * partialV (bondiImage D r a) (bondiGamBar D r a) q * bondiX D r φ a q) ∧
    (∀ q ∈ bondiImage D r a,
      partialV (bondiImage D r a)
          (fun s => s.2 * (bondiW D r φ a s - bondiGamBar D r a s * bondiX D r φ a s)) q =
        - q.2 * partialV (bondiImage D r a) (bondiW D r φ a) q ∧
      (q.2 = 0 → bondiW D r φ a q - bondiGamBar D r a q * bondiX D r φ a q = 0)) :=
  ⟨clause_B1 hΛ h ha hDp hv, clause_B2 hΛ h ha hDp hv, clause_B3 hΛ h ha hDp hv,
    clause_B4 hΛ h ha hDp hv, clause_B5 hΛ h ha hDp hv, clause_B6 hΛ h ha hDp hv,
    clause_gamma hΛ h ha hDp hv, clause_B1out hΛ h ha hDp hv, clause_avg hΛ h ha hDp hv, clause_B1in hΛ h ha hDp hv,
    clause_Bxi hΛ h ha hDp hv⟩

end CriticalCollapse.Cont180
