module

public import CriticalCollapse.Proofs.Mg155.Gauge3

@[expose] public section

namespace CriticalCollapse.Mg155

open Set

/-- `γ := Ω²/(u_B' ∂_v r)` with `u_B' = 2 ∂_v r(u,u)`,
as a function of the point `(u,v)` (its value at the Bondi point `(u_B(u), r(u,v))`). -/
noncomputable def bondiGammaB (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Ω2 p / ((2 * partialV D r (p.1, p.1)) * partialV D r p)

/-- `γ̄ := -2 ∂_u r|_v / u_B'`. -/
noncomputable def bondiGammabarB (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -2 * partialU D r p / (2 * partialV D r (p.1, p.1))

/-- Graph node MG-BONDI-EQ, clauses (B6) and "on Γ: γ̄ = 1, γ = 2" (
@L283-L299, WCC2 l.927-934), on `Δ_p ⊆ D` with `∂_v r > 0` (same hypotheses as
`mgBondiGauge`): `m = 1 - 2 γ̄/γ + |Λ| r²` at every point of `Δ_p`, and `γ̄ = 1`, `γ = 2` at
every centre point `(s,s)`, `s ∈ [0,a)`. The remaining clauses (B1)-(B5), (B1-out), (B1-in),
(B1-ξ) are NOT proved here. -/
theorem mgBondiEq_mass_centre {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {a : ℝ} (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    (∀ p ∈ deltaP a, hawkingMass Λ D Ω2 r p =
      1 - 2 * bondiGammabarB D r p / bondiGammaB D Ω2 r p + |Λ| * r p ^ 2) ∧
    (∀ s ∈ Ico 0 a, bondiGammabarB D r (s, s) = 1 ∧ bondiGammaB D Ω2 r (s, s) = 2) := by
  have hsol := h.2.2.2.2.2.1
  constructor
  · intro p hp
    have hc := hv (p.1, p.1) (diag_mem_deltaP (fst_mem_Ico hp))
    have hb := hv p hp
    have hΩ := hsol.2.2.2.2.2.1 p (hDp hp)
    unfold hawkingMass bondiGammaB bondiGammabarB
    rw [abs_of_neg hΛ]
    field_simp
    ring
  · intro s hs
    have hmem := diag_mem_deltaP hs
    have hc := hv (s, s) hmem
    have hfo := BPIds2.gt04_centre_firstOrder (BPIds2.gt04_regularCentre_of_isDevelopment h)
      (hDp hmem)
    constructor
    · unfold bondiGammabarB
      simp only
      rw [hfo.1]
      field_simp
    · unfold bondiGammaB
      simp only
      rw [hfo.2.2.1]
      field_simp
      ring

end CriticalCollapse.Mg155
