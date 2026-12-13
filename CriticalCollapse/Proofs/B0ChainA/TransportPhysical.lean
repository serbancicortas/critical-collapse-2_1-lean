module

public import CriticalCollapse.Proofs.B0ChainA.JetGeometry

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 B0.Hyp51 Elem

/-- Graph node B0-JET#transport-system:
complete expanded finite transport on the actual background and exterior
derivative domains. The full IN51 predecessor is retained; background local
regularity is the REG41 source solution. The definitions jetRhsR/P/L display
every lower-order term, and jet_rhs_triangular proves their triangularity. -/
theorem b0Jet_transport_system_of_sourceInputs {n : ℕ} (hn : 4 ≤ n)
    {Λ κ C_E uIn V0 : ℝ} (hΛ : Λ < 0)
    (huIn : uIn < 0) (hV0 : 0 < V0)
    {Ω2 r φ Ω2E rE φE : ℝ × ℝ → ℝ}
    (hBackground : ConeInputs n Λ uIn r (fun p => Real.log (Ω2 p)) φ)
    (hB0In51 :
      let c := b0c n
      let α := b0alpha n
      let Dplus := Ico uIn 0 ×ˢ Icc 0 V0
      IsDoubleNullSolution 3 Λ Dplus Ω2E rE φE ∧
      -- (E2) agrees on C_0^- and matches transverse V-jets (L.1845; `#jet-matching-on-c0`)
      (∀ u ∈ Set.Ico uIn 0,
        Ω2E (u, 0) = Ω2 (u, 0) ∧ rE (u, 0) = r (u, 0) ∧ φE (u, 0) = φ (u, 0)) ∧
      -- (E3) quantitative estimates `(phi on C0-)`–`(Omega on C0-)` on R_Ext (L.1849)
      (∀ p ∈ Dplus,
        C_E⁻¹ * |Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C_E * |Real.log (-p.1)| ∧
        C_E⁻¹ * |p.1|⁻¹ ≤ |partialU Dplus φE p| ∧ |partialU Dplus φE p| ≤ C_E * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV Dplus)^[j] φE) p| ≤ C_E * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV Dplus)^[j - 1] (partialU Dplus (partialV Dplus φE))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
        |rE p - -p.1 / 2| ≤ C_E * |p.1| ^ (c ^ 2 + 2) ∧
        |partialU Dplus rE p + 1 / 2| ≤ C_E * |p.1| ^ (c ^ 2 + 1) ∧
        |partialV Dplus rE p - κ / 2 * |p.1| ^ (c ^ 2 + 2)| ≤
          C_E * (|κ / 2 * |p.1| ^ (c ^ 2 + 2)| * |p.1| ^ (2 - α)) ∧
        (∀ i : ℕ, i ≤ 3 + 1 →
          |((partialV Dplus)^[i] rE) p| ≤ C_E * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
        |partialU Dplus rE p| ≤ C_E ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
          |((partialV Dplus)^[i - 1] (partialU Dplus (partialV Dplus rE))) p| ≤
            C_E * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
        C_E⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2E p ∧ Ω2E p ≤ C_E * |p.1| ^ (c ^ 2) ∧
        |partialU Dplus Ω2E p| ≤ C_E * |p.1| ^ (c ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV Dplus)^[j] (fun p => Real.log (Ω2E p))) p| ≤ C_E * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV Dplus)^[j - 1] (partialU Dplus (partialV Dplus (fun p => Real.log (Ω2E p))))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) )
    : let D : Fin 2 → Set (ℝ × ℝ) :=
        ![toUV n '' regionII n Λ uIn ∪ coneC0minus uIn, Ico uIn 0 ×ˢ Icc 0 V0]
      let R : Fin 2 → ℝ × ℝ → ℝ := ![r,rE]
      let L : Fin 2 → ℝ × ℝ → ℝ :=
        ![(fun p => Real.log (Ω2 p)),(fun p => Real.log (Ω2E p))]
      let P : Fin 2 → ℝ × ℝ → ℝ := ![φ,φE]
      ∀ s : Fin 2,
    let J := actualJetOn (D s) (Ico uIn 0) (R s) (L s) (P s) (fun u => (u,0))
    (∀ u ∈ Ico uIn 0, 0 < R s (u,0)) ∧
    (∀ u ∈ Ico uIn 0,
      HasDerivWithinAt (fun t => R s (t,0)) (J.rU u) (Ico uIn 0) u ∧
      HasDerivWithinAt (fun t => P s (t,0)) (J.phiU u) (Ico uIn 0) u) ∧
    (∀ u ∈ Ico uIn 0,
      J.rUV u = jetRhsR J Λ 1 u ∧ J.rUVV u = jetRhsR J Λ 2 u ∧
      J.phiUV u = jetRhsP J 1 u ∧ J.phiUVV u = jetRhsP J 2 u ∧
      J.OmV u = J.Om u * J.ellV u ∧
      J.OmVV u = J.Om u * (J.ellVV u + J.ellV u ^ 2) ∧
      J.OmVVV u = J.Om u * (J.ellVVV u +
        3 * J.ellVV u * J.ellV u + J.ellV u ^ 3)) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∀ u ∈ Ico uIn 0,
      HasDerivWithinAt (fun t => (partialV (D s))^[m] (R s) (t,0))
        (jetRhsR J Λ m u) (Ico uIn 0) u) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ u ∈ Ico uIn 0,
      HasDerivWithinAt (fun t => (partialV (D s))^[m] (P s) (t,0))
        (jetRhsP J m u) (Ico uIn 0) u ∧
      HasDerivWithinAt (fun t => (partialV (D s))^[m] (L s) (t,0))
        (jetRhsL J Λ m u) (Ico uIn 0) u) := by
  have hlocal0 := jet_background_local (by omega : 1 ≤ n) hΛ huIn hBackground
  have hr0pos := (jet_transport_local hlocal0).1
  have hr1pos : ∀ u ∈ Ico uIn 0, 0 < rE (u,0) := by
    intro u hu
    rw [(hB0In51.2.1 u hu).2.1]
    exact hr0pos u hu
  have hlocal1 := jet_exterior_local hV0 hB0In51.1 hr1pos
  dsimp only
  intro s
  fin_cases s
  · exact jet_transport_local hlocal0
  · exact jet_transport_local hlocal1

end CriticalCollapse.B0ChainA
