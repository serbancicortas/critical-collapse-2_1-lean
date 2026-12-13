module

public import Mathlib
public import CriticalCollapse.Proofs.B0.Regions
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set B0 Elem

/-- Graph node B0-JET, conditional assembly.
Both named predecessor hypotheses retain their full source conclusions:
IN51 has E1, E1' and every E3 row; rigidity has all orders 1..4, with
scalar/log-lapse only through order three. -/
theorem b0Jet_of_inputs {n : ℕ} {Λ κ C uIn V0 : ℝ}
    {Ω2 r φ Ω2E rE φE : ℝ × ℝ → ℝ}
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
        C⁻¹ * |Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU Dplus φE p| ∧ |partialU Dplus φE p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV Dplus)^[j] φE) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV Dplus)^[j - 1] (partialU Dplus (partialV Dplus φE))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
        |rE p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
        |partialU Dplus rE p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
        |partialV Dplus rE p - κ / 2 * |p.1| ^ (c ^ 2 + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (c ^ 2 + 2)| * |p.1| ^ (2 - α)) ∧
        (∀ i : ℕ, i ≤ 3 + 1 →
          |((partialV Dplus)^[i] rE) p| ≤ C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
        |partialU Dplus rE p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
          |((partialV Dplus)^[i - 1] (partialU Dplus (partialV Dplus rE))) p| ≤
            C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
        C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2E p ∧ Ω2E p ≤ C * |p.1| ^ (c ^ 2) ∧
        |partialU Dplus Ω2E p| ≤ C * |p.1| ^ (c ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV Dplus)^[j] (fun p => Real.log (Ω2E p))) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV Dplus)^[j - 1] (partialU Dplus (partialV Dplus (fun p => Real.log (Ω2E p))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) )
    (hB0JetRigidity :
      let Dminus := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
      let Dplus := Ico uIn 0 ×ˢ Icc 0 V0
      ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∀ u ∈ Ico uIn 0,
        ((partialV Dplus)^[m] rE (u,0) - (partialV Dminus)^[m] r (u,0) = 0) ∧
        (m ≤ 3 →
          ((partialV Dplus)^[m] φE (u,0) - (partialV Dminus)^[m] φ (u,0) = 0) ∧
          ((partialV Dplus)^[m] (fun p => Real.log (Ω2E p)) (u,0) -
            (partialV Dminus)^[m] (fun p => Real.log (Ω2 p)) (u,0) = 0))) :
    let Dminus := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
    let Dplus := Ico uIn 0 ×ˢ Icc 0 V0
    (∀ u ∈ Ico uIn 0,
      Ω2E (u,0) = Ω2 (u,0) ∧ rE (u,0) = r (u,0) ∧ φE (u,0) = φ (u,0)) ∧
    (∀ u ∈ Ico uIn 0, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      (partialV Dplus)^[j] φE (u,0) = (partialV Dminus)^[j] φ (u,0) ∧
      (partialV Dplus)^[j] (fun p => Real.log (Ω2E p)) (u,0) =
        (partialV Dminus)^[j] (fun p => Real.log (Ω2 p)) (u,0)) ∧
    (∀ u ∈ Ico uIn 0, ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
      (partialV Dplus)^[i] rE (u,0) = (partialV Dminus)^[i] r (u,0)) := by
  refine ⟨hB0In51.2.1, ?_, ?_⟩
  · intro u hu j hj1 hj3
    have hh := (hB0JetRigidity j hj1 (by omega) u hu).2 hj3
    exact ⟨sub_eq_zero.mp hh.1, sub_eq_zero.mp hh.2⟩
  · intro u hu i hi1 hi4
    exact sub_eq_zero.mp (hB0JetRigidity i hi1 hi4 u hu).1

end CriticalCollapse.B0ChainA
