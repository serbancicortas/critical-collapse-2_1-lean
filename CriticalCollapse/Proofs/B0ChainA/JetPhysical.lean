module

public import CriticalCollapse.Proofs.B0ChainA.JetGeometry

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 B0.Hyp51 Elem

/-- Graph node B0-JET#rigidity-induction,
physical-domain conditional export. The full IN51 and HYP51 conclusions are
retained as named predecessor hypotheses, including every quantitative row.
The local source solution is the one supplied by REG41/order45 for these
same background fields. All transport, domain transfer, coefficient matching,
vanishing limits and the four-step rigidity induction are proved here. -/
theorem b0Jet_rigidity_of_sourceInputs {n : ℕ} (hn : 4 ≤ n)
    {Λ κ C_E C_H uIn V0 : ℝ} (hΛ : Λ < 0)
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
    (hB0Hyp51 :
      let Dminus := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
      let c := b0c n
      let α := b0alpha n
      let lΩ : ℝ × ℝ → ℝ := fun p => Real.log (Ω2 p)
      (∀ u ∈ Set.Ico uIn 0,
          -- `phi on C0-` (L.1839)
          C_H⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧ |φ (u, 0)| ≤ C_H * |Real.log (-u)| ∧
          C_H⁻¹ * |u|⁻¹ ≤ |partialU Dminus φ (u, 0)| ∧
          |partialU Dminus φ (u, 0)| ≤ C_H * |u|⁻¹ ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] φ) (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus φ))) (u, 0)| ≤
              C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
          -- `r on C0-` (L.1840)
          |r (u, 0) - -u / 2| ≤ C_H * |u| ^ (c ^ 2 + 2) ∧
          |partialU Dminus r (u, 0) + 1 / 2| ≤ C_H * |u| ^ (c ^ 2 + 1) ∧
          |partialV Dminus r (u, 0) - κ / 2 * |u| ^ (c ^ 2 + 2)| ≤
            C_H * (|κ / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
          -- `der r on C0-` (L.1841)
          (∀ i : ℕ, i ≤ 3 + 1 →
            |((partialV Dminus)^[i] r) (u, 0)| ≤ C_H * |u| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
          |partialU Dminus r (u, 0)| ≤ C_H ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
            |((partialV Dminus)^[i - 1] (partialU Dminus (partialV Dminus r))) (u, 0)| ≤
              C_H * |u| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
          -- `Omega on C0-` (L.1842)
          C_H⁻¹ * |u| ^ (c ^ 2) ≤ Ω2 (u, 0) ∧ Ω2 (u, 0) ≤ C_H * |u| ^ (c ^ 2) ∧
          |partialU Dminus Ω2 (u, 0)| ≤ C_H * |u| ^ (c ^ 2 - 1) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] lΩ) (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus lΩ))) (u, 0)| ≤
              C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))))
    : let Dminus := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
      let Dplus := Ico uIn 0 ×ˢ Icc 0 V0
      ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∀ u ∈ Ico uIn 0,
        ((partialV Dplus)^[m] rE (u,0) - (partialV Dminus)^[m] r (u,0) = 0) ∧
        (m ≤ 3 →
          ((partialV Dplus)^[m] φE (u,0) - (partialV Dminus)^[m] φ (u,0) = 0) ∧
          ((partialV Dplus)^[m] (fun p => Real.log (Ω2E p)) (u,0) -
            (partialV Dminus)^[m] (fun p => Real.log (Ω2 p)) (u,0) = 0)) := by
  let Dminus := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
  let Dplus := Ico uIn 0 ×ˢ Icc 0 V0
  have hlocal0 := jet_background_local (by omega : 1 ≤ n) hΛ huIn hBackground
  have hr0pos := (jet_transport_local hlocal0).1
  have hr1pos : ∀ u ∈ Ico uIn 0, 0 < rE (u,0) := by
    intro u hu
    rw [(hB0In51.2.1 u hu).2.1]
    exact hr0pos u hu
  have hlocal1 := jet_exterior_local hV0 hB0In51.1 hr1pos
  let D : Fin 2 → Set (ℝ × ℝ) := ![Dminus,Dplus]
  let R : Fin 2 → ℝ × ℝ → ℝ := ![r,rE]
  let L : Fin 2 → ℝ × ℝ → ℝ := ![(fun p => Real.log (Ω2 p)),(fun p => Real.log (Ω2E p))]
  let P : Fin 2 → ℝ × ℝ → ℝ := ![φ,φE]
  have widenH {u x t : ℝ} (h : |x| ≤ C_H * |u| ^ t) :
      |x| ≤ max C_H C_E * |u| ^ t :=
    h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg u) t))
  have widenE {u x t : ℝ} (h : |x| ≤ C_E * |u| ^ t) :
      |x| ≤ max C_H C_E * |u| ^ t :=
    h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg u) t))
  have hh := jet_rigidity_local (w := b0c n ^ 2 + 1) (C := max C_H C_E)
    huIn (by positivity) D R L P
    (fun s => by
      fin_cases s
      · exact hlocal0
      · exact hlocal1)
    (fun u hu => by
      obtain ⟨hO,hR,hP⟩ := hB0In51.2.1 u hu
      exact ⟨hR,hP,congrArg Real.log hO⟩)
    (fun u hu => by
      obtain ⟨_,_,_,_,_,_,_,_,_,hR,_,_,_,_,_,_,_⟩ := hB0Hyp51 u hu
      have hr := widenH (hR 0 (by omega))
      simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one, R, Matrix.cons_val_zero] using hr)
    (fun s m hm1 hm4 u hu => by
      fin_cases s
      · obtain ⟨_,_,_,_,_,_,_,_,_,hR,_,_,_,_,_,_,_⟩ := hB0Hyp51 u hu
        exact widenH (hR m hm4)
      · obtain ⟨_,_,_,_,_,_,_,_,_,hR,_,_,_,_,_,_,_⟩ :=
          hB0In51.2.2 (u,0) ⟨hu,le_rfl,hV0.le⟩
        exact widenE (hR m hm4))
    (fun s m hm1 hm3 u hu => by
      fin_cases s
      · obtain ⟨_,_,_,_,hP,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := hB0Hyp51 u hu
        exact ⟨widenH (hP m hm1 hm3),widenH (hL m hm1 hm3)⟩
      · obtain ⟨_,_,_,_,hP,_,_,_,_,_,_,_,_,_,_,hL,_⟩ :=
          hB0In51.2.2 (u,0) ⟨hu,le_rfl,hV0.le⟩
        exact ⟨widenE (hP m hm1 hm3),widenE (hL m hm1 hm3)⟩)
  exact hh

end CriticalCollapse.B0ChainA
