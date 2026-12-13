module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio5.BackgroundMixed
public import CriticalCollapse.Proofs.P51x289.Background

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio5
open Set B0 B0.Hyp51 Elem

/-- Graph node B0-HYP51, source-background construction (BRANCH-ZERO
L197–296): convert the actual REG41 solution and all source H1–H13
rows to the exterior source carrier. The collar, mixed-word conversion
and top slice witnesses are proved internally. Enlarging the coefficient
to max(1,C_H) is uniform in the cone and does not change the fields. -/
theorem physicalBackground_exists {n : ℕ} (hn : 4 ≤ n) {Λ κ C_H a : ℝ}
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 0 < C_H) (ha : a < 0)
    (Ω r φ : ℝ × ℝ → ℝ)
    (hs : IsDoubleNullSolution 3 Λ
      (toUV n '' regionII n Λ a ∪ coneC0minus a) Ω r φ)
    (hCone : ConeInputs n Λ a r (fun p => Real.log (Ω p)) φ)
    (hrows :
      let Dminus := toUV n '' B0.regionII n Λ a ∪ coneC0minus a
      let c := b0c n
      let α := b0alpha n
      let lΩ : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
      (∀ u ∈ Set.Ico a 0,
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
          |partialV Dminus r (u, 0) - (κ) / 2 * |u| ^ (c ^ 2 + 2)| ≤
            C_H * (|(κ) / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
          -- `der r on C0-` (L.1841)
          (∀ i : ℕ, i ≤ 3 + 1 →
            |((partialV Dminus)^[i] r) (u, 0)| ≤ C_H * |u| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
          |partialU Dminus r (u, 0)| ≤ C_H ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
            |((partialV Dminus)^[i - 1] (partialU Dminus (partialV Dminus r))) (u, 0)| ≤
              C_H * |u| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
          -- `Omega on C0-` (L.1842)
          C_H⁻¹ * |u| ^ (c ^ 2) ≤ Ω (u, 0) ∧ Ω (u, 0) ≤ C_H * |u| ^ (c ^ 2) ∧
          |partialU Dminus Ω (u, 0)| ≤ C_H * |u| ^ (c ^ 2 - 1) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] lΩ) (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus lΩ))) (u, 0)| ≤
              C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)))) :
    ∃ B : P51x289.ExteriorBackground 3 n Λ κ (max 1 C_H) a,
      B.domain = (toUV n '' regionII n Λ a ∪ coneC0minus a) ∧
      B.lapse = Ω ∧ B.radius = r ∧ B.scalar = φ := by
  dsimp only at hrows
  let D := toUV n '' regionII n Λ a ∪ coneC0minus a
  let I := Ico a 0
  let H := max 1 C_H
  have hCHle : C_H ≤ H := le_max_right _ _
  have hm := physicalBackground_mixed (by omega : 1 ≤ n) hΛ ha hCone
  have widen {x s u : ℝ} (hx : |x| ≤ C_H*|u|^s) : |x| ≤ H*|u|^s :=
    hx.trans (mul_le_mul_of_nonneg_right hCHle (Real.rpow_nonneg (abs_nonneg u) s))
  have lower {x y : ℝ} (hy : 0 ≤ y) (hx : C_H⁻¹*y ≤ x) : H⁻¹*y ≤ x :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ hCH hCHle) hy).trans hx
  have hdata (u : ℝ) (hu : u ∈ I) := hrows u hu
  refine ⟨{
    domain := D, lapse := Ω, radius := r, scalar := φ,
    past := ?_, cone := ?_, collar := ?_, solution := hs,
    h1 := ?_, h2 := ?_, h3 := ?_, h4 := ?_, h5 := ?_, h6 := ?_, h7 := ?_,
    h8 := ?_, h9 := ?_, h10 := ?_, h11 := ?_, h12 := ?_, h13 := ?_,
    scalar_top := ?_, lapse_top := ?_, radius_top := ?_ },rfl,rfl,rfl,rfl⟩
  · intro p hp
    rcases hp with hp | hp
    · exact ((reg41_region_iff (by omega) hΛ).mp hp).2.2.2.le
    · exact (show p.2 = 0 from hp.2.2).le
  · intro u hu
    exact Or.inr ⟨hu.1,hu.2,rfl⟩
  · intro u hu
    have hVC : b0VC n Λ u < 0 := b0Vchart_neg (b0vC_neg n hΛ hu.2)
    obtain ⟨V,hCV,hV⟩ := exists_between hVC
    refine ⟨-V,neg_pos.mpr hV,?_⟩
    intro p hp
    have hpV : V ≤ p.2 := by simpa only [neg_neg] using hp.2.1
    rcases lt_or_eq_of_le hp.2.2 with hp0 | hp0
    · apply Or.inl
      exact (reg41_region_iff (by omega) hΛ).mpr
        ⟨hp.1.1,hp.1.2.trans_lt hu.2,
          ((b0VC_strictMonoOn (by omega) hΛ).monotoneOn
            (hp.1.2.trans_lt hu.2) hu.2 hp.1.2).trans (hCV.le.trans hpV),hp0⟩
    · exact Or.inr ⟨hp.1.1,hp.1.2.trans_lt hu.2,hp0⟩
  · intro u hu
    obtain ⟨lo,hi,_⟩ := hdata u hu
    exact ⟨lower (abs_nonneg _) lo,hi.trans
      (mul_le_mul_of_nonneg_right hCHle (abs_nonneg _))⟩
  · intro u hu
    obtain ⟨_,_,lo,hi,_⟩ := hdata u hu
    exact ⟨lower (inv_nonneg.mpr (abs_nonneg _)) lo,hi.trans
      (mul_le_mul_of_nonneg_right hCHle (inv_nonneg.mpr (abs_nonneg _)))⟩
  · intro u hu j hj hj3
    exact widen ((hdata u hu).2.2.2.2.1 j hj hj3)
  · intro u hu j hj hj3
    rw [(hm.1 j hj hj3 u hu).1.1]
    exact widen ((hdata u hu).2.2.2.2.2.1 j hj hj3)
  · intro u hu
    have hr := widen (hdata u hu).2.2.2.2.2.2.1
    simpa only [neg_div,sub_neg_eq_add] using hr
  · intro u hu
    exact widen (hdata u hu).2.2.2.2.2.2.2.1
  · intro u hu
    have hh := (hdata u hu).2.2.2.2.2.2.2.2.1
    have hnonneg : 0 ≤ κ/2*|u|^(b0c n^2+2) := by positivity
    rw [abs_of_nonneg hnonneg] at hh
    calc
      _ ≤ C_H * (κ/2*|u|^(b0c n^2+2)*|u|^(2-b0alpha n)) := hh
      _ ≤ H * (κ/2*|u|^(b0c n^2+2)*|u|^(2-b0alpha n)) :=
        mul_le_mul_of_nonneg_right hCHle (mul_nonneg hnonneg
          (Real.rpow_nonneg (abs_nonneg u) _))
      _ = _ := by ring
  · intro u hu i hi
    exact widen ((hdata u hu).2.2.2.2.2.2.2.2.2.1 i hi)
  · intro u hu i hi
    by_cases hi0 : i = 0
    · subst i
      rw [hm.2.2 u hu]
      simpa only [Nat.cast_zero,zero_mul,Real.rpow_zero,mul_one] using
        ((hdata u hu).2.2.2.2.2.2.2.2.2.2.1.trans hCHle)
    · rw [(hm.2.1 i (by omega) hi u hu).1]
      exact widen ((hdata u hu).2.2.2.2.2.2.2.2.2.2.2.1 i (by omega) hi)
  · intro u hu
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,lo,hi,_⟩ := hdata u hu
    exact ⟨lower (Real.rpow_nonneg (abs_nonneg u) _) lo,hi.trans
      (mul_le_mul_of_nonneg_right hCHle (Real.rpow_nonneg (abs_nonneg u) _))⟩
  · intro u hu
    exact widen (hdata u hu).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro u hu j hj hj3
    exact widen ((hdata u hu).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj hj3)
  · intro u hu j hj hj3
    rw [(hm.1 j hj hj3 u hu).2.1]
    exact widen ((hdata u hu).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj hj3)
  · intro u hu
    exact (hm.1 3 (by omega) (by omega) u hu).1.2
  · intro u hu
    exact (hm.1 3 (by omega) (by omega) u hu).2.2
  · intro u hu
    exact (hm.2.1 4 (by omega) (by omega) u hu).2

end CriticalCollapse.B0ChainARecovery.Prio5
