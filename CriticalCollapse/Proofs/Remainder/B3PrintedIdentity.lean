module

public import CriticalCollapse.Proofs.Remainder.BondiBounds

@[expose] public section

namespace CriticalCollapse.Remainder

open Set P66ExtA

set_option autoImplicit false

/-- Proposition 6.6 L.2809–2814. The preceding printed C3 double-null
bounds supply the closed Bondi estimates with a constant chosen before
the cone and the natural width. The radius lower bound follows from
the radius asymptotic after shrinking the initial-cone threshold. -/
theorem extB3_from_printed_size_with_identity {Λ C : ℝ} (hΛ : Λ ≤ 0) (hC : 0 < C) :
    ∃ U K : ℝ, 0 < U ∧ 0 < K ∧ ∀ (a b W q : ℝ),
    |a| ≤ U → a < b → b < 0 → 0 < W → 0 ≤ q →
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (exteriorRectangle a b W) Ω r φ →
    (∀ p ∈ exteriorRectangle a b W,
      |r p + p.1/2| ≤ C * |p.1| ^ (q+2) ∧
      |partialU (exteriorRectangle a b W) r p + 1/2| ≤ C * |p.1| ^ (q+1) ∧
      C⁻¹ * |p.1| ^ (q+2) ≤ partialV (exteriorRectangle a b W) r p ∧
      partialV (exteriorRectangle a b W) r p ≤ C * |p.1| ^ (q+2) ∧
      (∀ i ≤ 4, |((partialV (exteriorRectangle a b W))^[i] r) p| ≤
        C * |p.1| ^ ((i : ℝ)*(q+1)+1)) ∧
      C⁻¹ * |p.1| ^ q ≤ Ω p ∧ Ω p ≤ C * |p.1| ^ q ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV (exteriorRectangle a b W))^[j] (fun p => Real.log (Ω p))) p| ≤
          C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV (exteriorRectangle a b W))^[j] φ) p| ≤
          C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
      |partialU (exteriorRectangle a b W) φ p| ≤ C * |p.1| ^ (-1 : ℝ)) →
    let Q := exteriorRectangle a b W
    let I := Icc (0 : ℝ) W
    ∀ u ∈ Icc a b,
      let R := fun v => r (u,v)
      let J := Icc (R 0) (R W)
      let V := Function.invFunOn R I
      let γ := fun ρ => Gt36.bondiGamma Q Ω r (u,V ρ)
      let g := fun ρ => Gt36.bondiGammabar Q r (u,V ρ)
      let Φ := fun ρ => φ (u,V ρ)
      let N := fun ρ => partialU Q φ (u,V ρ)
      ContDiffOn ℝ 3 γ J ∧ ContDiffOn ℝ 3 g J ∧
      ContDiffOn ℝ 3 Φ J ∧ ContDiffOn ℝ 3 N J ∧
      ∀ v ∈ I,
        K⁻¹/|u|^2 ≤ γ (R v) ∧ γ (R v) ≤ K/|u|^2 ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j γ J (R v)| ≤ K/|u|^(j+2)) ∧
        |g (R v)| ≤ K ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j g J (R v)| ≤ K/|u|^j) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j Φ J (R v)| ≤ K/|u|^j) ∧
        |N (R v)| ≤ K/|u| ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j N J (R v)| ≤ K/|u|^(j+1)) ∧
        derivWithin N J (R v) =
          (g (R v)*derivWithin Φ J (R v)/2-N (R v))/(2*R v) := by
  let U := min 1 (4*C)⁻¹
  let D := max 4 (C+1)
  have hD : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hCD : C ≤ D := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  have hDC : D⁻¹ ≤ C⁻¹ := inv_anti₀ hC hCD
  obtain ⟨K,hK,H⟩ := bondiC3_from_size hD hΛ
  refine ⟨U,K,lt_min one_pos (by positivity),hK,?_⟩
  intro a b W q ha hab hb hW hq Ω r φ hSol rows
  apply H a b W q hab hb hW Ω r φ
  refine ⟨hSol,?_⟩
  intro p hp
  have hp0 : p.1 < 0 := hp.1.2.trans_lt hb
  have hAbs : |p.1| ≤ |a| := by
    rw [abs_of_neg hp0,abs_of_neg (hab.trans hb)]
    exact neg_le_neg hp.1.1
  have hA : 0 < |p.1| := abs_pos.mpr hp0.ne
  have h1 : |p.1| ≤ 1 := (hAbs.trans ha).trans (min_le_left _ _)
  have hSmall : C*|p.1| ≤ 1/4 := by
    calc
      _ ≤ C*(4*C)⁻¹ := mul_le_mul_of_nonneg_left
        ((hAbs.trans ha).trans (min_le_right _ _)) hC.le
      _ = _ := by field_simp [hC.ne']
  have hPow : |p.1|^(q+1) ≤ |p.1| := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hA h1 (show 1 ≤ q+1 by linarith)
  have hB := (mul_le_mul_of_nonneg_left hPow hC.le).trans hSmall
  obtain ⟨hRad,hUr,hVLo,hVHi,hRJets,hOLo,hOHi,_,hPJets,hUp⟩ := rows p hp
  have hR : |r p - |p.1|/2| ≤ |p.1|/4 := by
    rw [abs_of_neg hp0]
    rw [show r p - -p.1/2 = r p+p.1/2 by ring]
    calc
      _ ≤ C*|p.1|^(q+2) := hRad
      _ = (C*|p.1|^(q+1))*|p.1| := by
        rw [show q+2 = q+1+1 by ring,Real.rpow_add hA,Real.rpow_one]
        ring
      _ ≤ -p.1/4 := by
        simpa only [abs_of_neg hp0,div_eq_mul_inv,one_mul,mul_comm] using
          mul_le_mul_of_nonneg_right hB hA.le
  have hRadLo : |p.1|/4 ≤ r p := by linarith only [(abs_le.mp hR).1]
  have hRadHi : r p ≤ |p.1| := by linarith only [(abs_le.mp hR).2,hA]
  have hUrb : |partialU (exteriorRectangle a b W) r p| ≤ D := by
    obtain ⟨hLo,hHi⟩ := abs_le.mp hUr
    refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [hLo,hHi,hB,le_max_left 4 (C+1)]
  refine ⟨?_,?_,?_,?_,?_,?_,hUrb,?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_left hA.le (by norm_num) (le_max_left _ _)).trans hRadLo
  · rw [abs_of_nonneg (show 0 ≤ r p by linarith only [hA,hRadLo])]
    exact hRadHi.trans (le_mul_of_one_le_left hA.le hD)
  · rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right hDC (by positivity)).trans hVLo
  · exact hVHi.trans (mul_le_mul_of_nonneg_right hCD (by positivity))
  · rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right hDC (by positivity)).trans hOLo
  · exact hOHi.trans (mul_le_mul_of_nonneg_right hCD (by positivity))
  · rw [div_eq_mul_inv,← Real.rpow_neg_one]
    exact hUp.trans (mul_le_mul_of_nonneg_right hCD (by positivity))
  · intro j hj
    exact (hPJets j hj).trans (mul_le_mul_of_nonneg_right hCD (by positivity))
  · intro j hj
    exact (hRJets j (hj.2.trans (by decide))).trans
      (mul_le_mul_of_nonneg_right hCD (by positivity))

end CriticalCollapse.Remainder
