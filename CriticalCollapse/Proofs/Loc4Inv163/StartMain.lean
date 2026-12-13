module

public import CriticalCollapse.Proofs.Loc4Inv163.StartTop

@[expose] public section
namespace CriticalCollapse.Loc4Inv163
open Set Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4D3 Flat _root_.CriticalCollapse.Inv

/-- Graph node LOC4-INV (clause (ii)): `X⁽⁰⁾ ∈ C^{K+1} × C^K × C^K(Δ_J)`. -/
theorem X0_regular {t₀ δ : ℝ} (hδ : 0 < δ) {Λ : ℝ} {F : ℝ → ℝ} {K : ℕ} (hK : 3 ≤ K)
    (hF : ContDiffOn ℝ K F (Icc t₀ (t₀ + δ))) :
    ContDiffOn ℝ (K + 1 : ℕ) (X0 Λ F t₀ δ).1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ K (X0 Λ F t₀ δ).2.1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ K (X0 Λ F t₀ δ).2.2 (deltaJ t₀ δ) := by
  refine ⟨?_, ?_, (loc4A hδ hF).1⟩
  · have : ContDiff ℝ (K + 1 : ℕ) (fun p : ℝ × ℝ => p.1 + |Λ| * p.1 ^ 3 / 3) := by fun_prop
    exact this.contDiffOn
  · have hH := H0_contDiffOn (Λ := Λ) hδ (by omega) hF
    have hH' : ContDiffOn ℝ (K - 1 : ℕ) (H0 Λ F t₀ δ) (sideTriangle t₀ δ) := hH
    exact (loc4D hδ (m := K) (by omega) hH').1

/-- Graph node LOC4-INV (clause (iii)): `⟦X⁽⁰⁾⟧_j ≤ M_j` for `3 ≤ j ≤ K`. -/
theorem X0_top_le {t₀ δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Λ : ℝ} {F : ℝ → ℝ} {K : ℕ}
    (hF : ContDiffOn ℝ K F (Icc t₀ (t₀ + δ))) {κ : ℕ → ℝ}
    (hκ : ∀ j, 2 ≤ j → j ≤ K → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    (hmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ K → κ i ≤ κ j) {j : ℕ} (hj3 : 3 ≤ j) (hjK : j ≤ K) :
    topTripleNorm j (deltaJ t₀ δ) (X0 Λ F t₀ δ) ≤ MSeq Λ κ j := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
  have hr0 : fieldOrderNorm (n + 3 + 1) (deltaJ t₀ δ) (X0 Λ F t₀ δ).1 = 0 :=
    orderNorm_radius_zero hδ Λ (by omega)
  have hκj : 1 ≤ κ (n + 3) := (le_max_left _ _).trans (hκ (n + 3) (by omega) hjK)
  have hκj1 : 1 ≤ κ (n + 2) := (le_max_left _ _).trans (hκ (n + 2) (by omega) (by omega))
  have hκmono : κ (n + 2) ≤ κ (n + 3) := hmono (n + 2) (n + 3) (by omega) (by omega) hjK
  have hFj : ContDiffOn ℝ (n + 3 : ℕ) F (Icc t₀ (t₀ + δ)) :=
    hF.of_le (by exact_mod_cast hjK)
  -- the scalar component
  have hφ : fieldOrderNorm (n + 3) (deltaJ t₀ δ) (X0 Λ F t₀ δ).2.2 ≤ κ (n + 3) :=
    (loc4Tame_freeBound hδ hFj).trans ((semi_le_cm hδ hFj le_rfl).trans
      ((le_max_right _ _).trans (hκ (n + 3) (by omega) hjK)))
  -- the lapse component
  have hH := H0_contDiffOn (Λ := Λ) hδ (by omega : 1 ≤ K) hF
  have hH' : ContDiffOn ℝ (n + 3 - 1 : ℕ) (H0 Λ F t₀ δ) (sideTriangle t₀ δ) :=
    hH.of_le (by exact_mod_cast (by omega : n + 3 - 1 ≤ K - 1))
  have hω := (loc4D hδ (m := n + 3) (by omega) hH').2.2.2.2
  have hH1 := H0_orderNorm_le (Λ := Λ) hδ hF hκ (i := n + 1) (L := n + 2) (by omega)
    (by omega) (by omega) (by omega)
  have hH2 := H0_orderNorm_le (Λ := Λ) hδ hF hκ (i := n + 2) (L := n + 3) (by omega)
    (by omega) hjK (by omega)
  have e1 : n + 3 - 2 = n + 1 := by omega
  have e2 : n + 3 - 1 = n + 2 := by omega
  rw [e1, e2] at hω
  have hω' : fieldOrderNorm (n + 3) (deltaJ t₀ δ) (opD (H0 Λ F t₀ δ)) ≤
      (((n + 3) / 2 : ℕ) : ℝ) * fieldOrderNorm (n + 1) (deltaJ t₀ δ) (H0 Λ F t₀ δ) +
        δ / 2 * fieldOrderNorm (n + 2) (deltaJ t₀ δ) (H0 Λ F t₀ δ) := hω
  have hfl : (((n + 3) / 2 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) / 2 := Nat.cast_div_le
  have hpos1 : (0 : ℝ) ≤ 2 ^ (n + 1) * κ (n + 2) ^ 2 := by positivity
  have hsq : κ (n + 2) ^ 2 ≤ κ (n + 3) ^ 2 := by nlinarith
  have hc0 : (0 : ℝ) ≤ (cConst (n + 3) : ℝ) := cConst_nonneg _
  have hL0 : 0 ≤ LSeq Λ κ (n + 3 - 1) := by
    have := L2_le_LSeq Λ κ (n + 3 - 1)
    have h4 : 0 ≤ bigM Λ κ := by unfold bigM; positivity
    linarith
  have hLp : 0 ≤ (cConst (n + 3) : ℝ) * LSeq Λ κ (n + 3 - 1) ^ (n + 3 + 2) := by positivity
  have hsq3 : (0 : ℝ) ≤ κ (n + 3) ^ 2 := by positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hmain : ((((n + 3) / 2 : ℕ) : ℝ) * (2 ^ (n + 1) * κ (n + 2) ^ 2) +
      δ / 2 * (2 ^ (n + 2) * κ (n + 3) ^ 2)) ≤ ((n + 3 : ℕ) + 2 : ℝ) * 2 ^ n * κ (n + 3) ^ 2 := by
    have a1 : (((n + 3) / 2 : ℕ) : ℝ) * (2 ^ (n + 1) * κ (n + 2) ^ 2) ≤
        ((n + 3 : ℕ) : ℝ) / 2 * (2 ^ (n + 1) * κ (n + 3) ^ 2) := by
      apply mul_le_mul hfl _ hpos1 (by positivity)
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have a2 : δ / 2 * (2 ^ (n + 2) * κ (n + 3) ^ 2) ≤ 2 ^ (n + 1) * κ (n + 3) ^ 2 := by
      have : (2 : ℝ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
      rw [this]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (n + 1)) hsq3]
    have a3 : ((n + 3 : ℕ) : ℝ) / 2 * (2 ^ (n + 1) * κ (n + 3) ^ 2) +
        2 ^ (n + 1) * κ (n + 3) ^ 2 = ((n + 3 : ℕ) + 2 : ℝ) * 2 ^ n * κ (n + 3) ^ 2 := by
      push_cast; ring
    linarith
  have hfin : topTripleNorm (n + 3) (deltaJ t₀ δ) (X0 Λ F t₀ δ) ≤
      κ (n + 3) + (((n + 3) / 2 : ℕ) : ℝ) * (2 ^ (n + 1) * κ (n + 2) ^ 2) +
        δ / 2 * (2 ^ (n + 2) * κ (n + 3) ^ 2) := by
    unfold topTripleNorm
    rw [hr0]
    have : (((n + 3) / 2 : ℕ) : ℝ) * fieldOrderNorm (n + 1) (deltaJ t₀ δ) (H0 Λ F t₀ δ) ≤
        (((n + 3) / 2 : ℕ) : ℝ) * (2 ^ (n + 1) * κ (n + 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hH1 (by positivity)
    have h' : δ / 2 * fieldOrderNorm (n + 2) (deltaJ t₀ δ) (H0 Λ F t₀ δ) ≤
        δ / 2 * (2 ^ (n + 2) * κ (n + 3) ^ 2) :=
      mul_le_mul_of_nonneg_left hH2 (by positivity)
    have hX0 : fieldOrderNorm (n + 3) (deltaJ t₀ δ) (X0 Λ F t₀ δ).2.1 =
        fieldOrderNorm (n + 3) (deltaJ t₀ δ) (opD (H0 Λ F t₀ δ)) := rfl
    have hX0' : fieldOrderNorm (n + 3) (deltaJ t₀ δ) (X0 Λ F t₀ δ).2.2 =
        fieldOrderNorm (n + 3) (deltaJ t₀ δ) (opA F) := rfl
    rw [hX0, hX0']
    linarith
  unfold MSeq MStep
  have : (2 : ℝ) ^ (n + 3 - 3) = 2 ^ n := by simp
  rw [this]
  push_cast at hmain hLp ⊢
  nlinarith

end CriticalCollapse.Loc4Inv163
