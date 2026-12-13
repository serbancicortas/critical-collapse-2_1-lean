module

public import CriticalCollapse.Proofs.Loc4Inv163.Bridge
public import CriticalCollapse.Proofs.Loc4Tame157.Constants

@[expose] public section
namespace CriticalCollapse.Loc4Inv163
open Set Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4D3 Flat _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node LOC4-INV: the `(2M)^{-1/2}` cutoff is the reciprocal square root. -/
theorem rpow_neg_half_eq {M : ℝ} (hM : 0 ≤ M) :
    (2 * M) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * M))⁻¹ := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith)]

/-- Graph node LOC4-INV: the cutoff `min(δ^(2), δ_3..δ_K)` dominates
each member of its list. -/
theorem deltaUpTo_le (δ₁₄ : ℝ → ℝ) (Λ : ℝ) (κ : ℕ → ℝ) (K : ℕ) :
    deltaUpTo δ₁₄ Λ κ K ≤ delta2 δ₁₄ Λ κ ∧
      ∀ j, 3 ≤ j → j ≤ K → deltaUpTo δ₁₄ Λ κ K ≤ deltaSeq Λ κ j := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    rcases K with _ | _ | _ | n
    · exact ⟨le_rfl, fun j h1 h2 => by omega⟩
    · exact ⟨le_rfl, fun j h1 h2 => by omega⟩
    · exact ⟨le_rfl, fun j h1 h2 => by omega⟩
    · obtain ⟨ih1, ih2⟩ := ih (n + 2) (by omega)
      refine ⟨(min_le_left _ _).trans ih1, fun j hj1 hj2 => ?_⟩
      by_cases hj : j = n + 3
      · subst hj; exact min_le_right _ _
      · exact (min_le_left _ _).trans (ih2 j hj1 (by omega))

/-- Graph node LOC4-INV: `M_j ≤ L_j` for `j ≥ 3`. -/
theorem MSeq_le_LSeq (Λ : ℝ) (κ : ℕ → ℝ) {j : ℕ} (hj : 3 ≤ j) : MSeq Λ κ j ≤ LSeq Λ κ j := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
  simp only [MSeq, LSeq, show n + 3 - 1 = n + 2 by omega]
  exact le_max_right _ _

/-- Graph node LOC4-INV: `L₂ = 𝐌 + 1 ≤ L_j`. -/
theorem L2_le_LSeq (Λ : ℝ) (κ : ℕ → ℝ) (j : ℕ) : bigM Λ κ + 1 ≤ LSeq Λ κ j := by
  have h := (loc4Inv_LSeq_bounds Λ κ).1 (Nat.zero_le j)
  exact h

/-- `|F|_i ≤ ‖F‖_{C^j(J)}` as real numbers (`i ≤ j`), for `F ∈ C^j(J)`. -/
theorem semi_le_cm {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ} {j : ℕ}
    (hF : ContDiffOn ℝ j F (Icc t₀ (t₀ + δ))) {i : ℕ} (hi : i ≤ j) :
    (flatIntervalOrderSemi t₀ δ i F).toReal ≤ (flatIntervalCmNorm t₀ δ j F).toReal := by
  have hfin : flatIntervalCmNorm t₀ δ j F ≠ ⊤ := by
    unfold flatIntervalCmNorm
    have h : ∀ k : Fin (j + 1), flatIntervalOrderSemi t₀ δ k.1 F ≠ ⊤ := fun k =>
      flACm3_intervalOrderSemi_ne_top k.1 hδ (hF.of_le (by exact_mod_cast (by omega : k.1 ≤ j)))
    refine ne_top_of_le_ne_top (b := ∑ k : Fin (j + 1), flatIntervalOrderSemi t₀ δ k.1 F) ?_ ?_
    · exact ENNReal.sum_ne_top.2 (fun k _ => h k)
    · exact iSup_le fun k => Finset.single_le_sum
        (f := fun k : Fin (j + 1) => flatIntervalOrderSemi t₀ δ k.1 F) (fun _ _ => zero_le)
        (Finset.mem_univ k)
  exact ENNReal.toReal_mono hfin (le_iSup_of_le (⟨i, by omega⟩ : Fin (j + 1)) le_rfl)

/-- Graph node LOC4-INV: `Φ` maps the high-order ball into itself.
The data hypotheses are those of the constants node: `κ_j ≥ max(1, ‖F‖_{C^j(J)})`, `κ`
non-decreasing, and `δ ≤ min(δ^(2), δ_3..δ_K)`. -/
theorem loc4Inv_invariance {K : ℕ} (hK : 3 ≤ K) {Λ t₀ δ : ℝ} {F : ℝ → ℝ} {κ : ℕ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hF : ContDiffOn ℝ K F (Icc t₀ (t₀ + δ)))
    (hκ : ∀ j, 2 ≤ j → j ≤ K → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    (hδK : δ ≤ deltaUpTo GtCt14.delta14 Λ κ K) {X : Triple}
    (hX : X ∈ highOrderBall Λ t₀ δ κ F K) :
    gtCt14Map Λ t₀ δ F X ∈ highOrderBall Λ t₀ δ κ F K := by
  obtain ⟨hXb, hr, hω, hφ, htop⟩ := hX
  set M := bigM Λ κ with hMdef
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) := hF.of_le (by exact_mod_cast (by omega : 2 ≤ K))
  have hκ2 : fC2Norm t₀ δ F ≤ κ 2 := (le_max_right _ _).trans (hκ 2 le_rfl (by omega))
  have hκ21 : 1 ≤ κ 2 := (le_max_left _ _).trans (hκ 2 le_rfl (by omega))
  have hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M := by
    have := fC2Norm_nonneg t₀ δ F
    simp only [hMdef, bigM]
    nlinarith
  have hM4 : 4 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  have hd2 := (deltaUpTo_le GtCt14.delta14 Λ κ K).1
  have hδ2 : δ ≤ delta2 GtCt14.delta14 Λ κ := hδK.trans hd2
  unfold delta2 at hδ2
  have hδ1 : δ ≤ min 1 (Real.sqrt (2 * M))⁻¹ := by
    refine le_min (hδ2.trans (min_le_left _ _)) ?_
    have := hδ2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [rpow_neg_half_eq (by linarith)] at this
  have h14 : δ ≤ GtCt14.delta14 M := hδ2.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨-, hδM, hδS, -⟩ := delta14_properties hM4 h14
  obtain ⟨-, -, -, hMδ⟩ := ball_small_parameters (F := F) (Λ := Λ) (t₀ := t₀) hδ hδM hM
  have hball : gtCt14Map Λ t₀ δ F X ∈ gtCt14Ball Λ t₀ δ F M :=
    ⟨(gtCt14Map_ballGamma hδ hF2 hMδ hXb).1, (gtCt14Map_ballGamma hδ hF2 hMδ hXb).2,
      gtCt14Map_invariant hδ hδM hδS hF2 hM hXb⟩
  have hreg := loc4Tame_regular hΛ hF2 hM hδ1 hK hXb hr hω hφ
  have hlow := lowOrder_of_ball hδ hΛ hF2 hM hδ1 hXb
  refine ⟨hball, hreg.1, hreg.2.1, hreg.2.2, fun j hj3 hjK => ?_⟩
  have hjr : ContDiffOn ℝ (j + 1 : ℕ) X.1 (deltaJ t₀ δ) :=
    hr.of_le (by exact_mod_cast (by omega : j + 1 ≤ K + 1))
  have hjω : ContDiffOn ℝ j X.2.1 (deltaJ t₀ δ) := hω.of_le (by exact_mod_cast hjK)
  have hjφ : ContDiffOn ℝ j X.2.2 (deltaJ t₀ δ) := hφ.of_le (by exact_mod_cast hjK)
  set L := LSeq Λ κ (j - 1) with hLdef
  have hLM : M + 1 ≤ L := L2_le_LSeq Λ κ (j - 1)
  have hL0 : 0 < L := by linarith
  have hlowerL : lowerTripleNorm (j - 1) (deltaJ t₀ δ) X ≤ L := by
    refine lowerNorm_le hδ (n := j - 1) (by
      have : j - 1 + 1 = j := by omega
      rw [this]; exact hjr.of_le (by exact_mod_cast Nat.le_succ j)) (hjω.of_le (by exact_mod_cast Nat.sub_le j 1))
      (hjφ.of_le (by exact_mod_cast Nat.sub_le j 1)) (by linarith)
      (fun i hi => (hlow.1 i hi).trans hLM) (fun i hi => (hlow.2.1 i hi).trans hLM)
      (fun i hi => (hlow.2.2 i hi).trans hLM) ?_
    intro i hi3 hij
    refine (htop i hi3 (by omega)).trans ((MSeq_le_LSeq Λ κ hi3).trans ?_)
    exact (loc4Inv_LSeq_bounds Λ κ).1 (by omega)
  have hκj : (flatIntervalOrderSemi t₀ δ j F).toReal ≤ κ j :=
    (semi_le_cm hδ (hF.of_le (by exact_mod_cast hjK)) le_rfl).trans
      ((le_max_right _ _).trans (hκ j (by omega) hjK))
  have ht := (loc4Tame (m := j) hj3 hΛ hF2 hM hδ1 hκj hLM hXb hjr hjω hjφ hlowerL).2
  have hδj : δ ≤ 1 / (2 * (bConst j : ℝ) * L) :=
    hδK.trans ((deltaUpTo_le GtCt14.delta14 Λ κ K).2 j hj3 hjK)
  exact ht.trans (loc4Inv_absorb hL0 hδj (topTripleNorm_nonneg _ _ _) (htop j hj3 hjK))

end CriticalCollapse.Loc4Inv163
