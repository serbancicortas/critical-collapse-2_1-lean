module

public import CriticalCollapse.Proofs.Loc4Thm171.Iteration
public import CriticalCollapse.Proofs.Loc4Thm171.LimitPass
public import CriticalCollapse.Proofs.Loc4Thm171.RadiusConstants

@[expose] public section
namespace CriticalCollapse.Loc4Thm171
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4Inv163 Loc4D3
open _root_.CriticalCollapse.Inv Flat

/-- Graph node GG-THMR, contract v2 : at every admissible radius, every
classical centre-data solution equals the fixed point, which has the asserted
higher regularity, seminorm bounds, total norm bound, Lipschitz derivatives and
finite-scope dependence of the explicit constants. -/
theorem ggThmr {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ Mbar : ℝ} {F : ℝ → ℝ} {κ : ℕ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hF : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)))
    (hκmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ m + 1 → κ i ≤ κ j)
    (hκ : ∀ j, 2 ≤ j → j ≤ m + 1 → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    (hMbar : 4 * (1 + |Λ| + κ 2 ^ 2) ≤ Mbar) (hδm : δ ≤ radiusDeltaM Mbar κ m) :
    ∃ Sigma ∈ gtCt14Ball Λ t₀ δ F Mbar,
      (EqOn Sigma.1 (gtCt14Map Λ t₀ δ F Sigma).1 (deltaJ t₀ δ) ∧
        EqOn Sigma.2.1 (gtCt14Map Λ t₀ δ F Sigma).2.1 (deltaJ t₀ δ) ∧
        EqOn Sigma.2.2 (gtCt14Map Λ t₀ δ F Sigma).2.2 (deltaJ t₀ δ)) ∧
      (Sigma ∈ classUJ Λ F t₀ δ ∧
        ∀ X ∈ classUJ Λ F t₀ δ, EqOn X.1 Sigma.1 (deltaJ t₀ δ) ∧
          EqOn X.2.1 Sigma.2.1 (deltaJ t₀ δ) ∧ EqOn X.2.2 Sigma.2.2 (deltaJ t₀ δ)) ∧
      (ContDiffOn ℝ (m + 1 : ℕ) Sigma.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ m Sigma.2.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m Sigma.2.2 (deltaJ t₀ δ) ∧
        (∀ j, 3 ≤ j → j ≤ m → topTripleNorm j (deltaJ t₀ δ) Sigma ≤ radiusMSeq Mbar κ j) ∧
        fieldCkNorm (m + 1) (deltaJ t₀ δ) Sigma.1 + fieldCkNorm m (deltaJ t₀ δ) Sigma.2.1 +
          fieldCkNorm m (deltaJ t₀ δ) Sigma.2.2 ≤ 3 * radiusLSeq Mbar κ m) ∧
      ((∀ d : Fin (m + 1) → Fin 2, ∀ x ∈ deltaJ t₀ δ, ∀ y ∈ deltaJ t₀ δ,
        |fieldPartial (m + 1) (deltaJ t₀ δ) Sigma.1 x d - fieldPartial (m + 1) (deltaJ t₀ δ) Sigma.1 y d| ≤
          Real.sqrt 2 * radiusMSeq Mbar κ (m + 1) * ZClass.zDist x y) ∧
      (∀ d : Fin m → Fin 2, ∀ x ∈ deltaJ t₀ δ, ∀ y ∈ deltaJ t₀ δ,
        |fieldPartial m (deltaJ t₀ δ) Sigma.2.1 x d - fieldPartial m (deltaJ t₀ δ) Sigma.2.1 y d| ≤
          Real.sqrt 2 * radiusMSeq Mbar κ (m + 1) * ZClass.zDist x y) ∧
      (∀ d : Fin m → Fin 2, ∀ x ∈ deltaJ t₀ δ, ∀ y ∈ deltaJ t₀ δ,
        |fieldPartial m (deltaJ t₀ δ) Sigma.2.2 x d - fieldPartial m (deltaJ t₀ δ) Sigma.2.2 y d| ≤
          Real.sqrt 2 * radiusMSeq Mbar κ (m + 1) * ZClass.zDist x y)) ∧
      ((∀ M' κ', Mbar ≤ M' → (∀ j, 3 ≤ j → j ≤ m → κ j ≤ κ' j) →
        radiusExplicitUpTo M' κ' (m + 1) ≤ radiusExplicitUpTo Mbar κ (m + 1) ∧
          3 * radiusLSeq Mbar κ m ≤ 3 * radiusLSeq M' κ' m) ∧
        (∀ M', Mbar ≤ M' → (2 * M') ^ (-(1 / 2 : ℝ)) ≤ (2 * Mbar) ^ (-(1 / 2 : ℝ))) ∧
        (∀ κ', (∀ j, 3 ≤ j → j ≤ m → κ j = κ' j) →
          radiusLSeq Mbar κ m = radiusLSeq Mbar κ' m ∧ radiusDeltaM Mbar κ m = radiusDeltaM Mbar κ' m)) := by
  have hk0 : ∀ j, 2 ≤ j → j ≤ m + 1 → 0 ≤ κ j := fun j hj hjm =>
    (show (0 : ℝ) ≤ max 1 (flatIntervalCmNorm t₀ δ j F).toReal from (by positivity)).trans (hκ j hj hjm)
  change bigM Λ κ ≤ Mbar at hMbar
  have hM0 : 0 ≤ bigM Λ κ := by unfold bigM; positivity
  have hM4 : 4 ≤ bigM Λ κ := by unfold bigM; nlinarith [abs_nonneg Λ, sq_nonneg (κ 2)]
  have hMbar0 : 0 ≤ Mbar := hM0.trans hMbar
  have hMbarpos : 0 < Mbar := by linarith
  have hLm := radiusLSeq_mono hM0 hMbar
    (N := m) (fun j hj hjm => hk0 j (by omega) (by omega)) (fun _ _ _ => le_rfl)
  have hMj : ∀ j, 3 ≤ j → j ≤ m + 1 → MSeq Λ κ j ≤ radiusMSeq Mbar κ j := by
    intro j hj hjm
    unfold MSeq radiusMSeq
    apply radiusMStep_mono (hk0 j (by omega) hjm) le_rfl
      (by linarith [(loc4Inv_LSeq_bounds Λ κ).2 (j - 1)])
    rw [← radiusLSeq_eq]
    exact hLm (j - 1) (by omega)
  have hd : δ ≤ deltaM delta14 Λ κ m := by
    rw [← radiusDeltaM_eq]
    exact hδm.trans (radiusDeltaM_le hM4 hMbar (fun j hj hjm => hk0 j (by omega) (by omega)))
  obtain ⟨hmem, _, Sigma, hSigma, hlim, hfix⟩ := loc4Thm_convergence hm hΛ hδ hF hκmono hκ hd
  obtain ⟨hr, hw, hf, ht, hnorm, hlr, hlw, hlf⟩ := loc4Thm_limitBounds hm hΛ hδ hF hκ hd hmem hlim
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) := hF.of_le (by exact_mod_cast (by omega : 2 ≤ m + 1))
  have hk2 : fC2Norm t₀ δ F ≤ κ 2 := (le_max_right _ _).trans (hκ 2 le_rfl (by omega))
  have hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ bigM Λ κ := by
    have := fC2Norm_nonneg t₀ δ F
    unfold bigM
    nlinarith
  have h14 : δ ≤ delta14 (bigM Λ κ) :=
    hd.trans ((deltaUpTo_le delta14 Λ κ (m + 1)).1.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hmd := (ball_small_parameters (F := F) (Λ := Λ) (t₀ := t₀) hδ
    (delta14_properties hM4 h14).2.1 hM).2.2.2
  have hclass := gtCt14_fixedPoint_mem_classUJ hδ hF2 hSigma.1.1 hSigma.1.2.1 hSigma.1.2.2
    (gtCt14Ball_Rpos hδ hmd hSigma) hfix
  have hbarball : Sigma ∈ gtCt14Ball Λ t₀ δ F Mbar :=
    ⟨hSigma.1, hSigma.2.1,
      (fun p hp a b c => (hSigma.2.2.1 p hp a b c).trans hMbar),
      (fun p hp a b => (hSigma.2.2.2.1 p hp a b).trans hMbar), hSigma.2.2.2.2⟩
  refine ⟨Sigma, hbarball, hfix, ⟨hclass, fun X hX => gtCt14_uniqueness hδ hX hclass⟩,
    ⟨hr, hw, hf, fun j hj hjm => (ht j hj hjm).trans (hMj j hj (by omega)), ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, fun κ' he => radiusConstants_scope he⟩⟩
  · apply hnorm.trans
    rw [← radiusLSeq_eq]
    exact mul_le_mul_of_nonneg_left (hLm m le_rfl) (by norm_num)
  · intro d x hx y hy
    apply (hlr d x hx y hy).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hMj (m + 1) (by omega) le_rfl) (Real.sqrt_nonneg _))
      (ZClass.zDist_nonneg x y)
  · intro d x hx y hy
    apply (hlw d x hx y hy).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hMj (m + 1) (by omega) le_rfl) (Real.sqrt_nonneg _))
      (ZClass.zDist_nonneg x y)
  · intro d x hx y hy
    apply (hlf d x hx y hy).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hMj (m + 1) (by omega) le_rfl) (Real.sqrt_nonneg _))
      (ZClass.zDist_nonneg x y)
  · intro M' κ' hMM hκκ
    exact radiusConstants_mono hMbar0 hMM (fun j hj hjm => hk0 j (by omega) (by omega)) hκκ
  · intro M' hMM
    exact radiusSqrt_antitone hMbarpos hMM

/-- Graph node LOC4-THM, contract v3 : the consumed theorem is precisely the proved
GG-THMR radius form, with clauses (a), (b), (c), (D) stated directly. -/
theorem loc4Thm {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ Mbar : ℝ} {F : ℝ → ℝ} {κ : ℕ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hF : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)))
    (hκmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ m + 1 → κ i ≤ κ j)
    (hκ : ∀ j, 2 ≤ j → j ≤ m + 1 → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    (hMbar : 4 * (1 + |Λ| + κ 2 ^ 2) ≤ Mbar) (hδm : δ ≤ radiusDeltaM Mbar κ m) :
    ∃ Sigma ∈ gtCt14Ball Λ t₀ δ F Mbar,
      (EqOn Sigma.1 (gtCt14Map Λ t₀ δ F Sigma).1 (deltaJ t₀ δ) ∧
        EqOn Sigma.2.1 (gtCt14Map Λ t₀ δ F Sigma).2.1 (deltaJ t₀ δ) ∧
        EqOn Sigma.2.2 (gtCt14Map Λ t₀ δ F Sigma).2.2 (deltaJ t₀ δ)) ∧
      (Sigma ∈ classUJ Λ F t₀ δ ∧
        ∀ X ∈ classUJ Λ F t₀ δ, EqOn X.1 Sigma.1 (deltaJ t₀ δ) ∧
          EqOn X.2.1 Sigma.2.1 (deltaJ t₀ δ) ∧ EqOn X.2.2 Sigma.2.2 (deltaJ t₀ δ)) ∧
      (ContDiffOn ℝ (m + 1 : ℕ) Sigma.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ m Sigma.2.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m Sigma.2.2 (deltaJ t₀ δ) ∧
        (∀ j, 3 ≤ j → j ≤ m → topTripleNorm j (deltaJ t₀ δ) Sigma ≤ radiusMSeq Mbar κ j) ∧
        fieldCkNorm (m + 1) (deltaJ t₀ δ) Sigma.1 + fieldCkNorm m (deltaJ t₀ δ) Sigma.2.1 +
          fieldCkNorm m (deltaJ t₀ δ) Sigma.2.2 ≤ 3 * radiusLSeq Mbar κ m) ∧
      ((∀ d : Fin (m + 1) → Fin 2, ∀ x ∈ deltaJ t₀ δ, ∀ y ∈ deltaJ t₀ δ,
        |fieldPartial (m + 1) (deltaJ t₀ δ) Sigma.1 x d - fieldPartial (m + 1) (deltaJ t₀ δ) Sigma.1 y d| ≤
          Real.sqrt 2 * radiusMSeq Mbar κ (m + 1) * ZClass.zDist x y) ∧
      (∀ d : Fin m → Fin 2, ∀ x ∈ deltaJ t₀ δ, ∀ y ∈ deltaJ t₀ δ,
        |fieldPartial m (deltaJ t₀ δ) Sigma.2.1 x d - fieldPartial m (deltaJ t₀ δ) Sigma.2.1 y d| ≤
          Real.sqrt 2 * radiusMSeq Mbar κ (m + 1) * ZClass.zDist x y) ∧
      (∀ d : Fin m → Fin 2, ∀ x ∈ deltaJ t₀ δ, ∀ y ∈ deltaJ t₀ δ,
        |fieldPartial m (deltaJ t₀ δ) Sigma.2.2 x d - fieldPartial m (deltaJ t₀ δ) Sigma.2.2 y d| ≤
          Real.sqrt 2 * radiusMSeq Mbar κ (m + 1) * ZClass.zDist x y)) ∧
      ((∀ M' κ', Mbar ≤ M' → (∀ j, 3 ≤ j → j ≤ m → κ j ≤ κ' j) →
        radiusExplicitUpTo M' κ' (m + 1) ≤ radiusExplicitUpTo Mbar κ (m + 1) ∧
          3 * radiusLSeq Mbar κ m ≤ 3 * radiusLSeq M' κ' m) ∧
        (∀ M', Mbar ≤ M' → (2 * M') ^ (-(1 / 2 : ℝ)) ≤ (2 * Mbar) ^ (-(1 / 2 : ℝ))) ∧
        (∀ κ', (∀ j, 3 ≤ j → j ≤ m → κ j = κ' j) →
          radiusLSeq Mbar κ m = radiusLSeq Mbar κ' m ∧ radiusDeltaM Mbar κ m = radiusDeltaM Mbar κ' m)) :=
  ggThmr hm hΛ hδ hF hκmono hκ hMbar hδm

end CriticalCollapse.Loc4Thm171
