module

public import CriticalCollapse.Proofs.C3Ab3Full.FieldBridge
public import CriticalCollapse.Proofs.Inv1.CTXInv1

@[expose] public section

namespace CriticalCollapse.C3Ab3Full

open Set Flat CriticalCollapse.Inv ZClass

/--, with the max convention of L.62: the C^(k,beta)
norm on a translated interval, reusing the landed interval C^k and Hölder
seminorms. It is used only under finite C^k and Hölder hypotheses. -/
noncomputable def intervalHolderNorm (k : ℕ) (β t₀ δ : ℝ) (F : ℝ → ℝ) : ℝ :=
  (flatIntervalCmNorm t₀ δ k F).toReal +
    (holderSemi1 β (Icc t₀ (t₀ + δ))
      (iteratedDerivWithin k F (Icc t₀ (t₀ + δ)))).toReal

/-- Graph node C3-W1: the landed
multilinear field C^k norm of A[F] has bound one, including the boundary. -/
theorem c3W1_cNorm {t₀ δ : ℝ} (hδ : 0 < δ) {k : ℕ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ k F (Icc t₀ (t₀ + δ))) :
    BddAbove (fieldCkSet k (triangle t₀ δ) (fun p => flatA F p.2 p.1)) ∧
    fieldCkNorm k (triangle t₀ δ) (fun p => flatA F p.2 p.1) ≤
      (flatIntervalCmNorm t₀ δ k F).toReal := by
  have hfin : flatIntervalCmNorm t₀ δ k F ≠ ⊤ := by
    unfold flatIntervalCmNorm
    apply iSup_ne_top
    intro j
    exact flACm3_intervalOrderSemi_ne_top j.1 hδ
      (hF.of_le (by exact_mod_cast (show j.1 ≤ k by omega)))
  have hsource (n : ℕ) (hn : n ≤ k) (x : ℝ) (hx : x ∈ Icc t₀ (t₀ + δ)) :
      |iteratedDerivWithin n F (Icc t₀ (t₀ + δ)) x| ≤
        (flatIntervalCmNorm t₀ δ k F).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hfin).1
    have hx' : ENNReal.ofReal |iteratedDerivWithin n F (Icc t₀ (t₀ + δ)) x| ≤
        flatIntervalOrderSemi t₀ δ n F :=
      le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    exact hx'.trans (le_iSup_of_le (⟨n, by omega⟩ : Fin (k + 1)) le_rfl)
  have hb : ∀ r ∈ fieldCkSet k (triangle t₀ δ) (fun p => flatA F p.2 p.1),
      r ≤ (flatIntervalCmNorm t₀ δ k F).toReal := by
    rintro r ⟨n, hn, d, p, hp, rfl⟩
    change |fieldPartial n (flatTriangle t₀ δ) (fun p => flatA F p.2 p.1) p d| ≤ _
    rw [fieldPartial_flatA hδ hF n hn d p hp]
    exact flACm3_weighted_average_bound (hsource n hn) ((fieldWord d).count true) p hp
  exact ⟨⟨_, hb⟩, Real.sSup_le hb ENNReal.toReal_nonneg⟩

/-- Graph node C3-W1: the exact weighted estimate for
each order k ≤ 3 follows from LOC4-A and the landed endpoint estimate. -/
theorem c3W1_semi {α t₀ δ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hδ : 0 < δ)
    {k : ℕ} (hk : k ≤ 3) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ k F (Icc t₀ (t₀ + δ)))
    (hH : holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ))
      (iteratedDerivWithin k F (Icc t₀ (t₀ + δ))) < ⊤) :
    BddAbove (fieldHolderSet k (α - 1 / 2) (triangle t₀ δ)
      (fun p => flatA F p.2 p.1)) ∧
    BddAbove (fieldWeightedSet k α (triangle t₀ δ) (fun p => flatA F p.2 p.1)) ∧
    fieldCombinedSemi k (α - 1 / 2) α (triangle t₀ δ) (fun p => flatA F p.2 p.1) ≤
      (20 + 9 / (1 - α)) * (holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ))
        (iteratedDerivWithin k F (Icc t₀ (t₀ + δ)))).toReal := by
  have hCA : 0 ≤ 20 + 9 / (1 - α) := by
    have : 0 < 1 - α := by linarith [hα.2]
    positivity
  apply fieldSemis_bound (mul_nonneg hCA ENNReal.toReal_nonneg)
  intro d
  have he : EqOn
      (fun p => fieldPartial k (triangle t₀ δ) (fun q => flatA F q.2 q.1) p d)
      (arcsineAvg ((fieldWord d).count true)
        (iteratedDerivWithin k F (Icc t₀ (t₀ + δ)))) (triangle t₀ δ) :=
    fun p hp => fieldPartial_flatA hδ hF k le_rfl d p hp
  rw [zSemi_congr he]
  have ha : (fieldWord d).count true ≤ 3 := by
    calc
      (fieldWord d).count true ≤ (fieldWord d).length := List.count_le_length
      _ = k := by simp [fieldWord]
      _ ≤ 3 := hk
  have hg : ContinuousOn (iteratedDerivWithin k F (Icc t₀ (t₀ + δ)))
      (Icc t₀ (t₀ + δ)) :=
    hF.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by linarith))
  have h := (c3xEnd_arcsine t₀ δ α hδ hα.1 hα.2 ((fieldWord d).count true) ha
    (iteratedDerivWithin k F (Icc t₀ (t₀ + δ))) hg hH).2.2.2
  rwa [ENNReal.ofReal_mul hCA, ENNReal.ofReal_toReal hH.ne]

/-- Graph node C3-W1: the full norm inequality at
orders one, two, and three, with the exact source constant C_A. -/
theorem c3W1_norm {α t₀ δ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hδ : 0 < δ)
    {k : ℕ} (hk : k ≤ 3) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ k F (Icc t₀ (t₀ + δ)))
    (hH : holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ))
      (iteratedDerivWithin k F (Icc t₀ (t₀ + δ))) < ⊤) :
    fieldCkNorm k (triangle t₀ δ) (fun p => flatA F p.2 p.1) +
      fieldCombinedSemi k (α - 1 / 2) α (triangle t₀ δ) (fun p => flatA F p.2 p.1) ≤
        (20 + 9 / (1 - α)) * intervalHolderNorm k (α - 1 / 2) t₀ δ F := by
  have h1 := (c3W1_cNorm hδ hF).2
  have h2 := (c3W1_semi hα hδ hk hF hH).2.2
  have hCA : 1 ≤ 20 + 9 / (1 - α) := by
    have : 0 < 9 / (1 - α) := div_pos (by norm_num) (by linarith [hα.2])
    linarith
  unfold intervalHolderNorm
  nlinarith [ENNReal.toReal_nonneg (a := flatIntervalCmNorm t₀ δ k F)]

/-- Graph node C3-W1: the owner theorem at third order,
with membership in the landed weighted field class, the constant-one C³
estimate, the exact C_A weighted estimate, and the full X³ norm inequality. -/
theorem c3W1 {α t₀ δ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hδ : 0 < δ)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hH : holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀ + δ))) < ⊤) :
    MemX3Alpha α t₀ δ (fun p => flatA F p.2 p.1) ∧
    fieldCkNorm 3 (triangle t₀ δ) (fun p => flatA F p.2 p.1) ≤
      (flatIntervalCmNorm t₀ δ 3 F).toReal ∧
    fieldCombinedSemi 3 (α - 1 / 2) α (triangle t₀ δ) (fun p => flatA F p.2 p.1) ≤
      (20 + 9 / (1 - α)) * (holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ))
        (iteratedDerivWithin 3 F (Icc t₀ (t₀ + δ)))).toReal ∧
    x3AlphaNorm α t₀ δ (fun p => flatA F p.2 p.1) ≤
      (20 + 9 / (1 - α)) * intervalHolderNorm 3 (α - 1 / 2) t₀ δ F := by
  obtain ⟨hB, hN⟩ := c3W1_cNorm hδ hF
  obtain ⟨hHB, hWB, hS⟩ := c3W1_semi hα hδ (by norm_num) hF hH
  exact ⟨⟨hα.1, hα.2, hδ, flACm3_contDiffOn hδ hF, hB, hHB, hWB⟩,
    hN, hS, c3W1_norm hα hδ (by norm_num) hF hH⟩

/-- Graph node C3-W1: the order-two clause on every translated
interval, including C² regularity, finite weighted seminorms, and the full norm bound. -/
theorem c3W1_two {α t₀ δ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hδ : 0 < δ)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hH : holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ))
      (iteratedDerivWithin 2 F (Icc t₀ (t₀ + δ))) < ⊤) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => flatA F p.2 p.1) (triangle t₀ δ) ∧
    BddAbove (fieldCkSet 2 (triangle t₀ δ) (fun p => flatA F p.2 p.1)) ∧
    BddAbove (fieldHolderSet 2 (α - 1 / 2) (triangle t₀ δ)
      (fun p => flatA F p.2 p.1)) ∧
    BddAbove (fieldWeightedSet 2 α (triangle t₀ δ) (fun p => flatA F p.2 p.1)) ∧
    fieldCkNorm 2 (triangle t₀ δ) (fun p => flatA F p.2 p.1) ≤
      (flatIntervalCmNorm t₀ δ 2 F).toReal ∧
    fieldCombinedSemi 2 (α - 1 / 2) α (triangle t₀ δ) (fun p => flatA F p.2 p.1) ≤
      (20 + 9 / (1 - α)) * (holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ))
        (iteratedDerivWithin 2 F (Icc t₀ (t₀ + δ)))).toReal ∧
    fieldCkNorm 2 (triangle t₀ δ) (fun p => flatA F p.2 p.1) +
      fieldCombinedSemi 2 (α - 1 / 2) α (triangle t₀ δ) (fun p => flatA F p.2 p.1) ≤
        (20 + 9 / (1 - α)) * intervalHolderNorm 2 (α - 1 / 2) t₀ δ F := by
  obtain ⟨hB, hN⟩ := c3W1_cNorm hδ hF
  obtain ⟨hHB, hWB, hS⟩ := c3W1_semi hα hδ (by norm_num) hF hH
  exact ⟨flACm3_contDiffOn hδ hF, hB, hHB, hWB, hN, hS,
    c3W1_norm hα hδ (by norm_num) hF hH⟩

/-- Graph node C3-W1: the order-one clause on every translated
interval, including C¹ regularity, finite weighted seminorms, and the full norm bound. -/
theorem c3W1_one {α t₀ δ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hδ : 0 < δ)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Icc t₀ (t₀ + δ)))
    (hH : holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ))
      (iteratedDerivWithin 1 F (Icc t₀ (t₀ + δ))) < ⊤) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => flatA F p.2 p.1) (triangle t₀ δ) ∧
    BddAbove (fieldCkSet 1 (triangle t₀ δ) (fun p => flatA F p.2 p.1)) ∧
    BddAbove (fieldHolderSet 1 (α - 1 / 2) (triangle t₀ δ)
      (fun p => flatA F p.2 p.1)) ∧
    BddAbove (fieldWeightedSet 1 α (triangle t₀ δ) (fun p => flatA F p.2 p.1)) ∧
    fieldCkNorm 1 (triangle t₀ δ) (fun p => flatA F p.2 p.1) ≤
      (flatIntervalCmNorm t₀ δ 1 F).toReal ∧
    fieldCombinedSemi 1 (α - 1 / 2) α (triangle t₀ δ) (fun p => flatA F p.2 p.1) ≤
      (20 + 9 / (1 - α)) * (holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ))
        (iteratedDerivWithin 1 F (Icc t₀ (t₀ + δ)))).toReal ∧
    fieldCkNorm 1 (triangle t₀ δ) (fun p => flatA F p.2 p.1) +
      fieldCombinedSemi 1 (α - 1 / 2) α (triangle t₀ δ) (fun p => flatA F p.2 p.1) ≤
        (20 + 9 / (1 - α)) * intervalHolderNorm 1 (α - 1 / 2) t₀ δ F := by
  obtain ⟨hB, hN⟩ := c3W1_cNorm hδ hF
  obtain ⟨hHB, hWB, hS⟩ := c3W1_semi hα hδ (by norm_num) hF hH
  exact ⟨flACm3_contDiffOn hδ hF, hB, hHB, hWB, hN, hS,
    c3W1_norm hα hδ (by norm_num) hF hH⟩

/-- Graph node C3-W1 (GT-CT-W1): at order two on the
untranslated triangle, A[F] belongs to the landed X_alpha carrier. -/
theorem c3W1_two_mem {α δ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hδ : 0 < δ)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (Icc 0 (0 + δ)))
    (hH : holderSemi1 (α - 1 / 2) (Icc 0 (0 + δ))
      (iteratedDerivWithin 2 F (Icc 0 (0 + δ))) < ⊤) :
    MemXAlpha α δ (fun p => flatA F p.2 p.1) := by
  obtain ⟨hC, hB, hHB, hWB, -⟩ := c3W1_two hα hδ hF hH
  exact ⟨hα.1, hα.2, hδ, hC, hB, hHB, hWB⟩

/-- Graph node C3-W1: at order one on every translated
triangle, A[F] belongs to the landed X¹_alpha carrier. -/
theorem c3W1_one_mem {α t₀ δ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hδ : 0 < δ)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Icc t₀ (t₀ + δ)))
    (hH : holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ))
      (iteratedDerivWithin 1 F (Icc t₀ (t₀ + δ))) < ⊤) :
    MemX1Alpha α t₀ δ (fun p => flatA F p.2 p.1) := by
  obtain ⟨hC, hB, hHB, hWB, -⟩ := c3W1_one hα hδ hF hH
  exact ⟨hα.1, hα.2, hδ, hC, hB, hHB, hWB⟩

end CriticalCollapse.C3Ab3Full
