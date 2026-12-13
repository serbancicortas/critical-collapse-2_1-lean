module

public import CriticalCollapse.Proofs.BnChainE.BulkJetSystem

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set

/-- The source l1 norm on the three components X=(r,omega,phi),
. Nested l1 products give the exact
sum of the three absolute values. -/
abbrev BndL1Field := WithLp 1 (ℝ × WithLp 1 (ℝ × ℝ))

/-- The source l1 norm on U or V, each consisting of two
three-component derivatives,. -/
abbrev BndL1Pair := WithLp 1 (BndL1Field × BndL1Field)

/-- The coordinate identification of the source X with its l1
carrier,. -/
noncomputable def bndL1FieldEquiv : (ℝ × ℝ × ℝ) ≃L[ℝ] BndL1Field :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (WithLp.prodContinuousLinearEquiv 1 ℝ ℝ ℝ).symm).trans
      (WithLp.prodContinuousLinearEquiv 1 ℝ ℝ (WithLp 1 (ℝ × ℝ))).symm

/-- The coordinate identification of U and V with their l1
carriers,. -/
noncomputable def bndL1PairEquiv :
    ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) ≃L[ℝ] BndL1Pair :=
  (bndL1FieldEquiv.prodCongr bndL1FieldEquiv).trans
    (WithLp.prodContinuousLinearEquiv 1 ℝ BndL1Field BndL1Field).symm

/-- The source l1 error |Delta W|,,
as the sum of the X,U,V norms. The five triples are kept in the
manuscript order X,p,q,p_u,q_xi. -/
noncomputable def bndJetError
    (w z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ :=
  ‖bndL1FieldEquiv (w.1-z.1)‖ +
    ‖bndL1PairEquiv (w.2.1-z.2.1,w.2.2.2.1-z.2.2.2.1)‖ +
    ‖bndL1PairEquiv (w.2.2.1-z.2.2.1,w.2.2.2.2-z.2.2.2.2)‖

/-- Graph node BND-BULK, exact source X norm
. -/
theorem bndBulk_l1_field (x : ℝ × ℝ × ℝ) :
    ‖bndL1FieldEquiv x‖ = |x.1|+|x.2.1|+|x.2.2| := by
  simp [bndL1FieldEquiv,WithLp.prod_norm_eq_of_L1,Real.norm_eq_abs,add_assoc]

/-- Graph node BND-BULK, exact source U,V norm
. -/
theorem bndBulk_l1_pair (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    ‖bndL1PairEquiv x‖ = ‖bndL1FieldEquiv x.1‖+‖bndL1FieldEquiv x.2‖ := by
  simp [bndL1PairEquiv,WithLp.prod_norm_eq_of_L1]

/-- Graph node BND-BULK, comparison with the original finite
coordinate norm. -/
theorem bndBulk_l1_field_comparison (x : ℝ × ℝ × ℝ) :
    ‖x‖ ≤ ‖bndL1FieldEquiv x‖ ∧ ‖bndL1FieldEquiv x‖ ≤ 3*‖x‖ := by
  rw [bndBulk_l1_field]
  simp only [Prod.norm_def,Real.norm_eq_abs]
  constructor
  · apply max_le
    · linarith [abs_nonneg x.2.1,abs_nonneg x.2.2]
    · apply max_le <;> linarith [abs_nonneg x.1,abs_nonneg x.2.1,abs_nonneg x.2.2]
  · have h1 := le_max_left |x.1| (max |x.2.1| |x.2.2|)
    have h2 := (le_max_left |x.2.1| |x.2.2|).trans
      (le_max_right |x.1| (max |x.2.1| |x.2.2|))
    have h3 := (le_max_right |x.2.1| |x.2.2|).trans
      (le_max_right |x.1| (max |x.2.1| |x.2.2|))
    linarith

/-- Graph node BND-BULK, transferring a Lipschitz constant to
the exact six-component source l1 norm. -/
theorem bndBulk_l1_pair_comparison (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    ‖bndL1PairEquiv x‖ ≤ 6*‖x‖ := by
  rw [bndBulk_l1_pair,Prod.norm_def]
  have h1 := (bndBulk_l1_field_comparison x.1).2
  have h2 := (bndBulk_l1_field_comparison x.2).2
  have h3 := le_max_left ‖x.1‖ ‖x.2‖
  have h4 := le_max_right ‖x.1‖ ‖x.2‖
  linarith

/-- Graph node BND-BULK, the source error dominates every jet
coordinate, including the radius. -/
theorem bndBulk_error_dominates
    (w z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    ‖w-z‖ ≤ bndJetError w z ∧ |w.1.1-z.1.1| ≤ bndJetError w z := by
  have h1 := (bndBulk_l1_field_comparison (w.1-z.1)).1
  have h2 := (bndBulk_l1_field_comparison (w.2.1-z.2.1)).1
  have h3 := (bndBulk_l1_field_comparison (w.2.2.1-z.2.2.1)).1
  have h4 := (bndBulk_l1_field_comparison (w.2.2.2.1-z.2.2.2.1)).1
  have h5 := (bndBulk_l1_field_comparison (w.2.2.2.2-z.2.2.2.2)).1
  have hn1 := norm_nonneg (bndL1FieldEquiv (w.1-z.1))
  have hn2 := norm_nonneg (bndL1FieldEquiv (w.2.1-z.2.1))
  have hn3 := norm_nonneg (bndL1FieldEquiv (w.2.2.1-z.2.2.1))
  have hn4 := norm_nonneg (bndL1FieldEquiv (w.2.2.2.1-z.2.2.2.1))
  have hn5 := norm_nonneg (bndL1FieldEquiv (w.2.2.2.2-z.2.2.2.2))
  have herror : ‖w-z‖ ≤ bndJetError w z := by
    change max ‖w.1-z.1‖ (max ‖w.2.1-z.2.1‖
      (max ‖w.2.2.1-z.2.2.1‖ (max ‖w.2.2.2.1-z.2.2.2.1‖ ‖w.2.2.2.2-z.2.2.2.2‖))) ≤ _
    simp only [bndJetError,bndBulk_l1_pair]
    apply max_le
    · linarith
    · apply max_le
      · linarith
      · apply max_le
        · linarith
        · apply max_le <;> linarith
  refine ⟨herror,?_⟩
  exact (show |w.1.1-z.1.1| ≤ ‖w-z‖ from by
    change ‖(w-z).1.1‖ ≤ ‖w-z‖
    exact (norm_fst_le _).trans (norm_fst_le _)).trans herror

/-- Graph node BND-BULK, the actual source Lipschitz bounds
. A single constant is chosen from
Lambda and reference bounds before either jet is supplied. It
controls both vector fields in the exact source l1 norm. -/
theorem bndBulk_l1_lipschitz {Λ r₀ R₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ L ≥ 0,
      ∀ w ∈ {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) |
        r₀/2 ≤ w.1.1 ∧ ‖w‖ ≤ R₀+1},
      ∀ z ∈ {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) |
        r₀/2 ≤ w.1.1 ∧ ‖w‖ ≤ R₀+1},
        ‖bndL1PairEquiv (bndBulkGU Λ w-bndBulkGU Λ z)‖ ≤ L*bndJetError w z ∧
        ‖bndL1PairEquiv (bndBulkGV Λ w-bndBulkGV Λ z)‖ ≤ L*bndJetError w z := by
  let rad : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ _ _)
  obtain ⟨L₁,hL₁,h₁⟩ := bndBulk_compact_lipschitz (R₀ := R₀) (rad := rad) hr₀
    ((bndBulk_system_smooth Λ).1.of_le (by simp))
  obtain ⟨L₂,hL₂,h₂⟩ := bndBulk_compact_lipschitz (R₀ := R₀) (rad := rad) hr₀
    ((bndBulk_system_smooth Λ).2.of_le (by simp))
  refine ⟨6*max L₁ L₂,by positivity,?_⟩
  intro w hw z hz
  have hnorm := (bndBulk_error_dominates w z).1
  constructor
  · calc
      ‖bndL1PairEquiv (bndBulkGU Λ w-bndBulkGU Λ z)‖ ≤
          6*‖bndBulkGU Λ w-bndBulkGU Λ z‖ := bndBulk_l1_pair_comparison _
      _ ≤ 6*(L₁*‖w-z‖) := mul_le_mul_of_nonneg_left (h₁ w hw z hz) (by norm_num)
      _ ≤ 6*(max L₁ L₂*bndJetError w z) := mul_le_mul_of_nonneg_left
        (mul_le_mul (le_max_left _ _) hnorm (norm_nonneg _) (hL₁.trans (le_max_left _ _))) (by norm_num)
      _ = _ := by ring
  · calc
      ‖bndL1PairEquiv (bndBulkGV Λ w-bndBulkGV Λ z)‖ ≤
          6*‖bndBulkGV Λ w-bndBulkGV Λ z‖ := bndBulk_l1_pair_comparison _
      _ ≤ 6*(L₂*‖w-z‖) := mul_le_mul_of_nonneg_left (h₂ w hw z hz) (by norm_num)
      _ ≤ 6*(max L₁ L₂*bndJetError w z) := mul_le_mul_of_nonneg_left
        (mul_le_mul (le_max_right _ _) hnorm (norm_nonneg _) (hL₂.trans (le_max_right _ _))) (by norm_num)
      _ = _ := by ring

end CriticalCollapse.BnChainE
