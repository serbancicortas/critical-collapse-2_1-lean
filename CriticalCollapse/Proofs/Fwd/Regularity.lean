module

public import CriticalCollapse.Model.IsDevelopment
public import CriticalCollapse.Proofs.Centre.C3Classes

@[expose] public section

namespace CriticalCollapse

/-- Graph node C3-FWD/route-anchor, structural assembly: if the same fields already satisfy the third-order double-null equations and
regularity on the full finite triangle, the remaining development clauses transfer from
the given C² development. This isolates the regularity upgrade itself from the unchanged
geometric, centre, and initial-data clauses in Definition 2.3. -/
theorem c3Fwd_isDevelopment_three_of_solution
    {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ rIn φd D Ω2 r φ)
    (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ) :
    IsDevelopment 3 Λ rIn φd D Ω2 r φ := by
  rcases hdev with ⟨hrIn, hsub, hrel, hpast, hcone, _hsol2, hreg, hmass, hdata⟩
  exact ⟨hrIn, hsub, hrel, hpast, hcone, hsol, hreg, hmass, hdata⟩

/-- Graph node C3-FWD/route-anchor: a C³ development
contains exactly the classical component regularity required on the closed triangle,
with boundary derivatives understood in the within-domain sense. -/
theorem c3Fwd_component_regularities
    {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 3 Λ rIn φd D Ω2 r φ) :
    ContDiffOn ℝ 3 Ω2 D ∧ ContDiffOn ℝ 4 r D ∧ ContDiffOn ℝ 3 φ D := by
  rcases hdev with ⟨_, _, _, _, _, hsol, _, _, _⟩
  exact ⟨hsol.2.2.1, hsol.2.2.2.1, hsol.2.2.2.2.1⟩

/-- Class-membership component of graph node A:classicalContinuation#data-class, used by C3-FWD/route-anchor
: a C³ area-radius datum whose third within-interval derivative
is α-Hölder, for 1/2 < α < 1, belongs to the already-defined vertex class `MemY3`.
The Holder bound is stated explicitly in the same pointwise form as the anchor contract. -/
theorem c3Fwd_memY3_of_thirdHolder
    {ℓ α K : ℝ} {f : ℝ → ℝ}
    (hℓ : 0 < ℓ) (_hα : 1 / 2 < α ∧ α < 1)
    (hf : ContDiffOn ℝ 3 f (Set.Icc 0 ℓ))
    (hHolder : ∀ x ∈ Set.Icc 0 ℓ, ∀ y ∈ Set.Icc 0 ℓ,
      |iteratedDerivWithin 3 f (Set.Icc 0 ℓ) x -
        iteratedDerivWithin 3 f (Set.Icc 0 ℓ) y| ≤ K * |x - y| ^ α) :
    YClass.MemY3 α ℓ f := by
  have hBdd : BddAbove
      (YClass.holderSet α ℓ (iteratedDerivWithin 3 f (Set.Icc 0 ℓ))) := by
    refine ⟨max K 0, ?_⟩
    rintro q ⟨x, hx, y, hy, hxy, rfl⟩
    have hden : 0 < |x - y| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) α
    have hquot := hHolder x hx y hy
    rw [div_le_iff₀ hden]
    exact hquot.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (le_of_lt hden))
  exact (Centre.c3Classes_c3alpha_subset hℓ hf hBdd).1

/-- C^{3,α} estimate from, on the input side of
C3-FWD/route-anchor: for 1/2 < α < 1, the pointwise Holder constant K bounds the
vertex seminorm by ℓ^(1/2) max(K,0). -/
theorem c3Fwd_y3Semi_bound_of_thirdHolder
    {ℓ α K : ℝ} {f : ℝ → ℝ}
    (hℓ : 0 < ℓ) (_hα : 1 / 2 < α ∧ α < 1)
    (hf : ContDiffOn ℝ 3 f (Set.Icc 0 ℓ))
    (hHolder : ∀ x ∈ Set.Icc 0 ℓ, ∀ y ∈ Set.Icc 0 ℓ,
      |iteratedDerivWithin 3 f (Set.Icc 0 ℓ) x -
        iteratedDerivWithin 3 f (Set.Icc 0 ℓ) y| ≤ K * |x - y| ^ α) :
    YClass.MemY3 α ℓ f ∧
      YClass.y3Semi α ℓ f ≤ ℓ ^ (1 / 2 : ℝ) * max K 0 := by
  have hBdd : BddAbove
      (YClass.holderSet α ℓ (iteratedDerivWithin 3 f (Set.Icc 0 ℓ))) := by
    refine ⟨max K 0, ?_⟩
    rintro q ⟨x, hx, y, hy, hxy, rfl⟩
    have hden : 0 < |x - y| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) α
    have hquot := hHolder x hx y hy
    rw [div_le_iff₀ hden]
    exact hquot.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (le_of_lt hden))
  have hclass := Centre.c3Classes_c3alpha_subset hℓ hf hBdd
  have hsemi : YClass.holderSemi α ℓ (iteratedDerivWithin 3 f (Set.Icc 0 ℓ)) ≤ max K 0 := by
    unfold YClass.holderSemi
    apply Real.sSup_le
    · rintro q ⟨x, hx, y, hy, hxy, rfl⟩
      have hden : 0 < |x - y| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) α
      have hquot := hHolder x hx y hy
      rw [div_le_iff₀ hden]
      exact hquot.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (le_of_lt hden))
    · exact le_max_right K 0
  refine ⟨hclass.1, ?_⟩
  calc
    YClass.y3Semi α ℓ f ≤ ℓ ^ (1 / 2 : ℝ) *
        YClass.holderSemi α ℓ (iteratedDerivWithin 3 f (Set.Icc 0 ℓ)) := hclass.2
    _ ≤ ℓ ^ (1 / 2 : ℝ) * max K 0 :=
      mul_le_mul_of_nonneg_left hsemi (Real.rpow_nonneg (le_of_lt hℓ) _)

/-- Class-membership component of graph node A:classicalContinuation#data-class, used by C3-FWD/route-anchor
: a C³ datum with Lipschitz third derivative belongs to
`MemY3 β` for every β < 1. The conclusion reuses the C^{3,1} embedding. -/
theorem c3Fwd_memY3_of_thirdLipschitz
    {ℓ K β : ℝ} {f : ℝ → ℝ}
    (_hℓ : 0 < ℓ)
    (hf : ContDiffOn ℝ 3 f (Set.Icc 0 ℓ))
    (hL : ∀ x ∈ Set.Icc 0 ℓ, ∀ y ∈ Set.Icc 0 ℓ,
      |iteratedDerivWithin 3 f (Set.Icc 0 ℓ) x -
        iteratedDerivWithin 3 f (Set.Icc 0 ℓ) y| ≤ K * |x - y|)
    (hβ : β < 1) :
    YClass.MemY3 β ℓ f := by
  have hBdd : BddAbove
      (YClass.holderSet 1 ℓ (iteratedDerivWithin 3 f (Set.Icc 0 ℓ))) := by
    refine ⟨max K 0, ?_⟩
    rintro q ⟨x, hx, y, hy, hxy, rfl⟩
    have habs : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hquot := hL x hx y hy
    have hratio : |iteratedDerivWithin 3 f (Set.Icc 0 ℓ) x -
        iteratedDerivWithin 3 f (Set.Icc 0 ℓ) y| / |x - y| ≤ K :=
      (div_le_iff₀ habs).2 (by simpa using hquot)
    simpa [Real.rpow_one] using hratio.trans (le_max_left K 0)
  exact (Centre.c3Classes_c31_subset hf hBdd β hβ)

/-- Class-membership component of graph node A:classicalContinuation#data-class, consumed by C3-FWD/route-anchor
: C³ regularity and an α-Hölder third derivative for
any α > 1/2 yield `MemY3 β` for some β in (1/2,1). For α ≥ 1, compactness of
`[0,ℓ]` converts the bound to a Lipschitz bound, and the C^{3,1} embedding applies. -/
theorem c3Fwd_memY3_someExponent_of_thirdHolder
    {ℓ α K : ℝ} {f : ℝ → ℝ}
    (hℓ : 0 < ℓ) (hα : 1 / 2 < α)
    (hf : ContDiffOn ℝ 3 f (Set.Icc 0 ℓ))
    (hHolder : ∀ x ∈ Set.Icc 0 ℓ, ∀ y ∈ Set.Icc 0 ℓ,
      |iteratedDerivWithin 3 f (Set.Icc 0 ℓ) x -
        iteratedDerivWithin 3 f (Set.Icc 0 ℓ) y| ≤ K * |x - y| ^ α) :
    ∃ β : ℝ, 1 / 2 < β ∧ β < 1 ∧ YClass.MemY3 β ℓ f := by
  by_cases hα1 : α < 1
  · exact ⟨α, hα, hα1, c3Fwd_memY3_of_thirdHolder hℓ ⟨hα, hα1⟩ hf hHolder⟩
  · have hα1' : 1 ≤ α := le_of_not_gt hα1
    have hden : 0 < ℓ ^ α := Real.rpow_pos_of_pos hℓ α
    have hprod : 0 ≤ K * ℓ ^ α := by
      have h0 := hHolder 0 (by simp [le_of_lt hℓ]) ℓ (by simp [le_of_lt hℓ])
      have h0' : |iteratedDerivWithin 3 f (Set.Icc 0 ℓ) 0 -
          iteratedDerivWithin 3 f (Set.Icc 0 ℓ) ℓ| ≤ K * ℓ ^ α := by
        simpa [abs_of_neg (by linarith : (0 : ℝ) - ℓ < 0), abs_of_pos hℓ] using h0
      exact (abs_nonneg _).trans h0'
    have hK : 0 ≤ K := by
      by_contra hK
      have hK' : K < 0 := lt_of_not_ge hK
      exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos hK' hden)
    have hLip : ∀ x ∈ Set.Icc 0 ℓ, ∀ y ∈ Set.Icc 0 ℓ,
        |iteratedDerivWithin 3 f (Set.Icc 0 ℓ) x -
          iteratedDerivWithin 3 f (Set.Icc 0 ℓ) y| ≤
            (K * ℓ ^ (α - 1)) * |x - y| := by
      intro x hx y hy
      by_cases hxy : x = y
      · simp [hxy]
      · have hδ : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
        have hδℓ : |x - y| ≤ ℓ := by
          rw [abs_le]
          constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
        have hpow : |x - y| ^ α = |x - y| ^ (α - 1) * |x - y| := by
          calc
            |x - y| ^ α = |x - y| ^ ((α - 1) + 1) := by congr 1; ring
            _ = |x - y| ^ (α - 1) * |x - y| ^ (1 : ℝ) :=
              Real.rpow_add hδ (α - 1) 1
            _ = |x - y| ^ (α - 1) * |x - y| := by rw [Real.rpow_one]
        have hpow_le : |x - y| ^ (α - 1) ≤ ℓ ^ (α - 1) :=
          Real.rpow_le_rpow hδ.le hδℓ (by linarith)
        calc
          |iteratedDerivWithin 3 f (Set.Icc 0 ℓ) x -
              iteratedDerivWithin 3 f (Set.Icc 0 ℓ) y|
              ≤ K * |x - y| ^ α := hHolder x hx y hy
          _ = K * (|x - y| ^ (α - 1) * |x - y|) := by rw [hpow]
          _ ≤ K * (ℓ ^ (α - 1) * |x - y|) := by
                gcongr
          _ = (K * ℓ ^ (α - 1)) * |x - y| := by ring
    exact ⟨3 / 4, by norm_num, by norm_num,
      c3Fwd_memY3_of_thirdLipschitz hℓ hf hLip (by norm_num)⟩

end CriticalCollapse
