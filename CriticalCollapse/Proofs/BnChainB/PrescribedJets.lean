module

public import CriticalCollapse.Proofs.BnChainB.BackgroundJets

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function

/-- Graph node BNCD-TU, exact prescribed-data coefficient estimate
(BNCD-CLOSE §3.6, Data). The radius, scaled scalar and logarithmic
lapse use all four background profiles and the chart Jacobian. The
coefficient bound includes order zero and every derivative through
three; no unknown cone jet is an input. -/
theorem bncdTU_prescribed_linear_bound {I : Set ℝ} {F : Fin 4 → ℝ → ℝ}
    {J : ℝ → ℝ} {ε T A : ℝ} (hI : UniqueDiffOn ℝ I)
    (hT : 0 ≤ T) (hε : |ε| ≤ T)
    (hF : ∀ i, ContDiffOn ℝ 3 (F i) I) (hJ : ContDiffOn ℝ 3 J I)
    (hFB : ∀ j : ℕ, j ≤ 3 → ∀ z ∈ I,
      (∀ i, |iteratedDerivWithin j (F i) I z| ≤ A) ∧
      |iteratedDerivWithin j J I z| ≤ A) :
    ∀ j : ℕ, j ≤ 3 → ∀ z ∈ I,
      |iteratedDerivWithin j (F 0) I z|+
      |iteratedDerivWithin j (fun y => (1-ε)*F 1 y) I z|+
      |iteratedDerivWithin j (fun y => ε*(2-ε)*Real.log 2+
        (1-ε)^2*F 2 y+F 3 y+J y) I z| ≤
      A+(1+T)*A+T*(2+T)*|Real.log 2|+(1+T)^2*A+A+A := by
  have he1 : |1-ε| ≤ 1+T := by
    have hh := abs_sub 1 ε
    norm_num at hh
    linarith
  have he2 : |2-ε| ≤ 2+T := by
    have hh := abs_sub 2 ε
    norm_num at hh
    linarith
  have he0 : |ε*(2-ε)*Real.log 2| ≤ T*(2+T)*|Real.log 2| := by
    rw [abs_mul,abs_mul]
    gcongr
  intro j hj z hz
  have hf (i : Fin 4) : ContDiffWithinAt ℝ j (F i) I z :=
    (hF i z hz).of_le (by exact_mod_cast hj)
  have hJj : ContDiffWithinAt ℝ j J I z := (hJ z hz).of_le (by exact_mod_cast hj)
  have hconst : |iteratedDerivWithin j (fun _ : ℝ => ε*(2-ε)*Real.log 2) I z| ≤
      T*(2+T)*|Real.log 2| := by
    by_cases hj0 : j=0
    · simpa only [hj0,iteratedDerivWithin_zero] using he0
    · simp only [iteratedDerivWithin_const,hj0,ite_false,abs_zero]
      positivity
  have hsum : iteratedDerivWithin j (fun y => ε*(2-ε)*Real.log 2+
      (1-ε)^2*F 2 y+F 3 y+J y) I z =
      iteratedDerivWithin j (fun _ : ℝ => ε*(2-ε)*Real.log 2) I z+
        (1-ε)^2*iteratedDerivWithin j (F 2) I z+
        iteratedDerivWithin j (F 3) I z+iteratedDerivWithin j J I z := by
    rw [iteratedDerivWithin_fun_add hz hI
      ((contDiffWithinAt_const.add (contDiffWithinAt_const.mul (hf 2))).add (hf 3)) hJj,
      iteratedDerivWithin_fun_add hz hI
        (contDiffWithinAt_const.add (contDiffWithinAt_const.mul (hf 2))) (hf 3),
      iteratedDerivWithin_fun_add hz hI contDiffWithinAt_const
        (contDiffWithinAt_const.mul (hf 2))]
    simp only [iteratedDerivWithin_const_mul_field]
  have hω : |iteratedDerivWithin j (fun y => ε*(2-ε)*Real.log 2+
      (1-ε)^2*F 2 y+F 3 y+J y) I z| ≤
      T*(2+T)*|Real.log 2|+(1+T)^2*A+A+A := by
    rw [hsum]
    calc
      _ ≤ |iteratedDerivWithin j (fun _ : ℝ => ε*(2-ε)*Real.log 2) I z|+
          |(1-ε)^2*iteratedDerivWithin j (F 2) I z|+
          |iteratedDerivWithin j (F 3) I z|+|iteratedDerivWithin j J I z| :=
        (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ T*(2+T)*|Real.log 2|+(1+T)^2*A+A+A := by
        apply add_le_add _ (hFB j hj z hz).2
        apply add_le_add _ ((hFB j hj z hz).1 3)
        apply add_le_add hconst
        rw [abs_mul,abs_pow]
        gcongr
        exact (hFB j hj z hz).1 2
  have hφ : |iteratedDerivWithin j (fun y => (1-ε)*F 1 y) I z| ≤ (1+T)*A := by
    rw [iteratedDerivWithin_const_mul_field,abs_mul]
    exact mul_le_mul he1 ((hFB j hj z hz).1 1) (abs_nonneg _) (by positivity)
  linarith [(hFB j hj z hz).1 0]

/-- Graph node BNCD-TU, uniform jets of the actual prescribed data
from compact background regularity and the C4 source charts
(BNCD-CLOSE §3.6, Data; BNC-02(iii)). The entire logarithmic lapse
formula, including its chart Jacobian, is used. Joint continuity or
a bound of the prescribed-data derivatives is not an extra premise. -/
theorem bncdTU_prescribed_background_data {D S : Set (ℝ × ℝ)} {E : Set ℝ}
    {Λ K : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    {u l X : ℝ → ℝ} {t : ℝ → Set ℝ} {x : ℝ → ℝ → ℝ}
    (hE : IsCompact E) (hK : 1 ≤ K) (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hS : IsCompact S) (hsub : S ⊆ D)
    (hp : ∀ p ∈ D, 0 < partialV D r p)
    (hwidth : ∀ ε ∈ E, l ε < X ε)
    (ht : ∀ ε ∈ E, UniqueDiffOn ℝ (t ε))
    (hline : ∀ ε ∈ E, ∀ y ∈ t ε, (u ε,y) ∈ S)
    (hx : ∀ ε ∈ E, ContDiffOn ℝ 4 (x ε) (Icc (l ε) (X ε)))
    (hmap : ∀ ε ∈ E, MapsTo (x ε) (Icc (l ε) (X ε)) (t ε))
    (hxB : ∀ ε ∈ E, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z ∈ Icc (l ε) (X ε),
      |iteratedDerivWithin j (x ε) (Icc (l ε) (X ε)) z| ≤ K)
    (hlo : ∀ ε ∈ E, ∀ z ∈ Icc (l ε) (X ε),
      K⁻¹ ≤ derivWithin (x ε) (Icc (l ε) (X ε)) z) :
    ∃ C > 0, ∀ ε ∈ E, ∀ j : ℕ, j ≤ 3 → ∀ z ∈ Icc (l ε) (X ε),
      |iteratedDerivWithin j (fun y => r (u ε,x ε y)) (Icc (l ε) (X ε)) z|+
      |iteratedDerivWithin j (fun y => (1-ε)*φ (u ε,x ε y)) (Icc (l ε) (X ε)) z|+
      |iteratedDerivWithin j (fun y => ε*(2-ε)*Real.log 2+
        (1-ε)^2*Real.log (Ω (u ε,x ε y)/partialV D r (u ε,x ε y))+
        Real.log (partialV D r (u ε,x ε y))+
        Real.log (derivWithin (x ε) (Icc (l ε) (X ε)) y)) (Icc (l ε) (X ε)) z| ≤ C := by
  obtain ⟨A,hA,hprofiles⟩ := bncdTU_background_profiles hK hs hS hsub hp
    hwidth ht hline hx hmap hxB hlo
  obtain ⟨T₀,hT₀⟩ := hE.bddAbove_image continuous_abs.continuousOn
  let T := max 1 T₀
  have hT : 0 ≤ T := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  let C := A+(1+T)*A+T*(2+T)*|Real.log 2|+(1+T)^2*A+A+A
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ε hε j hj z hz
  have he : |ε| ≤ T := (hT₀ (mem_image_of_mem _ hε)).trans (le_max_right _ _)
  exact bncdTU_prescribed_linear_bound (uniqueDiffOn_Icc (hwidth ε hε)) hT he
    (hprofiles ε hε).1 (hprofiles ε hε).2.1 (hprofiles ε hε).2.2 j hj z hz

end CriticalCollapse.BnChainB
