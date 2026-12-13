module

public import CriticalCollapse.Proofs.ExtOwnerC.FamilyDevelopment

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Source H4/H9 on C0-minus (main-2026-12-04.tex L1837–1842):
a below-top normal jet has its classical u-slice derivative from the
frozen within-domain differential and the source trace inclusion. -/
theorem normalJet_hasDeriv_on_trace {N j : ℕ} {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ N f D) (hj : j+1 ≤ N)
    (htrace : ∀ u ∈ I, (u,0) ∈ D) {u : ℝ} (hu : u ∈ I) :
    HasDerivWithinAt (fun s => ((partialV D)^[j] f) (s,0))
      (partialU D ((partialV D)^[j] f) (u,0)) I u := by
  have hc : ContDiffOn ℝ 1 ((partialV D)^[j] f) D :=
    Calc.contDiffOn_iterate_partialV hD j 1 (hf.of_le (by exact_mod_cast (by omega : 1+j ≤ N)))
  exact (hc.differentiableOn one_ne_zero (u,0) (htrace u hu)).hasFDerivWithinAt.comp_hasDerivWithinAt
    u ((hasDerivWithinAt_id u I).prodMk (hasDerivWithinAt_const u I (0:ℝ))) htrace

/-- Source H4 on a compact cone segment (P52-GAPS L39–46):
restrict the actual u-slice derivative, including its classical top
order, from the background collar to a compact one-sided rectangle. -/
theorem mixedV_on_background_collar {N j : ℕ} {D : Set (ℝ × ℝ)}
    {a ε S : ℝ} {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ N f D) (hj : j ≤ N) (hε : 0 < ε) (ha : a < -ε)
    (hS : 0 < S) (hsub : Icc a (-ε) ×ˢ Icc (-S) 0 ⊆ D)
    {u v : ℝ} (hu : u ∈ Icc a (-ε))
    (hd : HasDerivWithinAt (fun s => ((partialV D)^[j] f) (s,0)) v (Ico a 0) u) :
    Cm232.mixedV (Icc a (-ε)) (Icc a (-ε) ×ˢ Icc (-S) 0) j f (u,0) = v := by
  have hI : Icc a (-ε) ⊆ Ico a 0 := fun s hs => ⟨hs.1,hs.2.trans_lt (neg_neg_of_pos hε)⟩
  have hQ := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc (show -S < 0 by linarith))
  have he : ∀ s ∈ Icc a (-ε),
      ((partialV (Icc a (-ε) ×ˢ Icc (-S) 0))^[j] f) (s,0) = ((partialV D)^[j] f) (s,0) :=
    fun s hs => normal_subset hsub hQ hD j (hf.of_le (by exact_mod_cast hj))
      ⟨hs,by constructor <;> linarith⟩
  exact ((hd.mono hI).congr_of_mem he hu).derivWithin ((uniqueDiffOn_Icc ha) u hu)

/-- Source H4 including order zero from H2 (P52-GAPS L39–46):
the background scalar mixed jets on a compact past collar retain the
original coefficient through k, including the explicit top u-slice
witness. No extra top differentiability premise is introduced. -/
theorem exteriorBackground_scalarMixed_on_collar {k n : ℕ} {Λ κ C_H a ε S : ℝ}
    (B : ExteriorBackground k n Λ κ C_H a)
    (hε : 0 < ε) (hεin : ε < -a) (hS : 0 < S)
    (hsub : Icc a (-ε) ×ˢ Icc (-S) 0 ⊆ B.domain) :
    ∀ u ∈ Icc a (-ε), ∀ j ≤ k,
      |Cm232.mixedV (Icc a (-ε)) (Icc a (-ε) ×ˢ Icc (-S) 0) j B.scalar (u,0)| ≤
        C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1)-1) := by
  have ha : a < -ε := by linarith
  have hI : UniqueDiffOn ℝ (Ico a 0) := uniqueDiffOn_Ico a 0
  intro u hu j hj
  have hu' : u ∈ Ico a 0 := ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩
  have hd : HasDerivWithinAt (fun s => ((partialV B.domain)^[j] B.scalar) (s,0))
      (Cm232.mixedV (Ico a 0) B.domain j B.scalar (u,0)) (Ico a 0) u := by
    by_cases hjk : j = k
    · subst j
      exact B.scalar_top u hu'
    · have ht := normalJet_hasDeriv_on_trace B.solution.2.1 B.solution.2.2.2.2.1
        (by omega : j+1 ≤ k) B.cone hu'
      have he := ht.derivWithin (hI u hu')
      exact ht.congr_deriv he.symm
  rw [mixedV_on_background_collar B.solution.2.1 B.solution.2.2.2.2.1 hj hε ha hS hsub hu hd]
  by_cases hj0 : j = 0
  · subst j
    rw [mixedV_eq_partialU_on_trace B.solution.2.1 hI 0
      (B.solution.2.2.2.2.1.of_le (by exact_mod_cast B.solution.1.trans' (by norm_num : 1 ≤ 2)))
      hu' B.cone]
    simpa only [Nat.cast_zero,zero_mul,zero_sub,Real.rpow_neg_one,Function.iterate_zero_apply]
      using (B.h2 u hu').2
  · exact B.h4 u hu' j (by omega) hj

end CriticalCollapse.ExtOwnerC
