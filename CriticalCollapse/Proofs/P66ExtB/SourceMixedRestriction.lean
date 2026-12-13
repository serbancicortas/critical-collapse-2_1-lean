module

public import CriticalCollapse.Proofs.ExtOwnerD.ClosedChain
public import CriticalCollapse.Proofs.Ren227.Taylor

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set P51x289

/-- P51E3-lambda0 restriction bridge (P51-E3-ROWS L255-268): a
classical u-slice derivative controls the frozen u partial of the
restricted normal jet, including the source's highest mixed order.
No additional joint or pure outgoing derivative is assumed. -/
theorem restricted_normal_partialU_bound {a a₁ T : ℝ} {N j : ℕ}
    (ha₁ : a ≤ a₁) (hT : 0 < T)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f (exterior a T)) (hj : j ≤ N)
    {p : ℝ × ℝ} (hp : p ∈ exterior a₁ T) {v C : ℝ}
    (hd : HasDerivWithinAt (fun u => ((partialV (exterior a T))^[j] f) (u,p.2))
      v (Ico a 0) p.1) (hC : |v| ≤ C) :
    |partialU (exterior a₁ T) ((partialV (exterior a₁ T))^[j] f) p| ≤ C := by
  have hsub : exterior a₁ T ⊆ exterior a T :=
    fun p hp => ⟨⟨ha₁.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hQ : UniqueDiffOn ℝ (exterior a₁ T) :=
    (uniqueDiffOn_Ico a₁ 0).prod (uniqueDiffOn_Icc hT)
  have hD : UniqueDiffOn ℝ (exterior a T) :=
    (uniqueDiffOn_Ico a 0).prod (uniqueDiffOn_Icc hT)
  have he := Ren227.iterate_partialV_subset hsub hQ hD hf hj
  by_cases hdiff : DifferentiableWithinAt ℝ
      ((partialV (exterior a₁ T))^[j] f) (exterior a₁ T) p
  · have hd' := (hd.mono (show Ico a₁ 0 ⊆ Ico a 0 from
        fun u hu => ⟨ha₁.trans hu.1,hu.2⟩)).congr_of_mem
        (fun u hu => he ⟨hu,hp.2⟩) hp.1
    have hpartial := Calc.hasDerivWithinAt_slice_partialU hp.2 hdiff
    have hv : partialU (exterior a₁ T) ((partialV (exterior a₁ T))^[j] f) p = v :=
      (hpartial.derivWithin (uniqueDiffOn_Ico a₁ 0 p.1 hp.1)).symm.trans
        (hd'.derivWithin (uniqueDiffOn_Ico a₁ 0 p.1 hp.1))
    rw [hv]
    exact hC
  · simp only [partialU, fderivWithin_zero_of_not_differentiableWithinAt hdiff,
      zero_apply,abs_zero]
    exact (abs_nonneg v).trans hC

/-- P51E3 classical mixed-jet convention (P51-E3-ROWS L11-23):
all below-top slice derivatives follow from classical regularity; the
highest uses the source's commuted wave-equation derivative. -/
theorem normal_slice_derivative {N j : ℕ} {a T : ℝ} (hT : 0 < T)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f (exterior a T)) (hj : j ≤ N)
    (htop : ∀ p ∈ exterior a T, DifferentiableWithinAt ℝ
      (fun u => ((partialV (exterior a T))^[N] f) (u,p.2)) (Ico a 0) p.1)
    {p : ℝ × ℝ} (hp : p ∈ exterior a T) :
    HasDerivWithinAt (fun u => ((partialV (exterior a T))^[j] f) (u,p.2))
      (Cm232.mixedV (Ico a 0) (exterior a T) j f p) (Ico a 0) p.1 := by
  have hd : DifferentiableWithinAt ℝ
      (fun u => ((partialV (exterior a T))^[j] f) (u,p.2)) (Ico a 0) p.1 := by
    by_cases htopj : j = N
    · subst j
      exact htop p hp
    · have hc : ContDiffOn ℝ 1 ((partialV (exterior a T))^[j] f) (exterior a T) :=
        Calc.contDiffOn_iterate_partialV
          ((uniqueDiffOn_Ico a 0).prod (uniqueDiffOn_Icc hT)) j 1
          (hf.of_le (by exact_mod_cast (show 1+j ≤ N by omega)))
      exact (Calc.hasDerivWithinAt_slice_partialU hp.2
        (hc.differentiableOn one_ne_zero p hp)).differentiableWithinAt
  exact hd.hasDerivWithinAt

/-- Graph predecessor P51E3-lambda0 (P51-E3-ROWS L77-81,
L255-268): all H1-H13 on every exterior restriction, with the original
uniform constant. Both the original estimates and all top slice
witnesses are obtained from landed P51E3, then restricted internally.
No named predecessor estimate or extra differentiability is assumed. -/
theorem sourceRows_from_landed_limit (n : ℕ) (hn : 4 ≤ n)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U_E V_E C : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ C ∧
    ∀ a T : ℝ, |a| ≤ U_E → a < 0 → 0 < T → T ≤ V_E →
    ∀ B : ExteriorBackground 3 n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T, ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (exterior a T) Ω r φ →
    localCkLimit 3 a T F.lapse Ω →
    localCkLimit 4 a T F.radius r →
    localCkLimit 3 a T F.scalar φ →
    ∀ a₁ ∈ Ico a 0,
      let Q := exterior a₁ T
      ∀ p ∈ Q,
      C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)| ∧
      C⁻¹*|p.1|^(-1 : ℝ) ≤ |partialU Q φ p| ∧
      |partialU Q φ p| ≤ C*|p.1|^(-1 : ℝ) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] φ) p| ≤ C*|p.1|^((j : ℝ)*((Elem.b0c n^2)+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] φ) p| ≤ C*|p.1|^((j : ℝ)*((Elem.b0c n^2)+1)-1)) ∧
      |r p+p.1/2| ≤ C*|p.1|^((Elem.b0c n^2)+2) ∧
      |partialU Q r p+1/2| ≤ C*|p.1|^((Elem.b0c n^2)+1) ∧
      |partialV Q r p-κ/2*|p.1|^((Elem.b0c n^2)+2)| ≤ C*|p.1|^((Elem.b0c n^2)+2)*|p.1|^(2-(Elem.b0alpha n)) ∧
      (∀ i ≤ 4, |((partialV Q)^[i] r) p| ≤ C*|p.1|^((i : ℝ)*((Elem.b0c n^2)+1)+1)) ∧
      (∀ i ≤ 4, |partialU Q ((partialV Q)^[i] r) p| ≤ C*|p.1|^((i : ℝ)*((Elem.b0c n^2)+1))) ∧
      C⁻¹*|p.1|^(Elem.b0c n^2) ≤ Ω p ∧ Ω p ≤ C*|p.1|^(Elem.b0c n^2) ∧
      |partialU Q Ω p| ≤ C*|p.1|^((Elem.b0c n^2)-1) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤ C*|p.1|^((j : ℝ)*((Elem.b0c n^2)+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤
          C*|p.1|^((j : ℝ)*((Elem.b0c n^2)+1)-1)) := by
  obtain ⟨U,V,C,hU,hV,hC,hSource⟩ :=
    ExtOwnerD.p51e3_closed n 3 hn (by omega) Λ κ C_H hΛ hκ hCH
  refine ⟨U,V,C,hU,hV,hC,?_⟩
  intro a T haU ha hT hTV B F Ω r φ hs hΩ hr hφ
  obtain ⟨hRows,hTop⟩ := hSource a T haU ha hT hTV B F Ω r φ hs hΩ hr hφ
  dsimp only at hRows hTop ⊢
  have hD : UniqueDiffOn ℝ (exterior a T) :=
    (uniqueDiffOn_Ico a 0).prod (uniqueDiffOn_Icc hT)
  have hω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) (exterior a T) :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have φTop : ∀ p ∈ exterior a T, DifferentiableWithinAt ℝ
      (fun u => ((partialV (exterior a T))^[3] φ) (u,p.2)) (Ico a 0) p.1 :=
    fun p hp => (hTop p hp).1.differentiableWithinAt
  have ωTop : ∀ p ∈ exterior a T, DifferentiableWithinAt ℝ
      (fun u => ((partialV (exterior a T))^[3] (fun p => Real.log (Ω p))) (u,p.2))
        (Ico a 0) p.1 := fun p hp => (hTop p hp).2.1.differentiableWithinAt
  have rTop : ∀ p ∈ exterior a T, DifferentiableWithinAt ℝ
      (fun u => ((partialV (exterior a T))^[4] r) (u,p.2)) (Ico a 0) p.1 :=
    fun p hp => (hTop p hp).2.2.differentiableWithinAt
  intro a₁ ha₁ p hp
  have hsub : exterior a₁ T ⊆ exterior a T :=
    fun p hp => ⟨⟨ha₁.1.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hQ : UniqueDiffOn ℝ (exterior a₁ T) :=
    (uniqueDiffOn_Ico a₁ 0).prod (uniqueDiffOn_Icc hT)
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := hRows p (hsub hp)
  have e2 : Elem.b0c n^2+1+1 = Elem.b0c n^2+2 := by ring
  have em1 : Elem.b0c n^2+1-2 = Elem.b0c n^2-1 := by ring
  rw [e2] at h5 h7
  rw [em1] at h11
  have uφ := Model2.partialU_subset hsub hQ hp
    (hs.2.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))
  have ur := Model2.partialU_subset hsub hQ hp
    (hs.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))
  have uΩ := Model2.partialU_subset hsub hQ hp
    (hs.2.2.1.differentiableOn (by norm_num) p (hsub hp))
  have vr := Ren227.iterate_partialV_subset hsub hQ hD hs.2.2.2.1 (j := 1) (by omega) hp
  simp only [Function.iterate_one] at vr
  refine ⟨h1.1,h1.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [uφ,Real.rpow_neg_one] using h2.1
  · simpa only [uφ,Real.rpow_neg_one] using h2.2
  · intro j hj
    rw [Ren227.iterate_partialV_subset hsub hQ hD hs.2.2.2.2.1 hj.2 hp]
    exact h3 j hj.1 hj.2
  · intro j hj
    exact restricted_normal_partialU_bound ha₁.1 hT hs.2.2.2.2.1 hj.2 hp
      (normal_slice_derivative hT hs.2.2.2.2.1 hj.2 φTop (hsub hp)) (h4 j hj.1 hj.2)
  · exact h5
  · simpa only [ur] using h6
  · simpa only [vr] using h7
  · intro i hi
    rw [Ren227.iterate_partialV_subset hsub hQ hD hs.2.2.2.1 hi hp]
    exact h8 i hi
  · intro i hi
    exact restricted_normal_partialU_bound ha₁.1 hT hs.2.2.2.1 hi hp
      (normal_slice_derivative hT hs.2.2.2.1 hi rTop (hsub hp)) (h9 i hi)
  · simpa only [add_sub_cancel_right] using h10.1
  · simpa only [add_sub_cancel_right] using h10.2
  · simpa only [uΩ] using h11
  · intro j hj
    rw [Ren227.iterate_partialV_subset hsub hQ hD hω hj.2 hp]
    exact h12 j hj.1 hj.2
  · intro j hj
    exact restricted_normal_partialU_bound ha₁.1 hT hω hj.2 hp
      (normal_slice_derivative hT hω hj.2 ωTop (hsub hp)) (h13 j hj.1 hj.2)

end CriticalCollapse.P66ExtB
