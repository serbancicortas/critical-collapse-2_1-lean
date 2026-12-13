module

public import CriticalCollapse.Proofs.Bnc293.ApproxConvergence
public import CriticalCollapse.Proofs.Fb241.ReciprocalJets

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Finset Filter Topology YClass

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the source C^k norm depends only on values on the closed data interval. -/
theorem bnc09RpLoc_ckNorm_congr {H : ℝ} {k : ℕ} {f g : ℝ → ℝ}
    (he : EqOn f g (Icc 0 H)) : ckNorm k H f = ckNorm k H g := by
  unfold ckNorm
  congr 1
  ext z
  constructor
  · rintro ⟨j,hj,x,hx,hz⟩
    refine ⟨j,hj,x,hx,?_⟩
    rwa [← iteratedDerivWithin_congr he hx]
  · rintro ⟨j,hj,x,hx,hz⟩
    refine ⟨j,hj,x,hx,?_⟩
    rwa [iteratedDerivWithin_congr he hx]

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the within-interval C^k norm satisfies the triangle inequality. -/
theorem bnc09RpLoc_ckNorm_add {H : ℝ} (hH : 0 < H) {k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc 0 H)) (hg : ContDiffOn ℝ k g (Icc 0 H)) :
    ckNorm k H (f+g) ≤ ckNorm k H f+ckNorm k H g := by
  apply ckNorm_le (add_nonneg ckNorm_nonneg ckNorm_nonneg)
  intro j hj x hx
  rw [iteratedDerivWithin_add hx (uniqueDiffOn_Icc hH)
    ((hf.of_le (by exact_mod_cast hj)) x hx) ((hg.of_le (by exact_mod_cast hj)) x hx)]
  exact (abs_add_le _ _).trans (add_le_add (abs_le_ckNorm hf hj hx) (abs_le_ckNorm hg hj hx))

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the C^k product bound has the explicit binomial factor 2^k. -/
theorem bnc09RpLoc_ckNorm_mul {H : ℝ} (hH : 0 < H) {k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc 0 H)) (hg : ContDiffOn ℝ k g (Icc 0 H)) :
    ckNorm k H (f*g) ≤ (2 : ℝ)^k*ckNorm k H f*ckNorm k H g := by
  apply ckNorm_le (mul_nonneg (mul_nonneg (by positivity) ckNorm_nonneg) ckNorm_nonneg)
  intro j hj x hx
  rw [iteratedDerivWithin_mul hx (uniqueDiffOn_Icc hH)
    ((hf.of_le (by exact_mod_cast hj)) x hx) ((hg.of_le (by exact_mod_cast hj)) x hx)]
  have hsum : (∑ i ∈ range (j+1), (j.choose i : ℝ)) = (2 : ℝ)^j := by
    exact_mod_cast Nat.sum_range_choose j
  calc
    |∑ i ∈ range (j+1), (j.choose i : ℝ)*iteratedDerivWithin i f (Icc 0 H) x*
        iteratedDerivWithin (j-i) g (Icc 0 H) x| ≤
      ∑ i ∈ range (j+1), |(j.choose i : ℝ)*iteratedDerivWithin i f (Icc 0 H) x*
        iteratedDerivWithin (j-i) g (Icc 0 H) x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (j+1), (j.choose i : ℝ)*ckNorm k H f*ckNorm k H g := by
      apply sum_le_sum
      intro i hi
      have hi' : i ≤ j := by have := mem_range.mp hi; omega
      rw [abs_mul,abs_mul,Nat.abs_cast]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (abs_le_ckNorm hf (hi'.trans hj) hx) (by positivity))
        (abs_le_ckNorm hg (by omega) hx) (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) ckNorm_nonneg)
    _ = (2 : ℝ)^j*ckNorm k H f*ckNorm k H g := by rw [← sum_mul,← sum_mul,hsum]
    _ ≤ (2 : ℝ)^k*ckNorm k H f*ckNorm k H g :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj)
          ckNorm_nonneg) ckNorm_nonneg

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the product difference obeys a bound in the actual source norms. -/
theorem bnc09RpLoc_ckNorm_mul_sub {H : ℝ} (hH : 0 < H) {k : ℕ}
    {f₁ f₀ g₁ g₀ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ k f₁ (Icc 0 H)) (hf₀ : ContDiffOn ℝ k f₀ (Icc 0 H))
    (hg₁ : ContDiffOn ℝ k g₁ (Icc 0 H)) (hg₀ : ContDiffOn ℝ k g₀ (Icc 0 H)) :
    ckNorm k H (f₁*g₁-f₀*g₀) ≤ (2 : ℝ)^k*
      (ckNorm k H (f₁-f₀)*ckNorm k H g₁+ckNorm k H f₀*ckNorm k H (g₁-g₀)) := by
  have he : f₁*g₁-f₀*g₀ = (f₁-f₀)*g₁+f₀*(g₁-g₀) := by
    funext x
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
    ring
  rw [he]
  exact (bnc09RpLoc_ckNorm_add hH ((hf₁.sub hf₀).mul hg₁) (hf₀.mul (hg₁.sub hg₀))).trans
    ((add_le_add (bnc09RpLoc_ckNorm_mul hH (hf₁.sub hf₀) hg₁)
      (bnc09RpLoc_ckNorm_mul hH hf₀ (hg₁.sub hg₀))).trans_eq (by
        change (2 : ℝ)^k*ckNorm k H (f₁-f₀)*ckNorm k H g₁ +
          (2 : ℝ)^k*ckNorm k H f₀*ckNorm k H (g₁-g₀) = _
        ring))

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
reciprocal C^k bounds and differences follow from the landed reciprocal-jet
recursion. The constant is chosen before the functions, and no jet recurrence
is assumed as a source hypothesis. -/
theorem bnc09RpLoc_reciprocal_pair (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {H : ℝ}, 0 < H → ∀ f g : ℝ → ℝ,
      ContDiffOn ℝ k f (Icc 0 H) → ContDiffOn ℝ k g (Icc 0 H) →
      (∀ x ∈ Icc 0 H, 1/4 ≤ f x) → (∀ x ∈ Icc 0 H, 1/4 ≤ g x) →
      ckNorm k H f ≤ C → ckNorm k H g ≤ C →
      ckNorm k H (fun x => (f x)⁻¹) ≤ A ∧
      ckNorm k H (fun x => (g x)⁻¹) ≤ A ∧
      ckNorm k H (fun x => (f x)⁻¹-(g x)⁻¹) ≤ A*ckNorm k H (f-g) := by
  obtain ⟨A,hA,hbound⟩ := Fb241.p52gLr_reciprocal_sequence_bounds k C hC
  refine ⟨A,hA,?_⟩
  intro H hH f g hf hg hfl hgl hfn hgn
  have hfu : ∀ x ∈ Icc 0 H, f x ≠ 0 := by intro x hx; linarith [hfl x hx]
  have hgu : ∀ x ∈ Icc 0 H, g x ≠ 0 := by intro x hx; linarith [hgl x hx]
  have hfi := hf.inv hfu
  have hgi := hg.inv hgu
  have hpoint (x : ℝ) (hx : x ∈ Icc 0 H) := hbound
    (fun j => iteratedDerivWithin j f (Icc 0 H) x)
    (fun j => iteratedDerivWithin j g (Icc 0 H) x)
    (fun j => iteratedDerivWithin j (fun t => (f t)⁻¹) (Icc 0 H) x)
    (fun j => iteratedDerivWithin j (fun t => (g t)⁻¹) (Icc 0 H) x)
    (ckNorm k H (f-g)) ckNorm_nonneg (hfl x hx) (hgl x hx)
    (fun j hj => (abs_le_ckNorm hf hj hx).trans hfn)
    (fun j hj => (abs_le_ckNorm hg hj hx).trans hgn)
    (fun j hj => by
      have he := iteratedDerivWithin_sub hx (uniqueDiffOn_Icc hH)
        ((hf.of_le (by exact_mod_cast hj)) x hx) ((hg.of_le (by exact_mod_cast hj)) x hx)
      rw [← he]
      exact (abs_le_ckNorm (hf.sub hg) hj hx).trans
        (le_mul_of_one_le_left ckNorm_nonneg hC)) rfl rfl
    (fun m hm => Fb241.p52gLr_reciprocal_recurrence (uniqueDiffOn_Icc hH)
      (hf.of_le (by exact_mod_cast (show m+1 ≤ k by omega))) hfu hx)
    (fun m hm => Fb241.p52gLr_reciprocal_recurrence (uniqueDiffOn_Icc hH)
      (hg.of_le (by exact_mod_cast (show m+1 ≤ k by omega))) hgu hx)
  refine ⟨ckNorm_le hA.le (fun j hj x hx => (hpoint x hx j hj).1),
    ckNorm_le hA.le (fun j hj x hx => (hpoint x hx j hj).2.1),?_⟩
  apply ckNorm_le (mul_nonneg hA.le ckNorm_nonneg)
  intro j hj x hx
  have he := iteratedDerivWithin_sub hx (uniqueDiffOn_Icc hH)
    ((hfi.of_le (by exact_mod_cast hj)) x hx) ((hgi.of_le (by exact_mod_cast hj)) x hx)
  change |iteratedDerivWithin j (f⁻¹-g⁻¹) (Icc 0 H) x| ≤ _
  rw [he]
  exact (hpoint x hx j hj).2.2

end CriticalCollapse.Bnc293
