module

public import CriticalCollapse.Proofs.Prio9.FiniteDatumExtension
public import CriticalCollapse.Proofs.Bnc238.Lipschitz

@[expose] public section
namespace CriticalCollapse.Prio9
open Set MeasureTheory

/-- Graph node BN-07, norm-controlled datum preparation
: extend finite classical
interval data by clamping the highest derivative and integrating back.
All derivatives on a larger fixed interval are bounded by the original
bound times a constant depending only on the interval length and order. -/
theorem bn07_controlledDatumExtension {b c d K : ℝ}
    (hbc : b < c) (hcd : c ≤ d) (hK : 0 ≤ K) (n : ℕ)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ n a (Icc b c))
    (hbnd : ∀ j ≤ n, ∀ t ∈ Icc b c, |iteratedDerivWithin j a (Icc b c) t| ≤ K) :
    ∃ A : ℝ → ℝ, ContDiff ℝ n A ∧ EqOn A a (Icc b c) ∧
      ∀ j ≤ n, ∀ t ∈ Icc b d, |iteratedDeriv j A t| ≤ K*(1+(d-b))^n := by
  induction n generalizing a with
  | zero =>
    let A := fun t => a (max b (min c t))
    have hm (t : ℝ) : max b (min c t) ∈ Icc b c :=
      ⟨le_max_left _ _,max_le hbc.le (min_le_left _ _)⟩
    have hc : Continuous A := ha.continuousOn.comp_continuous (by fun_prop) hm
    refine ⟨A,contDiff_zero.mpr hc,?_,?_⟩
    · intro t ht
      simp only [A,min_eq_right ht.2,max_eq_right ht.1]
    · intro j hj t _
      have hj0 : j=0 := by omega
      simpa only [hj0,iteratedDeriv_zero,iteratedDerivWithin_zero,pow_zero,mul_one,A] using hbnd 0 le_rfl _ (hm t)
  | succ n ih =>
    have hs : UniqueDiffOn ℝ (Icc b c) := uniqueDiffOn_Icc hbc
    have hd : ContDiffOn ℝ n (derivWithin a (Icc b c)) (Icc b c) :=
      (contDiffOn_succ_iff_derivWithin hs).mp (by simpa using ha) |>.2.2
    obtain ⟨g,hg,eqg,gbnd⟩ := ih hd (by
      intro j hj t ht
      simpa only [← iteratedDerivWithin_succ'] using hbnd (j+1) (by omega) t ht)
    let A := fun t => a b + ∫ s in b..t, g s
    have dA (t : ℝ) : HasDerivAt A (g t) t :=
      (intervalIntegral.integral_hasDerivAt_right
        (hg.continuous.intervalIntegrable b t)
        (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt).const_add (a b)
    have deq : deriv A=g := funext (fun t => (dA t).deriv)
    have hA : ContDiff ℝ (n+1 : ℕ) A := by
      apply (contDiff_succ_iff_deriv (n := (n : ℕ))).mpr
      refine ⟨fun t => (dA t).differentiableAt,by simp,?_⟩
      rwa [deq]
    have hD : 1 ≤ 1+(d-b) := by linarith
    have hpow : 1 ≤ (1+(d-b))^n := one_le_pow₀ hD
    have hbase : K ≤ K*(1+(d-b))^n := by nlinarith
    refine ⟨A,hA,?_,?_⟩
    · intro t ht
      have hsub : Icc b t ⊆ Icc b c := Icc_subset_Icc le_rfl ht.2
      have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
        (ha.continuousOn.mono hsub) (f' := g) (fun x hx => ?_)
        (hg.continuous.intervalIntegrable b t)
      · dsimp [A]
        rw [hh]
        ring
      · have hxi : x ∈ Ioo b c := ⟨hx.1,hx.2.trans_le ht.2⟩
        have hdx := ha.differentiableOn (by norm_num) x (Ioo_subset_Icc_self hxi)
        rw [eqg (Ioo_subset_Icc_self hxi)]
        exact (hdx.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hxi.1 hxi.2)).hasDerivWithinAt
    · intro j hj t ht
      cases j with
      | zero =>
        have hab : |a b| ≤ K := by
          simpa only [iteratedDerivWithin_zero] using hbnd 0 (by omega) b ⟨le_rfl,hbc.le⟩
        have hgint : |∫ s in b..t, g s| ≤ K*(1+(d-b))^n*(t-b) := by
          have hh := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := b) (b := t) (C := K*(1+(d-b))^n) (f := g) (by
              intro x hx
              have hx' : x ∈ Icc b d := by
                rw [uIoc_of_le ht.1] at hx
                exact ⟨hx.1.le,hx.2.trans ht.2⟩
              simpa only [Real.norm_eq_abs,iteratedDeriv_zero] using gbnd 0 (Nat.zero_le n) x hx')
          simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] using hh
        simp only [iteratedDeriv_zero,A]
        calc
          |a b + ∫ s in b..t, g s| ≤ |a b|+|∫ s in b..t, g s| := abs_add_le _ _
          _ ≤ K+K*(1+(d-b))^n*(t-b) := add_le_add hab hgint
          _ ≤ K*(1+(d-b))^(n+1) := by
            rw [pow_succ]
            nlinarith [mul_le_mul_of_nonneg_left (show t-b ≤ d-b by linarith [ht.2])
              (mul_nonneg hK (pow_nonneg (by linarith : 0 ≤ 1+(d-b)) n))]
      | succ j =>
        rw [iteratedDeriv_succ',deq]
        exact (gbnd j (by omega) t ht).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (Nat.le_succ n)) hK)

end CriticalCollapse.Prio9
