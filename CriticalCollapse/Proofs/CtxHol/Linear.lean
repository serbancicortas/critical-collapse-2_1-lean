module

public import CriticalCollapse.Proofs.CtxHol.Transport

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral

/-- Graph node CTX-HOL: the difference of two
linear transport right-hand sides splits into the unknown difference and coefficient
and forcing differences. This is the algebra behind the per-pair inequality. -/
theorem ctxHol_affine_difference {A A' B B' f g K L M T d : ℝ}
    (hA : |A| ≤ K) (hf : |g| ≤ T)
    (hAd : |A - A'| ≤ L * d) (hBd : |B - B'| ≤ M * d) :
    |(A * f + B) - (A' * g + B')| ≤ K * |f - g| + (L * T + M) * d := by
  have he : (A * f + B) - (A' * g + B') =
      A * (f - g) + (A - A') * g + (B - B') := by ring
  rw [he]
  calc |A * (f - g) + (A - A') * g + (B - B')|
      ≤ |A * (f - g) + (A - A') * g| + |B - B'| := abs_add_le _ _
    _ ≤ |A * (f - g)| + |(A - A') * g| + |B - B'| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ K * |f - g| + (L * d) * T + M * d := by
      simp only [abs_mul]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
        (mul_le_mul hAd hf (abs_nonneg _) ((abs_nonneg _).trans hAd))) hBd
    _ = _ := by ring

/-- Graph node CTX-HOL: a linear Volterra identity gives
the top-order sup bound, before any Holder finiteness has been established. -/
theorem ctxHol_linear_sup {a b K B S : ℝ} {f A R : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hR : ContinuousOn R (Icc a b)) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hAb : ∀ t ∈ Icc a b, |A t| ≤ K) (hRb : ∀ t ∈ Icc a b, |R t| ≤ B)
    (hedge : |f a| ≤ S)
    (heq : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, (A s * f s + R s)) :
    ∀ t ∈ Icc a b,
      |f t| ≤ (S + (b - a) * B) * Real.exp (K * (t - a)) := by
  apply ctxHol_transport_bound hf.abs hK hB
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hAc := hA.mono hsub
  have hfc := hf.mono hsub
  have hRc := hR.mono hsub
  calc |f t| = |f a + ∫ s in a..t, (A s * f s + R s)| := by rw [heq t ht]
    _ ≤ |f a| + |∫ s in a..t, (A s * f s + R s)| := abs_add_le _ _
    _ ≤ S + ∫ s in a..t, |A s * f s + R s| :=
      add_le_add hedge (intervalIntegral.abs_integral_le_integral_abs ht.1)
    _ ≤ S + ∫ s in a..t, (K * |f s| + B) := by
      apply add_le_add le_rfl
      apply intervalIntegral.integral_mono_on ht.1
      · exact ((hAc.mul hfc).add hRc).abs.intervalIntegrable_of_Icc ht.1
      · exact (continuousOn_const.mul hfc.abs |>.add continuousOn_const).intervalIntegrable_of_Icc ht.1
      · intro s hs
        calc |A s * f s + R s| ≤ |A s * f s| + |R s| := abs_add_le _ _
          _ ≤ K * |f s| + B := by
            rw [abs_mul]
            exact add_le_add (mul_le_mul_of_nonneg_right (hAb s (hsub hs)) (abs_nonneg _))
              (hRb s (hsub hs))

/-- Graph node CTX-HOL: continuous solutions of two
linear Volterra identities satisfy the pairwise Holder estimate. No supremum of
pair quotients is assumed finite. The constant is independent of the pair and exponent. -/
theorem ctxHol_linear_pair {a b K L M T E d γ : ℝ} {f g A C B R : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hA : ContinuousOn A (Icc a b)) (hC : ContinuousOn C (Icc a b))
    (hB : ContinuousOn B (Icc a b)) (hR : ContinuousOn R (Icc a b))
    (hd : 0 < d) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hAb : ∀ t ∈ Icc a b, |A t| ≤ K) (hgb : ∀ t ∈ Icc a b, |g t| ≤ T)
    (hAd : ∀ t ∈ Icc a b, |A t - C t| ≤ L * d ^ γ)
    (hBd : ∀ t ∈ Icc a b, |B t - R t| ≤ M * d ^ γ)
    (hedge : |f a - g a| ≤ E * d ^ γ)
    (heqf : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, (A s * f s + B s))
    (heqg : ∀ t ∈ Icc a b, g t = g a + ∫ s in a..t, (C s * g s + R s)) :
    ∀ t ∈ Icc a b,
      |f t - g t| ≤ (E + (b - a) * (L * T + M)) *
        Real.exp (K * (t - a)) * d ^ γ := by
  apply ctxHol_pair_bound hf hg hd hK (by positivity)
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hfc := hf.mono hsub
  have hgc := hg.mono hsub
  have hAc := hA.mono hsub
  have hCc := hC.mono hsub
  have hBc := hB.mono hsub
  have hRc := hR.mono hsub
  have hif : IntervalIntegrable (fun s => A s * f s + B s) volume a t :=
    ((hAc.mul hfc).add hBc).intervalIntegrable_of_Icc ht.1
  have hig : IntervalIntegrable (fun s => C s * g s + R s) volume a t :=
    ((hCc.mul hgc).add hRc).intervalIntegrable_of_Icc ht.1
  have hi : f t - g t = f a - g a +
      ∫ s in a..t, ((A s * f s + B s) - (C s * g s + R s)) := by
    rw [integral_sub hif hig, heqf t ht, heqg t ht]
    ring
  rw [hi]
  calc |f a - g a + ∫ s in a..t, ((A s * f s + B s) - (C s * g s + R s))|
      ≤ |f a - g a| + |∫ s in a..t, ((A s * f s + B s) - (C s * g s + R s))| :=
      abs_add_le _ _
    _ ≤ E * d ^ γ + ∫ s in a..t, |(A s * f s + B s) - (C s * g s + R s)| :=
      add_le_add hedge (intervalIntegral.abs_integral_le_integral_abs ht.1)
    _ ≤ E * d ^ γ + ∫ s in a..t, (K * |f s - g s| + (L * T + M) * d ^ γ) := by
      apply add_le_add le_rfl
      apply integral_mono_on ht.1
      · exact (((hAc.mul hfc).add hBc).sub ((hCc.mul hgc).add hRc)).abs.intervalIntegrable_of_Icc ht.1
      · exact ((continuousOn_const.mul (hfc.sub hgc).abs).add continuousOn_const).intervalIntegrable_of_Icc ht.1
      · intro s hs
        exact ctxHol_affine_difference (hAb s (hsub hs)) (hgb s (hsub hs))
          (hAd s (hsub hs)) (hBd s (hsub hs))

end CriticalCollapse.CtxHol
