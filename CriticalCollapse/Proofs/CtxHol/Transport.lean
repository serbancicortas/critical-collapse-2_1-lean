module

public import CriticalCollapse.Proofs.Ext.Gronwall
public import CriticalCollapse.Proofs.ZClass.Basic

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral

/-- Graph node CTX-HOL: a continuous scalar transport
unknown obeying a linear integral inequality has a bound uniform in its parameter.
The forcing bound is integrated before applying the landed integral Gronwall theorem. -/
theorem ctxHol_transport_bound {a b K B S : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (h : ∀ t ∈ Icc a b,
      f t ≤ S + ∫ s in a..t, (K * f s + B)) :
    ∀ t ∈ Icc a b, f t ≤ (S + (b - a) * B) * Real.exp (K * (t - a)) := by
  apply Ext.gronwall_integral_const hf hK
  intro t ht
  have hi : IntervalIntegrable (fun s => K * f s) volume a t :=
    (continuousOn_const.mul (hf.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have he := h t ht
  rw [integral_add hi intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at he
  have hlen : (t - a) * B ≤ (b - a) * B :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hB
  linarith

/-- Graph node CTX-HOL: Gronwall is applied to each
continuous pair quotient, without assuming any finite transverse Holder seminorm. -/
theorem ctxHol_pair_bound {a b K B E d γ : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : 0 < d) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (h : ∀ t ∈ Icc a b,
      |f t - g t| ≤ E * d ^ γ +
        ∫ s in a..t, (K * |f s - g s| + B * d ^ γ)) :
    ∀ t ∈ Icc a b,
      |f t - g t| ≤ (E + (b - a) * B) * Real.exp (K * (t - a)) * d ^ γ := by
  intro t ht
  have hp : 0 < d ^ γ := Real.rpow_pos_of_pos hd γ
  have hmain := ctxHol_transport_bound ((hf.sub hg).abs) hK (mul_nonneg hB hp.le) h t ht
  calc |f t - g t| ≤ (E * d ^ γ + (b - a) * (B * d ^ γ)) *
      Real.exp (K * (t - a)) := hmain
    _ = _ := by ring

/-- Graph node CTX-HOL: coordinate Holder estimates
combine along two legs into a Euclidean Holder estimate with an exponent-uniform constant. -/
theorem ctxHol_two_legs {I J : Set ℝ} {f : ℝ × ℝ → ℝ} {γ H V : ℝ}
    (hγ : 0 ≤ γ) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hu : ∀ u ∈ I, ∀ u' ∈ I, ∀ v ∈ J,
      |f (u, v) - f (u', v)| ≤ H * |u - u'| ^ γ)
    (hv : ∀ u ∈ I, ∀ v ∈ J, ∀ v' ∈ J,
      |f (u, v) - f (u, v')| ≤ V * |v - v'| ^ γ) :
    ∀ p ∈ I ×ˢ J, ∀ q ∈ I ×ˢ J,
      |f p - f q| ≤ (H + V) * ZClass.zDist p q ^ γ := by
  intro p hp q hq
  calc |f p - f q| ≤ |f p - f (q.1, p.2)| + |f (q.1, p.2) - f q| :=
        abs_sub_le _ _ _
    _ ≤ H * |p.1 - q.1| ^ γ + V * |p.2 - q.2| ^ γ :=
        add_le_add (hu p.1 hp.1 q.1 hq.1 p.2 hp.2)
          (hv q.1 hq.1 p.2 hp.2 q.2 hq.2)
    _ ≤ H * ZClass.zDist p q ^ γ + V * ZClass.zDist p q ^ γ :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (ZClass.abs_fst_sub_le_zDist p q) hγ) hH)
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (ZClass.abs_snd_sub_le_zDist p q) hγ) hV)
    _ = _ := by ring

/-- Graph node CTX-HOL: on intervals of length at most one,
a Lipschitz estimate gives every Holder exponent at most one with the same constant. -/
theorem ctxHol_lipschitz_to_holder {x y γ L : ℝ}
    (hγ : γ ≤ 1) (hL : 0 ≤ L) (hxy : |x - y| ≤ 1) :
    L * |x - y| ≤ L * |x - y| ^ γ := by
  apply mul_le_mul_of_nonneg_left _ hL
  by_cases hz : |x - y| = 0
  · rw [hz]
    exact Real.rpow_nonneg le_rfl _
  · calc |x - y| = |x - y| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |x - y| ^ γ := Real.rpow_le_rpow_of_exponent_ge
        (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)) hxy hγ

/-- Graph node CTX-HOL: pair estimates give an actual
finite two-dimensional seminorm after taking the supremum. -/
theorem ctxHol_holderSemi_two_legs {I J : Set ℝ} {f : ℝ × ℝ → ℝ} {γ H V : ℝ}
    (hγ : 0 ≤ γ) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hu : ∀ u ∈ I, ∀ u' ∈ I, ∀ v ∈ J,
      |f (u, v) - f (u', v)| ≤ H * |u - u'| ^ γ)
    (hv : ∀ u ∈ I, ∀ v ∈ J, ∀ v' ∈ J,
      |f (u, v) - f (u, v')| ≤ V * |v - v'| ^ γ) :
    ZClass.holderSemi γ (I ×ˢ J) f ≤ ENNReal.ofReal (H + V) := by
  apply ZClass.holderSemi_le_ofReal
  intro p hp q hq _
  exact ctxHol_two_legs hγ hH hV hu hv p hp q hq

end CriticalCollapse.CtxHol
