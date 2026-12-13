module

public import CriticalCollapse.Proofs.BnChainE.BulkSequence
public import CriticalCollapse.Proofs.BnChainE.BulkBoundary

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- The source top-edge error in:
the sum of orders zero, one and two in the three-component l1
norm, with all derivatives within the same closed top interval. -/
noncomputable def bndTopError (I : Set ℝ)
    (f g : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 3,
    ‖bndL1FieldEquiv (iteratedDerivWithin j f I ξ-iteratedDerivWithin j g I ξ)‖

/-- Graph node BND-BULK, source suprema with eventual inputs
. Only late-index uniform errors
are needed. In particular, no all-index compactness, boundedness,
regularity or nonemptiness premise is added to the sequence. -/
theorem bndBulk_eventual_sup
    {P : Type*} {S : ℕ → Set P} {e : ℕ → P → ℝ}
    (he : ∀ n, ∀ p ∈ S n, 0 ≤ e n p)
    (hl : ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ S n, e n p < η) :
    (∀ n, 0 ≤ sSup ((e n) '' S n)) ∧
      (∀ᶠ n in atTop, ∀ p ∈ S n, e n p ≤ sSup ((e n) '' S n)) ∧
      Tendsto (fun n => sSup ((e n) '' S n)) atTop (𝓝 0) := by
  have hn (n : ℕ) : 0 ≤ sSup ((e n) '' S n) := by
    apply Real.sSup_nonneg
    rintro v ⟨p,hp,rfl⟩
    exact he n p hp
  refine ⟨hn,?_,?_⟩
  · filter_upwards [hl 1 zero_lt_one] with n hn p hp
    apply le_csSup _ (mem_image_of_mem _ hp)
    refine ⟨1,?_⟩
    rintro v ⟨q,hq,rfl⟩
    exact (hn q hq).le
  · rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hl (η/2) (by positivity)] with n hnp
    have hsup : sSup ((e n) '' S n) ≤ η/2 := by
      apply Real.sSup_le _ (by positivity)
      rintro v ⟨p,hp,rfl⟩
      exact (hnp p hp).le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn n)]
    linarith

/-- Graph node BND-BULK, actual top-edge l1 errors
. Convergence of the three data
jets implies convergence of their exact source sum; no mixed or
ingoing derivative of the top data is required. -/
theorem bndBulk_top_error_tendsto {I : Set ℝ}
    {f : ℕ → ℝ → ℝ × ℝ × ℝ} {g : ℝ → ℝ × ℝ × ℝ}
    (hjets : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (f n) I) (iteratedDerivWithin j g I) atTop I) :
    ∀ η > 0, ∀ᶠ n in atTop, ∀ ξ ∈ I, bndTopError I (f n) g ξ < η := by
  intro η hη
  have hh := (Filter.eventually_all (ι := Fin 3)).mpr (fun j =>
    (Metric.tendstoUniformlyOn_iff.mp (hjets j (by omega))) (η/18) (by positivity))
  filter_upwards [hh] with n hn ξ hξ
  have hb (j : Fin 3) :
      ‖bndL1FieldEquiv (iteratedDerivWithin j (f n) I ξ-iteratedDerivWithin j g I ξ)‖ < η/6 := by
    have H := hn j ξ hξ
    rw [dist_eq_norm] at H
    have he := (bndBulk_l1_field_comparison
      (iteratedDerivWithin j (f n) I ξ-iteratedDerivWithin j g I ξ)).2
    rw [norm_sub_rev] at H
    linarith
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  simp only [bndTopError,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  norm_num at h0 h1 h2 ⊢
  linarith

/-- Graph node BND-BULK, canonical beta from the source
near-centre and top errors.
The two suprema are exactly the source expression. All-index
nonnegativity and eventual boundary domination are derived,
and the resulting beta tends to zero. The analytic convergence
inputs are not labeled as complete predecessor exports. -/
theorem bndBulk_source_beta
    {N : ℕ → Set (ℝ × ℝ)} {I : Set ℝ}
    {W : ℕ → ℝ × ℝ →
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    {W₀ : ℝ × ℝ →
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    {f : ℕ → ℝ → ℝ × ℝ × ℝ} {g : ℝ → ℝ × ℝ × ℝ}
    (hnear : ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ N n, bndJetError (W n p) (W₀ p) < η)
    (hjets : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (f n) I) (iteratedDerivWithin j g I) atTop I) :
    let β := fun n => sSup ((fun p => bndJetError (W n p) (W₀ p)) '' N n)+
      sSup ((bndTopError I (f n) g) '' I)
    (∀ n, 0 ≤ β n) ∧
      (∀ᶠ n in atTop, ∀ p ∈ N n, bndJetError (W n p) (W₀ p) ≤ β n) ∧
      (∀ᶠ n in atTop, ∀ ξ ∈ I, bndTopError I (f n) g ξ ≤ β n) ∧
      Tendsto β atTop (𝓝 0) := by
  obtain ⟨hn,hnb,hnl⟩ := bndBulk_eventual_sup
    (fun n p _ => by unfold bndJetError; positivity) hnear
  obtain ⟨ht,htb,htl⟩ := bndBulk_eventual_sup
    (fun n ξ _ => by unfold bndTopError; positivity) (bndBulk_top_error_tendsto hjets)
  refine ⟨fun n => add_nonneg (hn n) (ht n),?_,?_,?_⟩
  · filter_upwards [hnb] with n hn p hp
    exact (hn p hp).trans (le_add_of_nonneg_right (ht n))
  · filter_upwards [htb] with n ht ξ hξ
    exact (ht ξ hξ).trans (le_add_of_nonneg_left (hn n))
  · simpa only [add_zero] using hnl.add htl

end CriticalCollapse.BnChainE
