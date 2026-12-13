module

public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set DoubleNull

/-- The outgoing negative power coordinate of source L.2561 and
RR64B-CLOSE section 3: exponent `p = 1/(2*n_epsilon)` gives V^epsilon.
Its domain here is the negative half line, away from the integrality
condition at zero. -/
noncomputable def negativePowerChart (p t : ℝ) : ℝ := -(-t)^p

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
real-parameter chart component (RR64B-CLOSE section 3): the actual
power chart is smooth to every finite order on the negative half line. -/
theorem negativePowerChart_contDiffOn (p : ℝ) (k : ℕ) :
    ContDiffOn ℝ k (negativePowerChart p) (Iio 0) := by
  exact (contDiffOn_id.neg.rpow_const_of_ne
    (fun t ht => (neg_pos.mpr ht).ne')).neg

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
real-parameter chart component: its derivative is the positive source
Jacobian at every negative point, with no integer exponent restriction. -/
theorem negativePowerChart_hasDerivAt {p t : ℝ} (ht : t < 0) :
    HasDerivAt (negativePowerChart p) (p*(-t)^(p-1)) t := by
  unfold negativePowerChart
  convert ((((hasDerivAt_id t).neg).rpow_const
    (p := p) (Or.inl (neg_pos.mpr ht).ne')).neg) using 1
  · rfl
  · simp only [Pi.neg_apply, id_eq]
    ring

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
real-parameter chart component: the inverse power coordinate is explicit
on the full negative domain, rather than assumed as chart data. -/
theorem negativePowerChart_inverse {p t : ℝ} (hp : p ≠ 0) (ht : t < 0) :
    negativePowerChart p⁻¹ (negativePowerChart p t) = t := by
  simp only [negativePowerChart, neg_neg]
  rw [← Real.rpow_mul (neg_pos.mpr ht).le, mul_inv_cancel₀ hp, Real.rpow_one, neg_neg]

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
real-parameter chart component (RIIE1-CLOSE section 3.2): the power
coordinate and its explicit inverse form an increasing C^k
diffeomorphism of negative half lines for every positive real exponent. -/
theorem negativePowerChart_diffeomorphism {p : ℝ} (hp : 0 < p) (k : ℕ) :
    IsIncrDiffeoOn k (negativePowerChart p) (negativePowerChart p⁻¹)
      (Iio 0) (Iio 0) where
  ordConnected := ordConnected_Iio
  ordConnected' := ordConnected_Iio
  nontrivial := ⟨-2, by norm_num, -1, by norm_num, by norm_num⟩
  mapsTo := fun t ht => neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr ht) _)
  mapsTo_inv := fun t ht => neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr ht) _)
  leftInvOn := fun t ht => negativePowerChart_inverse hp.ne' ht
  rightInvOn := fun t ht => by
    simpa only [inv_inv] using negativePowerChart_inverse (inv_ne_zero hp.ne') ht
  contDiffOn := negativePowerChart_contDiffOn p k
  contDiffOn_inv := negativePowerChart_contDiffOn p⁻¹ k
  strictMonoOn := by
    apply strictMonoOn_of_deriv_pos (convex_Iio 0)
      (negativePowerChart_contDiffOn p 1).continuousOn
    intro t ht
    have ht0 : t ∈ Iio (0 : ℝ) := interior_subset ht
    rw [(negativePowerChart_hasDerivAt ht0).deriv]
    exact mul_pos hp (Real.rpow_pos_of_pos (neg_pos.mpr ht0) _)

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
real-parameter chart component: the actual image of any negative-v
physical domain is a null reparametrisation at arbitrary finite order.
No image or inverse identity is an additional premise. -/
theorem negativePowerChart_nullReparam {p : ℝ} {D : Set (ℝ × ℝ)}
    (hp : 0 < p) (hD : ∀ q ∈ D, q.2 < 0) (k : ℕ) :
    IsNullReparam k id id (negativePowerChart p) (negativePowerChart p⁻¹)
      univ univ (Iio 0) (Iio 0) D
      ((fun q : ℝ × ℝ => (q.1,negativePowerChart p q.2)) '' D) where
  hf := {
    ordConnected := ordConnected_univ
    ordConnected' := ordConnected_univ
    nontrivial := nontrivial_univ
    mapsTo := fun _ _ => mem_univ _
    mapsTo_inv := fun _ _ => mem_univ _
    leftInvOn := fun _ _ => rfl
    rightInvOn := fun _ _ => rfl
    contDiffOn := contDiffOn_id
    contDiffOn_inv := contDiffOn_id
    strictMonoOn := strictMono_id.strictMonoOn _ }
  hg := negativePowerChart_diffeomorphism hp k
  sub := fun q hq => ⟨mem_univ _,hD q hq⟩
  image := rfl

end CriticalCollapse.EpsChainB
