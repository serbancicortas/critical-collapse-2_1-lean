module

public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

/-- Graph node RIIE1-D2SHARP (D64 §3.6): clip the saturation threshold to
the actual characteristic. Each nondegenerate segment lies in the corresponding
weight range. A degenerate segment has zero integral. -/
theorem retained_split_at_saturation {u b h Y : ℝ} (hu : u ≤ b) (hb : b < 0)
    (hh : 0 < h) (hY : 0 ≤ Y) :
    let c := max u (min b (-(Y^(1/h))))
    c ∈ Icc u b ∧
    (u < c → ∀ t ∈ Icc u c, Y ≤ (-t)^h) ∧
    (c < b → ∀ t ∈ Icc c b, (-t)^h ≤ Y) ∧
    ∀ f : ℝ → ℝ, ContinuousOn f (Icc u b) →
      (∫ t in u..b, f t) = (∫ t in u..c, f t) + ∫ t in c..b, f t := by
  intro c
  let s := Y^(1/h)
  have hs : 0 ≤ s := Real.rpow_nonneg hY _
  have hy : s^h = Y := by
    rw [show s = Y^(1/h) by rfl, ← Real.rpow_mul hY,
      show 1/h*h = 1 by field_simp, Real.rpow_one]
  have huc : u ≤ c := le_max_left _ _
  have hcb : c ≤ b := max_le hu (min_le_left _ _)
  refine ⟨⟨huc,hcb⟩,?_,?_,?_⟩
  · intro hc t ht
    have hcm : c ≤ -s := by
      rcases le_total u (min b (-s)) with hm | hm
      · change max u (min b (-s)) ≤ -s
        rw [max_eq_right hm]
        exact min_le_right _ _
      · have he : c = u := max_eq_left hm
        exact (hc.ne he.symm).elim
    have hts : t ≤ -s := ht.2.trans hcm
    rw [← hy]
    exact Real.rpow_le_rpow hs (by linarith) hh.le
  · intro hc t ht
    have hcut : -s ≤ c := by
      rcases le_total (-s) b with hs' | hs'
      · exact (le_min hs' le_rfl).trans (le_max_right _ _)
      · have he : min b (-s) = b := min_eq_left hs'
        exact (not_lt_of_ge (he ▸ le_max_right u (min b (-s))) hc).elim
    rw [← hy]
    exact Real.rpow_le_rpow (neg_pos.mpr (ht.2.trans_lt hb)).le (by linarith [ht.1]) hh.le
  · intro f hf
    have hleft : IntervalIntegrable f volume u c := (hf.mono (Icc_subset_Icc le_rfl hcb)).intervalIntegrable_of_Icc huc
    have hright : IntervalIntegrable f volume c b := (hf.mono (Icc_subset_Icc huc le_rfl)).intervalIntegrable_of_Icc hcb
    exact (intervalIntegral.integral_add_adjacent_intervals hleft hright).symm

/-- Graph node RIIE1-D2SHARP (D64 §3.6, J₄ V-free term):
the propagator ratio is at most one throughout the characteristic.
The incoming power loss is integrated directly across both ranges. -/
theorem retained_j4_pure {u b a Y loss : ℝ}
    (hu : u ≤ b) (hb : b < 0) (ha : 7/8 ≤ a)
    (hY : 0 ≤ Y) (hloss : loss ≤ 1/8) :
    let U := -u
    let h := a+2
    let K := fun t : ℝ => Real.sqrt ((-t)/U)*(((-t)^h+Y)/(U^h+Y))^2
    (∫ t in u..b, K t*(-t)^(a-2-loss)) ≤ 4*U^(a-1-loss) := by
  intro U h K
  have hU : 0 < U := neg_pos.mpr (hu.trans_lt hb)
  have hD : 0 < U^h+Y := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hU _) hY
  have ht (t : ℝ) (hm : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (hm.2.trans_lt hb)
  have hpow (q : ℝ) : ContinuousOn (fun t : ℝ => (-t)^q) (Icc u b) :=
    continuousOn_id.neg.rpow_const (fun t hm => Or.inl (ht t hm).ne')
  have hK : ContinuousOn K (Icc u b) :=
    (ContinuousOn.sqrt (continuousOn_id.neg.div_const U)).mul
      ((((hpow h).add continuousOn_const).div_const _).pow 2)
  have hUinv := Real.rpow_nonneg hU.le (-(1/2 : ℝ))
  let q := a-3/2-loss
  have hq : (1/4 : ℝ) ≤ q+1 := by dsimp only [q]; linarith
  calc
    _ ≤ ∫ t in u..b, U^(-(1/2 : ℝ))*(-t)^q := by
      refine intervalIntegral.integral_mono_on hu
        ((hK.mul (hpow _)).intervalIntegrable_of_Icc hu)
        ((continuousOn_const.mul (hpow _)).intervalIntegrable_of_Icc hu) ?_
      intro t hm
      have ht0 := ht t hm
      have hsU : -t ≤ U := neg_le_neg hm.1
      have hh : 0 ≤ h := by dsimp only [h]; linarith
      have hz : 0 ≤ ((-t)^h+Y)/(U^h+Y) :=
        div_nonneg (add_nonneg (Real.rpow_nonneg ht0.le _) hY) hD.le
      have hz' : ((-t)^h+Y)/(U^h+Y) ≤ 1 :=
        (div_le_one hD).mpr (add_le_add (Real.rpow_le_rpow ht0.le hsU hh) le_rfl)
      have hk : K t ≤ Real.sqrt ((-t)/U) := by
        simpa only [one_pow, mul_one] using
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz' 2) (Real.sqrt_nonneg ((-t)/U))
      calc
        _ ≤ Real.sqrt ((-t)/U)*(-t)^(a-2-loss) :=
          mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg ht0.le _)
        _ = _ := by
          rw [Real.sqrt_eq_rpow, Real.div_rpow ht0.le hU.le, Real.rpow_neg hU.le,
            show q = 1/2+(a-2-loss) by dsimp only [q]; ring, Real.rpow_add ht0]
          ring
    _ ≤ U^(-(1/2 : ℝ))*(U^(q+1)/(q+1)) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (negative_power_integral_upper (by linarith) hb.le) hUinv
    _ ≤ U^(-(1/2 : ℝ))*(4*U^(q+1)) := by
      apply mul_le_mul_of_nonneg_left _ hUinv
      apply (div_le_iff₀ (show 0 < q+1 by linarith)).mpr
      nlinarith only [mul_nonneg (Real.rpow_nonneg hU.le (q+1))
        (show 0 ≤ 4*(q+1)-1 by linarith)]
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hU, show -(1/2 : ℝ)+(q+1) = a-1-loss by
        dsimp only [q]; ring]

end CriticalCollapse.RiiEps
