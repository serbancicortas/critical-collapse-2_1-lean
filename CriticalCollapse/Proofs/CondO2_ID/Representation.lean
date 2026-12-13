module

public import CriticalCollapse.Proofs.O2Chain.IntegratingFactor
public import CriticalCollapse.Proofs.O2Chain.Algebra

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory O2Chain

set_option autoImplicit false

/-- The two terminal-value formulas in terms of the power and exponential factors.
The input is the Riccati equation for the horizontal trace on its closed interval. -/
theorem o2Id_terminalRepresentation {a b k : ℝ} {ξ q I : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (hq : ContinuousOn q (Icc a b))
    (hI : ContinuousOn I (Icc a b)) (hξb : ξ b = 1)
    (hξpos : ∀ s ∈ Icc a b, 0 < ξ s)
    (hξ : ∀ s ∈ Icc a b, HasDerivWithinAt ξ
      (ξ s * (-k / |s| + q s * (ξ s - 1) + I s)) (Icc a b) s) :
    let f := fun s => k / |s| - I s + q s
    let P := fun s => ∫ t in b..s, f t
    let y := fun s => (ξ s)⁻¹
    let E := fun s => Real.exp ((∫ t in s..b, I t) - ∫ t in s..b, q t)
    let x := |b| ^ (-k) * ∫ s in a..b, q s * |s| ^ k / E s
    (∀ s ∈ Icc a b, HasDerivWithinAt y (f s * y s - q s) (Icc a b) s ∧
      HasDerivWithinAt (fun t => y t * Real.exp (-P t))
        (-q s * Real.exp (-P s)) (Icc a b) s) ∧
    (ξ a)⁻¹ = (|b| / |a|) ^ k * E a +
      (∫ s in a..b, q s * (|s| / |a|) ^ k * (E a / E s)) ∧
    (∫ s in a..b, q s * ξ s) = Real.log (1 + x) := by
  intro f P y E x
  have hn (s : ℝ) (hs : s ∈ Icc a b) : s < 0 := hs.2.trans_lt hb
  have hpos (s : ℝ) (hs : s ∈ Icc a b) : 0 < |s| := abs_pos.mpr (hn s hs).ne
  have hf₀ : ContinuousOn (fun s : ℝ => k / |s|) (Icc a b) :=
    continuousOn_const.div continuous_abs.continuousOn (fun s hs => (hpos s hs).ne')
  have hf : ContinuousOn f (Icc a b) := (hf₀.sub hI).add hq
  have hPb : P b = 0 := intervalIntegral.integral_same
  have hP (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt P (f s) (Icc a b) s := by
    let _ : Fact (s ∈ Icc a b) := ⟨hs⟩
    have hInt := (hf.mono (Icc_subset_Icc_left hs.1 : Icc s b ⊆ Icc a b))
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (hInt.intervalIntegrable_of_Icc hs.2).symm
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hf s hs)
  have hy (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt y (f s * y s - q s) (Icc a b) s := by
    have h := (hξ s hs).inv (hξpos s hs).ne'
    have he := o2Id_reciprocalEquation (ξ s)
      (ξ s * (-k / |s| + q s * (ξ s - 1) + I s)) (k / |s|) (q s) (I s)
      (hξpos s hs).ne' (by rw [neg_div])
    rw [← he]
    exact h
  refine ⟨fun s hs => ⟨hy s hs, o2Id_integratingFactor_derivative (hy s hs) (hP s hs)⟩, ?_⟩
  have hyb : y b = 1 := by simp [y, hξb]
  have hprimitive (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ t in b..s, k / |t|) = k * (Real.log |b| - Real.log |s|) := by
    have hder (t : ℝ) (ht : t ∈ Icc s b) :
        HasDerivAt (fun z : ℝ => -(k * Real.log |z|)) (k / |t|) t := by
      have ht' : t < 0 := ht.2.trans_lt hb
      have he : (fun z : ℝ => -(k * Real.log z)) =ᶠ[nhds t]
          (fun z : ℝ => -(k * Real.log |z|)) := by
        filter_upwards [Iio_mem_nhds ht'] with z hz
        rw [abs_of_neg hz, Real.log_neg_eq_log]
      rw [abs_of_neg ht', div_neg]
      exact (((Real.hasDerivAt_log ht'.ne).const_mul k).neg.congr_of_eventuallyEq he.symm).congr_deriv
        (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hder t (by simpa only [uIcc_comm b s, uIcc_of_le hs.2] using ht))
      ((hf₀.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2).symm]
    ring
  have hExp (s : ℝ) (hs : s ∈ Icc a b) : Real.exp (P s) = (|b| / |s|) ^ k * E s := by
    have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
    have h₀ := ((hf₀.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs.2).symm
    have h₁ := ((hI.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs.2).symm
    have h₂ := ((hq.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs.2).symm
    dsimp only [P, f, E]
    rw [intervalIntegral.integral_add (h₀.sub h₁) h₂, intervalIntegral.integral_sub h₀ h₁,
      hprimitive s hs, intervalIntegral.integral_symm (μ := volume) b s (f := I),
      intervalIntegral.integral_symm (μ := volume) b s (f := q),
      Real.rpow_def_of_pos (div_pos (abs_pos.mpr hb.ne) (hpos s hs)),
      Real.log_div (abs_ne_zero.mpr hb.ne) (hpos s hs).ne', ← Real.exp_add]
    congr 1
    ring
  have hNegExp (s : ℝ) (hs : s ∈ Icc a b) :
      Real.exp (-P s) = |b| ^ (-k) * |s| ^ k / E s := by
    rw [Real.exp_neg, hExp s hs, Real.div_rpow (abs_nonneg b) (abs_nonneg s),
      Real.rpow_neg (abs_nonneg b)]
    have hb' := Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) k
    have hs' := Real.rpow_pos_of_pos (hpos s hs) k
    have he : 0 < E s := Real.exp_pos _
    field_simp [hb'.ne', hs'.ne', he.ne']
  have hInt : (∫ s in a..b, q s * Real.exp (-P s)) = x := by
    dsimp only [x]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro s hs
    dsimp only
    rw [hNegExp s hs]
    ring
  have hLog := o2Id_logIntegral hab hy hP hq
    (fun s hs => inv_pos.mpr (hξpos s hs)) hyb hPb
  have hLog' : (∫ s in a..b, q s * ξ s) = Real.log (1 + x) := by
    simpa only [y, div_inv_eq_mul, hInt] using hLog
  refine ⟨?_, hLog'⟩
  have hLinear := o2Id_linearRepresentation hab hy hP hq hyb hPb
  rw [mul_add, mul_one, ← intervalIntegral.integral_const_mul, hExp a ⟨le_rfl, hab⟩] at hLinear
  change y a = _
  rw [hLinear]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro s hs
  dsimp only
  rw [hNegExp s hs, Real.div_rpow (abs_nonneg b) (abs_nonneg a),
    Real.div_rpow (abs_nonneg s) (abs_nonneg a), Real.rpow_neg (abs_nonneg b)]
  field_simp [(Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) k).ne']

end CriticalCollapse.Cond
