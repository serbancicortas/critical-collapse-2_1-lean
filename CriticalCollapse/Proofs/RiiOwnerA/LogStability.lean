module

public import CriticalCollapse.Proofs.Rii283.SliceIntegrals
public import CriticalCollapse.Proofs.A3g306.Main

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1675–1684):
integrating an additive O(|u|^(1-alpha)) logarithmic derivative error gives
O(|u|^(2-alpha)), including a collapsed integration interval. -/
lemma log_error_integral_bound {a s β B : ℝ} {f f' : ℝ → ℝ}
    (has : a ≤ s) (hs : s < 0) (hβ : 0 < β) (hB : 0 ≤ B)
    (hf : ContinuousOn f (Icc a s)) (hf' : ContinuousOn f' (Icc a s))
    (hd : ∀ t ∈ Icc a s, HasDerivWithinAt f (f' t) (Icc a s) t)
    (hb : ∀ t ∈ Icc a s, |f' t| ≤ B * |t| ^ (β - 1)) :
    |f a - f s| ≤ B / β * |a| ^ β := by
  have hi := hf'.intervalIntegrable_of_Icc (μ := volume) has
  have he : (∫ t in a..s, f' t) = f s - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le has hf
      (fun t ht => (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hi
  have hk : ContinuousOn (fun t : ℝ => |t| ^ (β - 1)) (Icc a s) :=
    continuous_abs.continuousOn.rpow_const (fun t ht =>
      Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hs).ne))
  have hm := intervalIntegral.integral_mono_on has hi.abs
    ((hk.const_mul B).intervalIntegrable_of_Icc has) hb
  have hp : (∫ t in a..s, |t| ^ (β - 1)) ≤ |a| ^ β / β := by
    simpa only [show -(1 - β) = β - 1 by ring, show 1 - (1 - β) = β by ring] using
      Rii283.negative_power_integral_le (q := 1 - β) (by linarith) has hs
  calc
    |f a - f s| = |∫ t in a..s, f' t| := by rw [he, abs_sub_comm]
    _ ≤ ∫ t in a..s, |f' t| := intervalIntegral.abs_integral_le_integral_abs has
    _ ≤ ∫ t in a..s, B * |t| ^ (β - 1) := hm
    _ = B * ∫ t in a..s, |t| ^ (β - 1) := intervalIntegral.integral_const_mul ..
    _ ≤ B * (|a| ^ β / β) := mul_le_mul_of_nonneg_left hp hB
    _ = B / β * |a| ^ β := by ring

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1678–1688):
logarithmic stability with the boundary error retained, converted into the
source relative asymptotic under its explicit smallness condition. -/
lemma relative_error_of_log_derivative {a s β B A : ℝ} {h ha d : ℝ → ℝ}
    (has : a ≤ s) (hs : s < 0) (hβ : 0 < β) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hh : ∀ t ∈ Icc a s, 0 < h t) (hha : ∀ t ∈ Icc a s, 0 < ha t)
    (hc : ContinuousOn (fun t => Real.log (h t / ha t)) (Icc a s))
    (hdc : ContinuousOn d (Icc a s))
    (hd : ∀ t ∈ Icc a s, HasDerivWithinAt (fun t => Real.log (h t / ha t)) (d t) (Icc a s) t)
    (hb : ∀ t ∈ Icc a s, |d t| ≤ B * |t| ^ (β - 1))
    (hboundary : |Real.log (h s / ha s)| ≤ A * |s| ^ β)
    (hsmall : (A + B / β) * |a| ^ β ≤ 1) :
    |Real.log (h a / ha a)| ≤ (A + B / β) * |a| ^ β ∧
    ∃ e : ℝ, |e| ≤ (2 * (A + B / β)) * |a| ^ β ∧ h a = ha a * (1 + e) := by
  have hpow : |s| ^ β ≤ |a| ^ β := by
    apply Real.rpow_le_rpow (abs_nonneg s) _ hβ.le
    rw [abs_of_neg hs, abs_of_neg (has.trans_lt hs)]
    linarith
  have he := log_error_integral_bound has hs hβ hB hc hdc hd hb
  have hlog : |Real.log (h a / ha a)| ≤ (A + B / β) * |a| ^ β := by
    calc
      _ = |(Real.log (h a / ha a) - Real.log (h s / ha s)) + Real.log (h s / ha s)| := by ring_nf
      _ ≤ |Real.log (h a / ha a) - Real.log (h s / ha s)| + |Real.log (h s / ha s)| := abs_add_le ..
      _ ≤ B / β * |a| ^ β + A * |s| ^ β := add_le_add he hboundary
      _ ≤ (A + B / β) * |a| ^ β := by nlinarith [mul_le_mul_of_nonneg_left hpow hA]
  refine ⟨hlog, Real.exp (Real.log (h a / ha a)) - 1, ?_, ?_⟩
  · have H := A3g306.abs_exp_sub_one_le_two_mul hlog hsmall
    simpa only [mul_assoc] using H
  · have hpos := div_pos (hh a ⟨le_rfl, has⟩) (hha a ⟨le_rfl, has⟩)
    rw [Real.exp_log hpos]
    field_simp [(hha a ⟨le_rfl, has⟩).ne']
    ring

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1675–1676):
the exact logarithmic outgoing-radius equation, using the frozen within-domain
derivative and the undivided radius wave equation. -/
lemma outgoing_log_derivative {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : partialV D r p ≠ 0) :
    partialU D (fun q => Real.log (partialV D r q)) p =
      Λ / 2 * Model2.renormLapse D Ω2 r p * r p := by
  have hr : ContDiffOn ℝ 2 r D := hSol.2.2.2.1.of_le (by norm_num)
  have hd := DoubleNull.differentiableWithinAt_partialV hr hSol.2.1 hp
  have hl := (Real.hasDerivAt_log hv).comp_hasFDerivWithinAt p hd.hasFDerivWithinAt
  have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) (hl.fderivWithin (hSol.2.1 p hp))
  have hw := (hSol.2.2.2.2.2.2 p hp).2.1
  simp only [Function.comp_def] at he
  change partialU D (fun q => Real.log (partialV D r q)) p = _ at he
  rw [he]
  unfold Model2.renormLapse
  change (partialV D r p)⁻¹ * partialU D (partialV D r) p = _
  field_simp [hv]
  nlinarith only [hw]

end CriticalCollapse.RiiOwnerA
