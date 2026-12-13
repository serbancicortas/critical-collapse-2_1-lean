module

public import CriticalCollapse.Proofs.MgEndB.PsiEnergies

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mgp282

/-- L162: the six-term parametric source constant.
c1 and c4 are derived from the supplied constants, rather than independently
maximized on a compact remainder. This definition is a source scalar quantity. -/
noncomputable def psiSourceConstant (Λ δ ρ A At E S L R : ℝ) : ℝ :=
  let c1 := 4 * (A + At) / (δ * Real.sqrt ρ)
  let c4 := |Λ| * c1 * E / 2
  8 * (3 + A ^ 2) ^ 2 * (A + At) ^ 2 * c4 ^ 2 * L * R ^ (3 + ρ) +
  96 * |Λ| ^ 2 * (A + At) ^ 4 / δ ^ 2 * L * R ^ (3 + ρ) * E ^ 2 +
  108 * c4 ^ 2 * L * R ^ 5 * S + 60 * c4 ^ 2 * L * R ^ 5 * E ^ 2 +
  60 * |Λ| ^ 2 * (1 + A ^ 2) ^ 2 * A ^ 2 / δ ^ 2 * c4 ^ 2 * L * R ^ 7 +
  240 * |Λ| ^ 2 / δ ^ 2 * c4 ^ 2 * L * R ^ 9 * S

/-- L162: the source constant is nonnegative for
nonnegative slice bound, time length and outer radius. No smallness is used. -/
theorem psiSourceConstant_nonneg {Λ δ ρ A At E S L R : ℝ}
    (hS : 0 ≤ S) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    0 ≤ psiSourceConstant Λ δ ρ A At E S L R := by
  unfold psiSourceConstant
  positivity

/-- Step 3 L204: on each full radial slice, the Ψ²
source term is lower order and bounded by `R^5 E^2`. The initial radius may
be any cutoff in the slice. The H2 input is the actual `∫ r (∂r w)^2`. -/
theorem psi_source_slice_lower_order {U : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ}
    {s ε b R E : ℝ} (hε : 0 ≤ ε) (hεb : ε ≤ b) (hbR : b ≤ R)
    (hc : ContinuousOn (fun y => CriticalCollapse.partialV U w (s,y)) (Icc 0 b))
    (hH2 : (∫ y in (0 : ℝ)..b, y * CriticalCollapse.partialV U w (s,y) ^ 2) ≤ E ^ 2) :
    (∫ y in ε..b, y ^ 3 * psi U w (s,y) ^ 2) ≤ R ^ 5 * E ^ 2 := by
  let f : ℝ → ℝ := fun y => CriticalCollapse.partialV U w (s,y)
  have hb0 : 0 ≤ b := hε.trans hεb
  have hR0 : 0 ≤ R := hb0.trans hbR
  have hfc : ContinuousOn f (Icc 0 b) := hc
  have hf1 : IntervalIntegrable (fun y => y * f y ^ 2) volume 0 b :=
    (continuousOn_id.mul (hfc.pow 2)).intervalIntegrable_of_Icc hb0
  have hf6 : IntervalIntegrable (fun y => y ^ 6 * f y ^ 2) volume 0 b :=
    ((continuousOn_id.pow 6).mul (hfc.pow 2)).intervalIntegrable_of_Icc hb0
  have hsub : uIcc ε b ⊆ uIcc 0 b := by
    rw [uIcc_of_le hεb,uIcc_of_le hb0]
    exact Icc_subset_Icc_left hε
  have hid : ∀ y ∈ uIcc ε b, y ^ 3 * psi U w (s,y) ^ 2 = y ^ 6 * f y ^ 2 := by
    intro y hy
    rw [uIcc_of_le hεb] at hy
    have hy0 : 0 ≤ y := hε.trans hy.1
    have hp : (y ^ (3 / 2 : ℝ)) ^ 2 = y ^ 3 := by
      rw [← Real.rpow_mul_natCast hy0]
      norm_num
    dsimp only [psi,f]
    rw [mul_pow,hp]
    ring
  rw [intervalIntegral.integral_congr hid]
  have hmono : (∫ y in ε..b, y ^ 6 * f y ^ 2) ≤
      ∫ y in ε..b, R ^ 5 * (y * f y ^ 2) := by
    apply intervalIntegral.integral_mono_on hεb (hf6.mono_set hsub)
      ((hf1.const_mul (R ^ 5)).mono_set hsub)
    intro y hy
    have hy0 : 0 ≤ y := hε.trans hy.1
    have hyR : y ≤ R := hy.2.trans hbR
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hyR 5)
      (mul_nonneg hy0 (sq_nonneg (f y)))
    nlinarith only [hh]
  rw [intervalIntegral.integral_const_mul] at hmono
  have hsmall : (∫ y in ε..b, y * f y ^ 2) ≤ ∫ y in (0 : ℝ)..b, y * f y ^ 2 := by
    apply intervalIntegral.integral_mono_interval hε hεb le_rfl _ hf1
    exact ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy =>
      mul_nonneg hy.1.le (sq_nonneg (f y)))
  exact hmono.trans (mul_le_mul_of_nonneg_left (hsmall.trans hH2) (pow_nonneg hR0 5))

/-- Step 3 L204: integration in Bondi time gives
the precise additive `R^5 L E^2` contribution, independent of the cutoff.
Integrability here follows from the source cutoff regularity when instantiated. -/
theorem psi_source_time_lower_order {U : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ}
    {b : ℝ → ℝ} {ε R E L : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hr : ∀ s ∈ Icc 0 L, ε ≤ b s ∧ b s ≤ R)
    (hc : ∀ s ∈ Icc 0 L,
      ContinuousOn (fun y => CriticalCollapse.partialV U w (s,y)) (Icc 0 (b s)))
    (hH2 : ∀ s ∈ Icc 0 L,
      (∫ y in (0 : ℝ)..b s, y * CriticalCollapse.partialV U w (s,y) ^ 2) ≤ E ^ 2)
    (hi : IntervalIntegrable (fun s => ∫ y in ε..b s, y ^ 3 * psi U w (s,y) ^ 2) volume 0 L) :
    (∫ s in (0 : ℝ)..L, ∫ y in ε..b s, y ^ 3 * psi U w (s,y) ^ 2) ≤ R ^ 5 * L * E ^ 2 := by
  have hh := intervalIntegral.integral_mono_on hL hi
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => R ^ 5 * E ^ 2) volume 0 L)
    (fun s hs => psi_source_slice_lower_order hε (hr s hs).1 (hr s hs).2 (hc s hs) (hH2 s hs))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
  nlinarith only [hh]

/-- Step 3 L203: the remaining `r^5 (∂r Ψ)^2`
source term becomes the weighted slice density with multiplier `R^(5+σ)`.
No radius or time smallness is required. -/
theorem psi_source_slice_density {g : ℝ → ℝ} {ε b R σ : ℝ}
    (hε : 0 < ε) (hεb : ε ≤ b) (hbR : b ≤ R) (hσ : 0 ≤ σ)
    (hc : ContinuousOn g (Icc ε b)) :
    (∫ y in ε..b, y ^ 5 * g y ^ 2) ≤
      R ^ (5 + σ) * ∫ y in ε..b, y ^ (-σ) * g y ^ 2 := by
  have hp : ContinuousOn (fun y : ℝ => y ^ (-σ)) (Icc ε b) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (hε.trans_le hy.1).ne')
  have hf : IntervalIntegrable (fun y => y ^ 5 * g y ^ 2) volume ε b :=
    ((continuousOn_id.pow 5).mul (hc.pow 2)).intervalIntegrable_of_Icc hεb
  have hi : IntervalIntegrable (fun y => y ^ (-σ) * g y ^ 2) volume ε b :=
    (hp.mul (hc.pow 2)).intervalIntegrable_of_Icc hεb
  have hh := intervalIntegral.integral_mono_on hεb hf (hi.const_mul (R ^ (5 + σ)))
    (fun y hy => ?_)
  swap
  · have hy0 : 0 < y := hε.trans_le hy.1
    have hyR : y ≤ R := hy.2.trans hbR
    have he : y ^ 5 = y ^ (5 + σ) * y ^ (-σ) := by
      rw [← Real.rpow_add hy0]
      norm_num
    rw [he]
    have hm := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hy0.le hyR (by linarith : 0 ≤ 5 + σ))
      (mul_nonneg (Real.rpow_nonneg hy0.le (-σ)) (sq_nonneg (g y)))
    nlinarith only [hm]
  simpa only [intervalIntegral.integral_const_mul] using hh

/-- Step 3 L203: integrating the slice density in
time produces the exact `R^(5+σ) ∫ S` contribution to the consumer corollary. -/
theorem psi_source_time_density {g : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {ε R σ L : ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hr : ∀ s ∈ Icc 0 L, ε ≤ b s ∧ b s ≤ R)
    (hc : ∀ s ∈ Icc 0 L, ContinuousOn (fun y => g (s,y)) (Icc ε (b s)))
    (hi5 : IntervalIntegrable (fun s => ∫ y in ε..b s, y ^ 5 * g (s,y) ^ 2) volume 0 L)
    (hiσ : IntervalIntegrable (fun s => ∫ y in ε..b s, y ^ (-σ) * g (s,y) ^ 2) volume 0 L) :
    (∫ s in (0 : ℝ)..L, ∫ y in ε..b s, y ^ 5 * g (s,y) ^ 2) ≤
      R ^ (5 + σ) * ∫ s in (0 : ℝ)..L, ∫ y in ε..b s, y ^ (-σ) * g (s,y) ^ 2 := by
  have hh := intervalIntegral.integral_mono_on hL hi5 (hiσ.const_mul (R ^ (5 + σ)))
    (fun s hs => psi_source_slice_density hε (hr s hs).1 (hr s hs).2 hσ (hc s hs))
  simpa only [intervalIntegral.integral_const_mul] using hh

end CriticalCollapse.MgEndB
