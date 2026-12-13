module

public import CriticalCollapse.Proofs.Ext.Gronwall

@[expose] public section
namespace CriticalCollapse.P51x289
open Set MeasureTheory

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-du,
intermediate for the last sentence at main-2026-12-04.tex L2272: a finite
triangular integral inequality closes with a uniform coefficient. Applied to
the normalized absolute mixed jets, p=3/2 gives the printed V exponent.
Deriving the displayed integral inequality L2267–2271 from the source
commuted PDE is a separate obligation; it is not asserted by this helper. -/
theorem triangular_gronwall {k : ℕ} {T A B p : ℝ} {f : ℕ → ℝ → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hf : ∀ i < k, ContinuousOn (f i) (Icc 0 T))
    (hfpos : ∀ i < k, ∀ t ∈ Icc 0 T, 0 ≤ f i t)
    (htri : ∀ i < k, ∀ t ∈ Icc 0 T,
      f i t ≤ A*t^p+B*(∫ s in 0..t, ∑ j ∈ Finset.range (i+1), f j s)) :
    ∀ i < k, ∀ t ∈ Icc 0 T,
      f i t ≤ ((k:ℝ)*A*Real.exp (B*(k:ℝ)*T))*t^p := by
  let S := fun t => ∑ j ∈ Finset.range k, f j t
  have hSc : ContinuousOn S (Icc 0 T) :=
    continuousOn_finsetSum _ (fun i hi => hf i (Finset.mem_range.mp hi))
  have hpartial (i : ℕ) (hi : i < k) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∑ j ∈ Finset.range (i+1), f j t) ≤ S t := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro j hj hjnot
    exact hfpos j (Finset.mem_range.mp hj) t ht
  have hsum : ∀ t ∈ Icc 0 T, S t ≤ (k:ℝ)*A*t^p+∫ s in 0..t, (B*(k:ℝ))*S s := by
    intro t ht
    have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hindividual (i : ℕ) (hi : i ∈ Finset.range k) :
        f i t ≤ A*t^p+B*(∫ s in 0..t, S s) := by
      have hik : i < k := Finset.mem_range.mp hi
      have hpc : ContinuousOn (fun s => ∑ j ∈ Finset.range (i+1), f j s) (Icc 0 T) :=
        continuousOn_finsetSum _ (fun j hj => hf j (by have := Finset.mem_range.mp hj; omega))
      have hint := intervalIntegral.integral_mono_on (μ := volume) ht.1
        ((hpc.mono hsub).intervalIntegrable_of_Icc ht.1)
        ((hSc.mono hsub).intervalIntegrable_of_Icc ht.1)
        (fun s hs => hpartial i hik s (hsub hs))
      exact (htri i hik t ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint hB))
    have hh := Finset.sum_le_sum hindividual
    dsimp only [S]
    calc
      _ ≤ ∑ i ∈ Finset.range k, (A*t^p+B*(∫ s in 0..t, S s)) := hh
      _ = (k:ℝ)*A*t^p+∫ s in 0..t, (B*(k:ℝ))*S s := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,intervalIntegral.integral_const_mul]
        ring
  have hAc : ContinuousOn (fun t : ℝ => (k:ℝ)*A*t^p) (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun _ _ => Or.inr hp))
  have hAm : MonotoneOn (fun t : ℝ => (k:ℝ)*A*t^p) (Icc 0 T) := by
    intro s hs t ht hst
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1 hst hp) (by positivity)
  have hG := Ext.gronwall_integral_of_monotoneOn hSc hAc hAm continuousOn_const
    (fun _ _ => show 0 ≤ B*(k:ℝ) by positivity) hsum
  intro i hi t ht
  have hsingle : f i t ≤ S t := Finset.single_le_sum
    (fun j hj => hfpos j (Finset.mem_range.mp hj) t ht) (Finset.mem_range.mpr hi)
  have hh := hG t ht
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
  have he : Real.exp (t*(B*(k:ℝ))) ≤ Real.exp (B*(k:ℝ)*T) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hB (Nat.cast_nonneg k),ht.2])
  have ht0 : 0 ≤ t := ht.1
  have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ (k:ℝ)*A*t^p by positivity)
  nlinarith

end CriticalCollapse.P51x289
