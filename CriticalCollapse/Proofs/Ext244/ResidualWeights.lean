module

public import CriticalCollapse.Proofs.Ext244.Estimates

@[expose] public section
namespace CriticalCollapse.Ext244

/-- Graph node P:renormalized-phi-lemma#residual-bound (source L2033–2039):
each difference summand is bounded by the complete three-term right side.
This is a finite nonnegative sum, with no logarithmic-difference premise. -/
theorem residual_difference_summand {i l : ℕ} {x V w : ℝ}
    (D E : ℕ → ℝ) (hx : 0 ≤ x) (hV : 0 ≤ V) (hl : l ≤ i) :
    x^(((i-l:ℕ):ℝ)*w-1)*|D l| ≤
      V*x^(((i:ℝ)+2)*w-1) +
        (∑ j ∈ Finset.range (i+1), x^(((i-j:ℕ):ℝ)*w-1)*|D j|) +
        ∑ j ∈ Finset.range (i+1), x^(((i+1-j:ℕ):ℝ)*w)*|E j| := by
  have hs := Finset.single_le_sum (f := fun j => x^(((i-j:ℕ):ℝ)*w-1)*|D j|)
    (fun j _ => mul_nonneg (Real.rpow_nonneg hx _) (abs_nonneg _))
    (Finset.mem_range.mpr (by omega : l < i+1))
  have hp : 0 ≤ V*x^(((i:ℝ)+2)*w-1) := by positivity
  have he : 0 ≤ ∑ j ∈ Finset.range (i+1), x^(((i+1-j:ℕ):ℝ)*w)*|E j| :=
    Finset.sum_nonneg (fun j _ => by positivity)
  linarith

/-- Graph node P:renormalized-phi-lemma#residual-bound (source L2033–2039):
the mixed difference summand is bounded by the same three-term right side. -/
theorem residual_mixed_summand {i l : ℕ} {x V w : ℝ}
    (D E : ℕ → ℝ) (hx : 0 ≤ x) (hV : 0 ≤ V) (hl : l ≤ i) :
    x^(((i+1-l:ℕ):ℝ)*w)*|E l| ≤
      V*x^(((i:ℝ)+2)*w-1) +
        (∑ j ∈ Finset.range (i+1), x^(((i-j:ℕ):ℝ)*w-1)*|D j|) +
        ∑ j ∈ Finset.range (i+1), x^(((i+1-j:ℕ):ℝ)*w)*|E j| := by
  have hs := Finset.single_le_sum (f := fun j => x^(((i+1-j:ℕ):ℝ)*w)*|E j|)
    (fun j _ => by positivity) (Finset.mem_range.mpr (by omega : l < i+1))
  have hp : 0 ≤ V*x^(((i:ℝ)+2)*w-1) := by positivity
  have hd : 0 ≤ ∑ j ∈ Finset.range (i+1), x^(((i-j:ℕ):ℝ)*w-1)*|D j| :=
    Finset.sum_nonneg (fun j _ => by positivity)
  linarith

end CriticalCollapse.Ext244
