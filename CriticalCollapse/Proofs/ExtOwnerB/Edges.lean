module

public import CriticalCollapse.Proofs.ExtOwnerB.Products
public import CriticalCollapse.Proofs.P52gData2.EdgeBounds

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P52G-TL (P52-GAPS L113): the highest derivative of the
source outgoing Taylor polynomial is constant, including at both endpoints. -/
theorem top_taylor (k : ℕ) (c : ℕ → ℝ) (v : ℝ) :
    iteratedDeriv k (Ode.taylorPoly k c) v = c k := by
  rw [P52gData.iteratedTaylor_formula,Finset.sum_eq_single k]
  · have hf : (k.factorial:ℝ) ≠ 0 := by positivity
    simp [Nat.descFactorial_self,hf]
  · intro j hj hjk
    have hjlt : j < k := by have := Finset.mem_range.mp hj; omega
    simp [Nat.descFactorial_of_lt hjlt]
  · simp

/-- Graph node P52G-TL (source L1956, P52-GAPS L113): the actual frozen
top log-lapse jet on the outgoing edge equals the prescribed Taylor
coefficient. It is derived from the value trace, not assumed as a jet datum. -/
theorem outgoing_top_jet {a ε T : ℝ} {k : ℕ} {l : ℝ × ℝ → ℝ}
    (ha : a < -ε) (hT : 0 < T)
    (hl : ContDiffOn ℝ k l (Icc a (-ε) ×ˢ Icc 0 T))
    (c : ℕ → ℝ) (hedge : ∀ v ∈ Icc 0 T, l (-ε,v) = Ode.taylorPoly k c v)
    {V : ℝ} (hV : V ∈ Icc 0 T) :
    ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[k] l) (-ε,V) = c k := by
  rw [Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hT)
    ((uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc hT))
    (fun v hv => ⟨⟨ha.le,le_rfl⟩,hv⟩) k hl V hV]
  rw [iteratedDerivWithin_congr hedge hV,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
      ((Ode.contDiff_taylorPoly k c).of_le (by simp)).contDiffAt hV,top_taylor]

/-- Graph nodes P52G-TL/TR, pointwise conversion (P52-GAPS L102–107):
the relative low-jet estimate and its C0-minus datum give the Phi1 weight. -/
theorem scalar_weight {x V w j H C f f₀ : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hV : V ∈ Icc 0 1)
    (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hbase : |f₀| ≤ H*x^(j*w))
    (hinc : |f-f₀| ≤ C*V*x^((j+1)*w)) :
    |f| ≤ (H+C)*x^(j*w) := by
  have hp : x^((j+1)*w) ≤ x^(j*w) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by nlinarith)
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hV.2 hC) hp
    (Real.rpow_nonneg hx.le _) (by positivity : 0 ≤ C*1)
  have ht := abs_add_le (f-f₀) f₀
  rw [sub_add_cancel] at ht
  nlinarith

/-- Graph node P52G-TL, pointwise conversion (P52-GAPS L104–107):
the source du estimate and its C0-minus datum give the Phi2 weight. -/
theorem scalar_mixed_weight {x V w j H C f f₀ : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hV : V ∈ Icc 0 1)
    (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hbase : |f₀| ≤ H*x^(j*w-1))
    (hinc : |f-f₀| ≤ C*V*x^((j+1)*w-1)) :
    |f| ≤ (H+C)*x^(j*w-1) := by
  have hp : x^((j+1)*w-1) ≤ x^(j*w-1) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by nlinarith)
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hV.2 hC) hp
    (Real.rpow_nonneg hx.le _) (by positivity : 0 ≤ C*1)
  have ht := abs_add_le (f-f₀) f₀
  rw [sub_add_cancel] at ht
  nlinarith

end CriticalCollapse.ExtOwnerB
