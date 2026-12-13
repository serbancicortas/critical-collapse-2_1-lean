module

public import CriticalCollapse.Proofs.CextO2.Iteration

@[expose] public section
namespace CriticalCollapse.Pers259
open Set
open scoped ENNReal

/-- Graph node GT-CT-PERS-L: the exact source
one-step inequality includes tau=3epsilon by the initial-triangle base bound.
The far rectangle is needed only in the strict case tau>3epsilon. -/
theorem gtCtPersL_sourceStep_of_base_step {a ε M S T : ℝ} {U : ℝ → ℝ≥0∞}
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hbase : ∀ τ ∈ Ioo 0 a, τ ≤ 3*ε → U τ ≤ ENNReal.ofReal (T*(1+M)))
    (hstep : ∀ τ ∈ Ioo 0 a, 3*ε < τ → U τ ≤
      ENNReal.ofReal (6*(S+T*(1+S))*(1+M))+
      ENNReal.ofReal (6*(1+S+T*(1+S)))*U (τ-ε)) :
    ∀ τ ∈ Ioo 0 a, 3*ε ≤ τ → U τ ≤
      ENNReal.ofReal (6*(S+T*(1+S))*(1+M))+
      ENNReal.ofReal (6*(1+S+T*(1+S)))*U (τ-ε) := by
  intro τ hτ hτ3
  rcases hτ3.lt_or_eq with h | h
  · exact hstep τ hτ h
  · have hTA : T ≤ 6*(S+T*(1+S)) := by nlinarith only [hS,hT,mul_nonneg hS hT]
    exact (hbase τ hτ h.ge).trans ((ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hTA (by linarith only [hM]))).trans le_self_add)

end CriticalCollapse.Pers259
