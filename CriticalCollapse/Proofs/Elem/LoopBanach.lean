module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace CriticalCollapse
namespace Elem

open Filter Topology Finset

section Ring

variable {R : Type*} [NormedRing R] [CompleteSpace R]

omit [CompleteSpace R] in
private lemma norm_pow_le_pow_of_norm_one_le (h1 : ‖(1 : R)‖ ≤ 1) (A : R) (j : ℕ) :
    ‖A ^ j‖ ≤ ‖A‖ ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using h1
  · exact norm_pow_le' A hj

/-- Graph node BNC09-04#loop-banach (bnc09-04-loop-banach, L234-L239), algebra form:
in a complete normed ring (with `‖1‖ ≤ 1`), if `‖A‖ ≤ C` and `‖A^m‖ ≤ κ < 1`, then `1 - A` is a
unit and `‖(1 - A)⁻¹‖ ≤ (∑_{j<m} C^j)/(1 - κ)`. -/
theorem bnc09_04_loopBanach_ring (h1 : ‖(1 : R)‖ ≤ 1) (A : R) (C κ : ℝ) (m : ℕ)
    (hC : ‖A‖ ≤ C) (hm : ‖A ^ m‖ ≤ κ) (hκ : κ < 1) :
    IsUnit (1 - A) ∧
      ‖Ring.inverse (1 - A)‖ ≤ (∑ j ∈ range m, C ^ j) / (1 - κ) := by
  have hAm : ‖A ^ m‖ < 1 := lt_of_le_of_lt hm hκ
  have hpos : 0 < 1 - κ := by linarith
  -- inverse of `1 - A^m`
  set T : R := Ring.inverse (1 - A ^ m) with hTdef
  have hT : T = ∑' i : ℕ, (A ^ m) ^ i := (geom_series_eq_inverse (A ^ m) hAm).symm
  have hTnorm : ‖T‖ ≤ 1 / (1 - κ) := by
    have := tsum_geometric_le_of_norm_lt_one (A ^ m) hAm
    rw [hT]
    have hinv : (1 - ‖A ^ m‖)⁻¹ ≤ (1 - κ)⁻¹ := inv_anti₀ hpos (by linarith)
    rw [one_div]
    linarith
  have hTl : T * (1 - A ^ m) = 1 := by
    rw [hT]; exact geom_series_mul_neg (A ^ m) hAm
  have hTr : (1 - A ^ m) * T = 1 := by
    rw [hT]; exact mul_neg_geom_series (A ^ m) hAm
  set S : R := ∑ j ∈ range m, A ^ j with hS
  have hab : (1 - A) * (S * T) = 1 := by
    rw [← mul_assoc, hS, mul_neg_geom_sum, hTr]
  have hca : (T * S) * (1 - A) = 1 := by
    rw [mul_assoc, hS, geom_sum_mul_neg, hTl]
  have hbc : T * S = S * T := by
    calc T * S = T * S * ((1 - A) * (S * T)) := by rw [hab, mul_one]
      _ = ((T * S) * (1 - A)) * (S * T) := by simp only [mul_assoc]
      _ = S * T := by rw [hca, one_mul]
  have hba : (S * T) * (1 - A) = 1 := by rw [← hbc]; exact hca
  let u : Rˣ := ⟨1 - A, S * T, hab, hba⟩
  have hU : IsUnit (1 - A) := ⟨u, rfl⟩
  have hinv : Ring.inverse (1 - A) = S * T := Ring.inverse_unit u
  refine ⟨hU, ?_⟩
  rw [hinv]
  have hSn : ‖S‖ ≤ ∑ j ∈ range m, C ^ j := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    exact (norm_pow_le_pow_of_norm_one_le h1 A j).trans
      (pow_le_pow_left₀ (norm_nonneg _) hC j)
  have hSnn : 0 ≤ ∑ j ∈ range m, C ^ j := (norm_nonneg S).trans hSn
  calc ‖S * T‖ ≤ ‖S‖ * ‖T‖ := norm_mul_le _ _
    _ ≤ (∑ j ∈ range m, C ^ j) * (1 / (1 - κ)) :=
        mul_le_mul hSn hTnorm (norm_nonneg _) hSnn
    _ = (∑ j ∈ range m, C ^ j) / (1 - κ) := by rw [mul_one_div]

end Ring

section CLM

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Graph node BNC09-04#loop-banach (bnc09-04-loop-banach, L234-L239): let `A` be a bounded
operator on a Banach space `E` with `‖A‖ ≤ C` and `‖A^m‖ ≤ κ < 1`. Then `I - A` is invertible
(a unit of the algebra of bounded operators) and
`‖(I - A)⁻¹‖ ≤ (∑_{j<m} C^j)/(1 - κ)`. -/
theorem bnc09_04_loopBanach (A : E →L[𝕜] E) (C κ : ℝ) (m : ℕ)
    (hC : ‖A‖ ≤ C) (hm : ‖A ^ m‖ ≤ κ) (hκ : κ < 1) :
    IsUnit (1 - A) ∧
      ‖Ring.inverse (1 - A)‖ ≤ (∑ j ∈ range m, C ^ j) / (1 - κ) :=
  bnc09_04_loopBanach_ring ContinuousLinearMap.norm_id_le A C κ m hC hm hκ

/-- Graph node BNC09-04#loop-banach (bnc09-04-loop-banach, L234-L239), two-sided inverse form:
there is a bounded operator `B` with `(I - A) B = B (I - A) = I` and
`‖B‖ ≤ (∑_{j<m} C^j)/(1 - κ)`. -/
theorem bnc09_04_loopBanach_exists_inverse (A : E →L[𝕜] E) (C κ : ℝ) (m : ℕ)
    (hC : ‖A‖ ≤ C) (hm : ‖A ^ m‖ ≤ κ) (hκ : κ < 1) :
    ∃ B : E →L[𝕜] E, (1 - A) * B = 1 ∧ B * (1 - A) = 1 ∧
      ‖B‖ ≤ (∑ j ∈ range m, C ^ j) / (1 - κ) := by
  obtain ⟨hU, hb⟩ := bnc09_04_loopBanach A C κ m hC hm hκ
  obtain ⟨u, hu⟩ := hU
  refine ⟨Ring.inverse (1 - A), ?_, ?_, hb⟩
  · rw [← hu, Ring.inverse_unit]; exact u.mul_inv
  · rw [← hu, Ring.inverse_unit]; exact u.inv_mul

/-- Graph node BNC09-04#loop-banach (bnc09-04-loop-banach, L234-L239), convergence form:
if `A_k → A` in operator norm, each `A_k` satisfies the same bounds `‖A_k‖ ≤ C`,
`‖A_k^m‖ ≤ κ < 1`, `b_k → b`, and `Z = A Z + b`, `Z_k = A_k Z_k + b_k`, then
`Z_k - Z = (I - A_k)⁻¹ [(A_k - A) Z + b_k - b]` and `Z_k → Z`. -/
theorem bnc09_04_loopBanach_converge (Ak : ℕ → E →L[𝕜] E) (A : E →L[𝕜] E)
    (bk : ℕ → E) (b Z : E) (Zk : ℕ → E) (C κ : ℝ) (m : ℕ) (hκ : κ < 1)
    (hAk : ∀ k, ‖Ak k‖ ≤ C) (hAkm : ∀ k, ‖Ak k ^ m‖ ≤ κ)
    (hA : Tendsto Ak atTop (𝓝 A)) (hb : Tendsto bk atTop (𝓝 b))
    (hZ : Z = A Z + b) (hZk : ∀ k, Zk k = Ak k (Zk k) + bk k) :
    (∀ k, Zk k - Z = Ring.inverse (1 - Ak k) ((Ak k - A) Z + bk k - b)) ∧
      Tendsto Zk atTop (𝓝 Z) := by
  have hid : ∀ k, (1 - Ak k) (Zk k - Z) = (Ak k - A) Z + bk k - b := by
    intro k
    have h1 := hZk k
    have e1 : (Ak k) (Zk k) = Zk k - bk k := eq_sub_of_add_eq h1.symm
    have e2 : A Z = Z - b := eq_sub_of_add_eq hZ.symm
    have e3 : (1 - Ak k) (Zk k - Z) = (Zk k - Z) - ((Ak k) (Zk k) - (Ak k) Z) := by
      simp [sub_apply]
    rw [e3, e1, show (Ak k - A) Z = (Ak k) Z - A Z from rfl, e2]
    abel
  have hform : ∀ k, Zk k - Z = Ring.inverse (1 - Ak k) ((Ak k - A) Z + bk k - b) := by
    intro k
    obtain ⟨u, hu⟩ := (bnc09_04_loopBanach (Ak k) C κ m (hAk k) (hAkm k) hκ).1
    rw [← hid k, ← hu, Ring.inverse_unit]
    generalize Zk k - Z = v
    exact (congrArg (fun f : E →L[𝕜] E => f v) u.inv_mul).symm
  refine ⟨hform, ?_⟩
  set Cs : ℝ := (∑ j ∈ range m, C ^ j) / (1 - κ) with hCs
  have hnorm : ∀ k, ‖Zk k - Z‖ ≤ Cs * (‖Ak k - A‖ * ‖Z‖ + ‖bk k - b‖) := by
    intro k
    have hb' := (bnc09_04_loopBanach (Ak k) C κ m (hAk k) (hAkm k) hκ).2
    rw [hform k]
    calc ‖Ring.inverse (1 - Ak k) ((Ak k - A) Z + bk k - b)‖
        ≤ ‖Ring.inverse (1 - Ak k)‖ * ‖(Ak k - A) Z + bk k - b‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cs * (‖Ak k - A‖ * ‖Z‖ + ‖bk k - b‖) := by
          apply mul_le_mul hb' _ (norm_nonneg _) ((norm_nonneg _).trans hb')
          calc ‖(Ak k - A) Z + bk k - b‖ = ‖(Ak k - A) Z + (bk k - b)‖ := by rw [add_sub_assoc]
            _ ≤ ‖(Ak k - A) Z‖ + ‖bk k - b‖ := norm_add_le _ _
            _ ≤ ‖Ak k - A‖ * ‖Z‖ + ‖bk k - b‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
  have hA0 : Tendsto (fun k => ‖Ak k - A‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hA
  have hb0 : Tendsto (fun k => ‖bk k - b‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hb
  have hlim : Tendsto (fun k => Cs * (‖Ak k - A‖ * ‖Z‖ + ‖bk k - b‖)) atTop (𝓝 0) := by
    have := ((hA0.mul_const ‖Z‖).add hb0).const_mul Cs
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _) hnorm hlim

omit [CompleteSpace E] in
/-- Graph node BNC09-04#loop-banach (bnc09-04-loop-banach, L234-L239), convergence form,
auxiliary: the norm-limit `A` of operators satisfying the uniform bounds satisfies them too
(so the first part of the lemma applies to `A`). -/
theorem bnc09_04_loopBanach_limit_bounds (Ak : ℕ → E →L[𝕜] E) (A : E →L[𝕜] E) (C κ : ℝ) (m : ℕ)
    (hAk : ∀ k, ‖Ak k‖ ≤ C) (hAkm : ∀ k, ‖Ak k ^ m‖ ≤ κ)
    (hA : Tendsto Ak atTop (𝓝 A)) : ‖A‖ ≤ C ∧ ‖A ^ m‖ ≤ κ :=
  ⟨le_of_tendsto' hA.norm hAk, le_of_tendsto' (hA.pow m).norm hAkm⟩

end CLM

end Elem
end CriticalCollapse
