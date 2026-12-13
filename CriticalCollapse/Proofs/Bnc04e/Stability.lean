module

public import CriticalCollapse.Proofs.Bnc04e.Operator

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Filter Topology Bnc04b Bnc04c Bnc04d

/-- Graph node BNC09-04, : the exact
resolvent difference identity and supremum-norm convergence under a uniform
inverse bound. This helper is instantiated by the source row bounds below. -/
theorem bnc0904_resolvent_stability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ak : ℕ → E →L[ℝ] E) (A : E →L[ℝ] E)
    (bk : ℕ → E) (b Z : E) (Zk : ℕ → E) (C : ℝ)
    (hunit : ∀ k, IsUnit (1-Ak k))
    (hbound : ∀ k, ‖Ring.inverse (1-Ak k)‖ ≤ C)
    (hA : Tendsto Ak atTop (𝓝 A)) (hb : Tendsto bk atTop (𝓝 b))
    (hZ : Z = A Z+b) (hZk : ∀ k, Zk k = Ak k (Zk k)+bk k) :
    (∀ k, Zk k-Z = Ring.inverse (1-Ak k) ((Ak k-A) Z+bk k-b)) ∧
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
    obtain ⟨u, hu⟩ := hunit k
    rw [← hid k, ← hu, Ring.inverse_unit]
    generalize Zk k - Z = v
    exact (congrArg (fun f : E →L[ℝ] E => f v) u.inv_mul).symm
  refine ⟨hform, ?_⟩
  have hnorm : ∀ k, ‖Zk k - Z‖ ≤ C * (‖Ak k - A‖ * ‖Z‖ + ‖bk k - b‖) := by
    intro k
    have hb' := hbound k
    rw [hform k]
    calc ‖Ring.inverse (1 - Ak k) ((Ak k - A) Z + bk k - b)‖
        ≤ ‖Ring.inverse (1 - Ak k)‖ * ‖(Ak k - A) Z + bk k - b‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * (‖Ak k - A‖ * ‖Z‖ + ‖bk k - b‖) := by
          apply mul_le_mul hb' _ (norm_nonneg _) ((norm_nonneg _).trans hb')
          calc ‖(Ak k - A) Z + bk k - b‖ = ‖(Ak k - A) Z + (bk k - b)‖ := by rw [add_sub_assoc]
            _ ≤ ‖(Ak k - A) Z‖ + ‖bk k - b‖ := norm_add_le _ _
            _ ≤ ‖Ak k - A‖ * ‖Z‖ + ‖bk k - b‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
  have hA0 : Tendsto (fun k => ‖Ak k - A‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hA
  have hb0 : Tendsto (fun k => ‖bk k - b‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hb
  have hlim : Tendsto (fun k => C * (‖Ak k - A‖ * ‖Z‖ + ‖bk k - b‖)) atTop (𝓝 0) := by
    have := ((hA0.mul_const ‖Z‖).add hb0).const_mul C
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _) hnorm hlim

/-- Graph node BNC09-04, : stability on
the same Borel carrier, under the four uniform source row bounds and the
uniform squared-loop bound. No regularity of the fixed points is assumed. -/
theorem bnc0904_borel_affine_stability {uEdge η : ℝ}
    (P Q C D : ℕ → QuadrantBorel uEdge η →L[ℝ] QuadrantBorel uEdge η)
    (A : ((QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η)) →L[ℝ]
      ((QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η))) (c : ℝ)
    (hP : ∀ k, ‖P k‖ ≤ c/5) (hQ : ∀ k, ‖Q k‖ ≤ 5*c)
    (hC : ∀ k, ‖C k‖ ≤ c) (hD : ∀ k, ‖D k‖ ≤ 5*c)
    (h2 : ∀ k, ‖thirdLoop (P k) (Q k)^2‖ ≤ 1/2)
    (bk : ℕ → (QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η))
    (b Z : (QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η))
    (Zk : ℕ → (QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η))
    (hA : Tendsto (fun k => thirdBlock (thirdLoop (P k) (Q k)) (C k) (D k)) atTop (𝓝 A))
    (hb : Tendsto bk atTop (𝓝 b)) (hZ : Z = A Z+b)
    (hZk : ∀ k, Zk k = thirdBlock (thirdLoop (P k) (Q k)) (C k) (D k) (Zk k)+bk k) :
    (∀ k, Zk k-Z = Ring.inverse (1-thirdBlock (thirdLoop (P k) (Q k)) (C k) (D k))
      ((thirdBlock (thirdLoop (P k) (Q k)) (C k) (D k)-A) Z+bk k-b)) ∧
      Tendsto Zk atTop (𝓝 Z) := by
  have hR k := bnc0904_block_resolvent_norm_of_bounds
    (P k) (Q k) (C k) (D k) (hP k) (hQ k) (h2 k) (hC k) (hD k)
  exact bnc0904_resolvent_stability _ A bk b Z Zk (thirdResolventBound c)
    (fun k => (hR k).1) (fun k => (hR k).2) hA hb hZ hZk

end CriticalCollapse.Bnc04e
