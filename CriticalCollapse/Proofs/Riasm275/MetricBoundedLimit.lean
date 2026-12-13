module

public import CriticalCollapse.Proofs.Riasm275.MetricOrbitHessian

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): a scalar
remainder tending to zero stays zero in the limit after multiplication
by a bounded angular factor, even if that factor has no axis limit. -/
theorem tendsto_zero_mul_bounded {T : Type*} {L : Filter T} {f g : T → ℝ} {C : ℝ}
    (hf : Tendsto f L (𝓝 0)) (hg : ∀ᶠ p in L, |g p| ≤ C) :
    Tendsto (fun p => f p*g p) L (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun p => |f p| * C)
  · filter_upwards [hg] with p hp
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  · simpa only [Real.norm_eq_abs,abs_zero,zero_mul] using hf.norm.mul_const C

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): spatial
coordinate dot products of coordinate basis vectors have size at most one. -/
theorem spatialDot_basis_bound (k l : Fin 3) :
    |(Pi.single k 1 : Fin 3 → ℝ) 1*(Pi.single l 1 : Fin 3 → ℝ) 1+
      (Pi.single k 1 : Fin 3 → ℝ) 2*(Pi.single l 1 : Fin 3 → ℝ) 2| ≤ 1 := by
  fin_cases k <;> fin_cases l <;> simp

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the
angular factor in the second derivative of division by radius is bounded. -/
theorem radialDivide_second_angular_bound (p : Fin 3 → ℝ) (k l : Fin 3) :
    |(Pi.single k 1 : Fin 3 → ℝ) 1*(Pi.single l 1 : Fin 3 → ℝ) 1+
      (Pi.single k 1 : Fin 3 → ℝ) 2*(Pi.single l 1 : Fin 3 → ℝ) 2-
      3*radialProjection p (Pi.single k 1)*radialProjection p (Pi.single l 1)| ≤ 4 := by
  have hd := spatialDot_basis_bound k l
  have hn : |3*radialProjection p (Pi.single k 1)*radialProjection p (Pi.single l 1)| ≤ 3 := by
    rw [abs_mul,abs_mul]
    norm_num
    nlinarith [mul_le_mul (radialProjection_basis_bound p k) (radialProjection_basis_bound p l)
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  exact (abs_sub _ _).trans (by linarith)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): an actual
first lifted coordinate partial is bounded by twice the source first
differential norm, uniformly in the angular direction. -/
theorem orbitLift_first_bound {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {p : Fin 3 → ℝ} (hE : UniqueDiffWithinAt ℝ (cartesianDomain D) p)
    (hf : DifferentiableWithinAt ℝ f D (cartesianOrbitPoint p))
    (h0 : cartesianRadius p ≠ 0) (l : Fin 3) :
    |fderivWithin ℝ (fun q => f (cartesianOrbitPoint q)) (cartesianDomain D) p (Pi.single l 1)| ≤
      2*‖fderivWithin ℝ f D (cartesianOrbitPoint p)‖ := by
  rw [orbitLift_fderiv_off hE hf h0]
  calc
    _ ≤ ‖fderivWithin ℝ f D (cartesianOrbitPoint p)‖*
        ‖cartesianOrbitDirection p (Pi.single l 1)‖ :=
      (fderivWithin ℝ f D (cartesianOrbitPoint p)).le_opNorm _
    _ ≤ ‖fderivWithin ℝ f D (cartesianOrbitPoint p)‖*2 :=
      mul_le_mul_of_nonneg_left (cartesianOrbitDirection_basis_bound p l) (norm_nonneg _)
    _ = _ := mul_comm _ _

end CriticalCollapse.Riasm275.MetricBridge
