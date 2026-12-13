module

public import CriticalCollapse.Proofs.Ria279.FifthZIntegral
public import CriticalCollapse.Proofs.Rij276.NullMajorants
public import CriticalCollapse.Proofs.LocRi191.Triangle

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt Ri211 Rij276

/-- Graph node C2PHI-E, E2b (C2PHI-I L259–265): integrating the
actual outgoing scalar derivative with the Z kernel gives the second
scalar form 4*C1*r^2*Z*|v|. The sole derivative input is E3a; no scalar
conclusion or endpoint extension is assumed. -/
theorem c2phiE_secondScalar_of_first {D : Set (ℝ × ℝ)} {u v d R A : ℝ}
    {r f : ℝ × ℝ → ℝ} (huv : u ≤ v) (hv : v < 0) (hd : 3/4 ≤ d)
    (_hR : 0 ≤ R) (hA : 0 ≤ A) (hf : ContDiffOn ℝ 2 f D)
    (hsub : centreTriangle u v ⊆ D) (hz : f (u,u) = 0)
    (hrad : ∀ q ∈ centreTriangle u v, 0 ≤ r q ∧ r q ≤ R)
    (hV : ∀ q ∈ centreTriangle u v,
      |partialV D f q| ≤ A*(r q)^2*(|q.1|^(d-1/2)*|q.2|^(-d-1/2))) :
    |f (u,v)| ≤ 4*A*R^2*(|u|^(d-1/2)*|v|^(-d-1/2))*|v| := by
  have hseg (t : ℝ) (ht : t ∈ Icc u v) : (u,t) ∈ D := hsub ⟨le_rfl,ht.1,ht.2⟩
  have hcont := hf.continuousOn.comp (show ContinuousOn (fun t : ℝ => (u,t)) (Icc u v) by fun_prop) hseg
  have hder (t : ℝ) (ht : t ∈ Ioo u v) := hf.differentiableOn (by norm_num) (u,t) (hseg t ⟨ht.1.le,ht.2.le⟩)
  have hk := c2phiE_Z_integral huv hv hd
  have hB (t : ℝ) (ht : t ∈ Ioo u v) :
      |partialV D f (u,t)| ≤ (A*R^2)*(|u|^(d-1/2)*|t|^(-d-1/2)) := by
    have hqT : (u,t) ∈ centreTriangle u v := ⟨le_rfl,ht.1.le,ht.2.le⟩
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hrad _ hqT).1 (hrad _ hqT).2 2) hA)
      (show 0 ≤ |u|^(d-1/2)*|t|^(-d-1/2) by positivity)
    exact (hV _ hqT).trans hm
  have hb := outgoing_null_majorant huv hcont hseg hder hB (hk.1.const_mul (A*R^2))
  rw [hz,sub_zero,intervalIntegral.integral_const_mul] at hb
  have hm := mul_le_mul_of_nonneg_left hk.2 (show 0 ≤ A*R^2 by positivity)
  nlinarith only [hb,hm]

end CriticalCollapse.Ria279
