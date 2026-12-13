module

public import CriticalCollapse.Proofs.Riasm275.Regularity
public import CriticalCollapse.Proofs.Riabc272.GlobalBounds
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.Riasm275
open Set Riabc272 Ri211
open scoped ContDiff

/--, tracing the Einstein equations (arXiv v1 L.137) in
three dimensions and using g = -Omega² du dv + r² dtheta² (arXiv v1 L.810):
the on-shell scalar curvature is R = 6 Lambda - 4 (Omega²)^(-1) phi_u phi_v.
The lapse argument is the frozen lapse-squared field; derivatives are within D.
This is the minimal unfrozen scalar-curvature carrier used by RIA-SG. -/
noncomputable def doubleNullScalarCurvature (Λ : ℝ) (D : Set (ℝ × ℝ))
    (Ω φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  6*Λ-4*(Ω p)⁻¹*partialU D φ p*partialV D φ p

/-- Graph node RIA-SG, S3 derivative: the actual
derivative of the source logarithmic datum at any negative centre time. -/
theorem riaSg_log_deriv {c t : ℝ} (ht : t < 0) :
    deriv (phiCenterLog c) t = -c/t := by
  have H := (((hasDerivAt_id t).neg.log (neg_ne_zero.mpr ht.ne)).const_mul (-c))
  have hd : HasDerivAt (phiCenterLog c) (-c/t) t := by
    convert H using 1
    · funext x
      rfl
    · dsimp
      ring
  exact hd.deriv

/-- Graph node RIA-SG, S3: substituting the proved
centre derivative data gives R(t,t) = 6 Lambda - c²/t² for every centre point. -/
theorem riaSg_curvature_centre {Λ c : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    {t : ℝ} (ht : t < 0) (hp : (t,t) ∈ D) :
    doubleNullScalarCurvature Λ D Ω φ (t,t) = 6*Λ-c^2/t^2 := by
  obtain ⟨_,_,hu,hv,hΩ,_,_⟩ := hdata.2 (t,t) hp rfl
  dsimp only at hu hv hΩ
  unfold doubleNullScalarCurvature
  rw [hu,hv,hΩ,riaSg_log_deriv ht]
  simp only [inv_one]
  ring

/-- Graph node RIA-SG, S3 continuity: the on-shell
curvature expression is continuous up to the source domain's centre and
edges, with the frozen within-domain partial derivatives. -/
theorem riaSg_curvature_continuous {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ) :
    ContinuousOn (doubleNullScalarCurvature Λ D Ω φ) D := by
  have hφ : ContDiffOn ℝ (0+1 : ℕ) φ D := hs.2.2.2.2.1.of_le
    (by exact_mod_cast (by have := hs.1; omega : 0+1 ≤ k))
  have hu := (Calc.contDiffOn_partialU (n := 0) hs.2.1 hφ).continuousOn
  have hv := (Calc.contDiffOn_partialV (n := 0) hs.2.1 hφ).continuousOn
  exact continuousOn_const.sub
    (((continuousOn_const.mul (hs.2.2.1.continuousOn.inv₀
      (fun p hp => (hs.2.2.2.2.2.1 p hp).ne'))).mul hu).mul hv)

end CriticalCollapse.Riasm275
