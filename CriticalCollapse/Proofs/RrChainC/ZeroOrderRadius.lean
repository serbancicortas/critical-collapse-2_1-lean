module

public import CriticalCollapse.Proofs.RrChainC.ZeroOrder
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set DoubleNull

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE §2.3(ii)): integration from
the incoming edge N gives the full radius error with an explicit constant.
The source width power is retained instead of replacing it by a cone-size
dependent supremum. All derivatives are frozen within-domain derivatives. -/
theorem strip2Z0_radiusFromIncoming {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    {u VEnd V U a q A B : ℝ} (hU : 0 < U) (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hV : V ∈ Icc VEnd 0) (hwidth : |VEnd| ≤ 1)
    (hwidthPower : |VEnd|^(q+1) ≤ B*U^(a+2))
    (hcone : ∀ x ∈ Icc VEnd 0, (u,x) ∈ D)
    (hr : DifferentiableOn ℝ r D)
    (hrV : ∀ x ∈ Icc VEnd 0, |partialV D r (u,x)| ≤ A*(U^(a+2)+|x|^q))
    (hdatum : |r (u,VEnd)-U/2| ≤ A*U^(a+2)) :
    |r (u,V)-U/2| ≤ A*(2+B)*U^(a+2) := by
  have hEnd : VEnd ≤ 0 := hV.1.trans hV.2
  have hdiff : 0 ≤ V-VEnd := sub_nonneg.mpr hV.1
  have hlength : V-VEnd ≤ |VEnd| := by rw [abs_of_nonpos hEnd]; linarith only [hV.2]
  have hbound : ∀ x ∈ Icc VEnd 0,
      |partialV D r (u,x)| ≤ A*(U^(a+2)+|VEnd|^q) := by
    intro x hx
    apply (hrV x hx).trans
    apply mul_le_mul_of_nonneg_left _ hA
    apply add_le_add_right
    apply Real.rpow_le_rpow (abs_nonneg x) _ hq
    rw [abs_of_nonpos hx.2,abs_of_nonpos hEnd]
    linarith only [hx.1]
  have h := strip2Z0_transport hV hcone hr hbound hdatum
  have hpow : |VEnd|^q*|VEnd| = |VEnd|^(q+1) :=
    (Real.rpow_add_one' (abs_nonneg VEnd) (by linarith)).symm
  calc
    _ ≤ A*U^(a+2)+A*(U^(a+2)+|VEnd|^q)*(V-VEnd) := h
    _ ≤ A*U^(a+2)+A*(U^(a+2)+|VEnd|^q)*|VEnd| := by gcongr
    _ = A*U^(a+2)+A*U^(a+2)*|VEnd|+A*(|VEnd|^q*|VEnd|) := by ring
    _ ≤ A*U^(a+2)+A*U^(a+2)*1+A*(B*U^(a+2)) := by rw [hpow]; gcongr
    _ = _ := by ring

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE §2.3(iii)): the actual radius
wave equation transports the incoming-edge r_u datum across the strip.
The closure-of-interior premise is the precise within-domain Schwarz
geometry; it is not a bound on the mixed derivative being proved. -/
theorem strip2Z0_incomingDerivative {D : Set (ℝ × ℝ)}
    {Omega r phi : ℝ × ℝ → ℝ} {Λ u VEnd V U a A B C : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Omega r phi)
    (hU : 0 < U) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : V ∈ Icc VEnd 0) (hwidth : |VEnd| ≤ 1)
    (hcone : ∀ x ∈ Icc VEnd 0, (u,x) ∈ D)
    (hinterior : ∀ x ∈ Icc VEnd 0, (u,x) ∈ closure (interior D))
    (hr : ∀ x ∈ Icc VEnd 0, |r (u,x)| ≤ C*U)
    (hOmega : ∀ x ∈ Icc VEnd 0, |Omega (u,x)| ≤ B*U^a)
    (hdatum : |partialU D r (u,VEnd)+1/2| ≤ A*U^(a+1)) :
    |partialU D r (u,V)+1/2| ≤ (A+|Λ|/2*B*C)*U^(a+1) := by
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hru : ContDiffOn ℝ 1 (partialU D r) D := contDiffOn_partialU hr2 hsol.2.1
  have hbound : ∀ x ∈ Icc VEnd 0,
      |partialV D (partialU D r) (u,x)| ≤ (|Λ|/2*B*C)*U^(a+1) := by
    intro x hx
    have hp := hcone x hx
    have heq : partialU D (partialV D r) (u,x) = Λ/2*Omega (u,x)*r (u,x) := by
      have heq := (hsol.2.2.2.2.2.2 _ hp).2.1
      linarith
    rw [← partialU_partialV_comm hr2 hsol.2.1 hp (hinterior x hx),heq]
    calc
      _ = |Λ|/2*|Omega (u,x)| * |r (u,x)| := by
        rw [abs_mul,abs_mul,abs_div]; norm_num
      _ ≤ |Λ|/2*(B*U^a)*(C*U) := by gcongr; exact hOmega x hx; exact hr x hx
      _ = _ := by
        have hpower : U^a*U = U^(a+1) := (Real.rpow_add_one hU.ne' a).symm
        nlinarith only [congrArg (fun z : ℝ => (|Λ|/2*B*C)*z) hpower]
  have h := strip2Z0_transport (target := -(1/2)) hV hcone
    (hru.differentiableOn (by norm_num)) hbound (by simpa only [sub_neg_eq_add] using hdatum)
  have hlength : V-VEnd ≤ 1 := by
    have hEnd : VEnd ≤ 0 := hV.1.trans hV.2
    rw [abs_of_nonpos hEnd] at hwidth
    linarith only [hV.2,hwidth]
  calc
    _ ≤ A*U^(a+1)+(|Λ|/2*B*C)*U^(a+1)*(V-VEnd) := by
      simpa only [sub_neg_eq_add] using h
    _ ≤ A*U^(a+1)+(|Λ|/2*B*C)*U^(a+1)*1 := by gcongr
    _ = _ := by ring

end CriticalCollapse.RrChainC
