module

public import CriticalCollapse.Proofs.RrChainC.ZeroOrderRadius

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set DoubleNull GammaCe

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE §2.3(ii),(iii)): local outgoing
transport carries a boundary error into the strip with the exact interval
length. All derivatives are computed in the actual two-dimensional domain. -/
theorem strip2Z0_pastTransport {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u VEnd V target B C : ℝ} (hV : V ∈ Icc VEnd 0)
    (hcone : ∀ x ∈ Icc VEnd V, (u,x) ∈ D)
    (hf : DifferentiableOn ℝ f D)
    (hbound : ∀ x ∈ Icc VEnd V, |partialV D f (u,x)| ≤ B)
    (hdatum : |f (u,VEnd)-target| ≤ C) :
    |f (u,V)-target| ≤ C+B*(V-VEnd) := by
  have hdiff : ∀ x ∈ Icc VEnd V,
      HasDerivWithinAt (fun x => f (u,x)) (partialV D f (u,x)) (Icc VEnd V) x :=
    fun x hx => trace_hasDerivWithinAt hcone (hf _ (hcone x hx))
  have h := (convex_Icc VEnd V).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff (fun x hx => by simpa only [Real.norm_eq_abs] using hbound x hx)
    ⟨le_rfl,hV.1⟩ ⟨hV.1,le_rfl⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hV.1)] at h
  have heq : f (u,V)-target = (f (u,V)-f (u,VEnd))+(f (u,VEnd)-target) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith)


/-- Graph node STRIP2-Z0 (STRIP2-CLOSE §2.3(ii)): integration on the available segment from
the incoming edge N gives the full radius error with an explicit constant.
The source width power is retained instead of replacing it by a cone-size
dependent supremum. All derivatives are frozen within-domain derivatives. -/
theorem strip2Z0_pastRadiusFromIncoming {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    {u VEnd V U a q A B : ℝ} (hU : 0 < U) (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hV : V ∈ Icc VEnd 0) (hwidth : |VEnd| ≤ 1)
    (hwidthPower : |VEnd|^(q+1) ≤ B*U^(a+2))
    (hcone : ∀ x ∈ Icc VEnd V, (u,x) ∈ D)
    (hr : DifferentiableOn ℝ r D)
    (hrV : ∀ x ∈ Icc VEnd V, |partialV D r (u,x)| ≤ A*(U^(a+2)+|x|^q))
    (hdatum : |r (u,VEnd)-U/2| ≤ A*U^(a+2)) :
    |r (u,V)-U/2| ≤ A*(2+B)*U^(a+2) := by
  have hEnd : VEnd ≤ 0 := hV.1.trans hV.2
  have hdiff : 0 ≤ V-VEnd := sub_nonneg.mpr hV.1
  have hlength : V-VEnd ≤ |VEnd| := by rw [abs_of_nonpos hEnd]; linarith only [hV.2]
  have hbound : ∀ x ∈ Icc VEnd V,
      |partialV D r (u,x)| ≤ A*(U^(a+2)+|VEnd|^q) := by
    intro x hx
    apply (hrV x hx).trans
    apply mul_le_mul_of_nonneg_left _ hA
    apply add_le_add_right
    apply Real.rpow_le_rpow (abs_nonneg x) _ hq
    rw [abs_of_nonpos (hx.2.trans hV.2),abs_of_nonpos hEnd]
    linarith only [hx.1]
  have h := strip2Z0_pastTransport hV hcone hr hbound hdatum
  have hpow : |VEnd|^q*|VEnd| = |VEnd|^(q+1) :=
    (Real.rpow_add_one' (abs_nonneg VEnd) (by linarith)).symm
  calc
    _ ≤ A*U^(a+2)+A*(U^(a+2)+|VEnd|^q)*(V-VEnd) := h
    _ ≤ A*U^(a+2)+A*(U^(a+2)+|VEnd|^q)*|VEnd| := by gcongr
    _ = A*U^(a+2)+A*U^(a+2)*|VEnd|+A*(|VEnd|^q*|VEnd|) := by ring
    _ ≤ A*U^(a+2)+A*U^(a+2)*1+A*(B*U^(a+2)) := by rw [hpow]; gcongr
    _ = _ := by ring

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE §2.3(iii)): the actual radius
wave equation transports the incoming-edge r_u datum up to the current upper endpoint.
The closure-of-interior premise is the precise within-domain Schwarz
geometry; it is not a bound on the mixed derivative being proved. -/
theorem strip2Z0_pastIncomingDerivative {D : Set (ℝ × ℝ)}
    {Omega r phi : ℝ × ℝ → ℝ} {Λ u VEnd V U a A B C : ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D Omega r phi)
    (hU : 0 < U) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : V ∈ Icc VEnd 0) (hwidth : |VEnd| ≤ 1)
    (hcone : ∀ x ∈ Icc VEnd V, (u,x) ∈ D)
    (hinterior : ∀ x ∈ Icc VEnd V, (u,x) ∈ closure (interior D))
    (hr : ∀ x ∈ Icc VEnd V, |r (u,x)| ≤ C*U)
    (hOmega : ∀ x ∈ Icc VEnd V, |Omega (u,x)| ≤ B*U^a)
    (hdatum : |partialU D r (u,VEnd)+1/2| ≤ A*U^(a+1)) :
    |partialU D r (u,V)+1/2| ≤ (A+|Λ|/2*B*C)*U^(a+1) := by
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hru : ContDiffOn ℝ 1 (partialU D r) D := contDiffOn_partialU hr2 hsol.2.1
  have hbound : ∀ x ∈ Icc VEnd V,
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
  have h := strip2Z0_pastTransport (target := -(1/2)) hV hcone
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
