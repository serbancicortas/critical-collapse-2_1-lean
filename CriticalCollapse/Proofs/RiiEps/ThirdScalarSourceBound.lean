module

public import CriticalCollapse.Proofs.RiiEps.ThirdScalarCorrection
public import CriticalCollapse.Proofs.RiiEps.ThirdScalarMixed
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdAlgebra

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set DoubleNull

/-- The six Leibniz groups in the G4 scalar transport majorant
(STRIP2-CLOSE §4.5), evaluated at incoming magnitude U and outgoing magnitude t. -/
noncomputable def thirdScalarStripKernel (a n t U : ℝ) : ℝ :=
  let d := n/(a+2)
  let H := U^(a+2)+t^(2*n-1)
  let R2 := U^(2*a+3)+U^(a+2)*t^(n-1-d)+t^(2*n-2)
  let R3 := U^(3*a+4)+U^(a+2)*t^(n-2-d)+t^(2*n-3)
  let F1 := U^a+t^(n-1)*U^(-(3/2):ℝ)
  let F2 := U^(2*a+1)+t^(n-2)*U^(-(3/2):ℝ)
  U^(-(7/2):ℝ)*H^3+3*U^(-(5/2):ℝ)*H*R2+
    U^(-(3/2):ℝ)*H^2*F1+U^(-(3/2):ℝ)*R3+
    2*U^(-(1/2):ℝ)*R2*F1+U^(-(1/2):ℝ)*H*F2

/-- Graph node STRIP2-G, G4 (STRIP2-CLOSE §4.5): the commuted source on
the closed strip is bounded by the six-group kernel. The actual mixed
derivatives come from the undivided wave equations. -/
theorem third_scalar_strip_source_bound {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {L U t a n K C : ℝ}
    (hsol : IsDoubleNullSolution 3 L D O r phi)
    (hcl : D ⊆ closure (interior D)) (hrpos : ∀ q ∈ D, 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hn : 4 ≤ n) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hw : t^n ≤ K*U^((a+2)/2))
    (hr : U/4 ≤ r p) (hrhi : |r p| ≤ C*U) (hO : O p ≤ C*U^a)
    (hru : |partialU D r p| ≤ C)
    (hrv : |partialV D r p| ≤ C*(U^(a+2)+t^(2*n-1)))
    (hpu : |partialU D phi p| ≤ C*U^(-(1:ℝ)))
    (hpv : |partialV D phi p| ≤ C*(U^(a+1)+t^(n-1)*U^(-(1/2):ℝ)))
    (hrvv : |partialV D (partialV D r) p| ≤
      C*(U^(2*a+3)+U^(a+2)*t^(n-1-n/(a+2))+t^(2*n-2)))
    (hpvv : |partialV D (partialV D phi) p| ≤ C*(U^(2*a+2)+t^(n-2)*U^(-(1/2):ℝ)))
    (hrvvv : |partialV D (partialV D (partialV D r)) p| ≤
      C*(U^(3*a+4)+U^(a+2)*t^(n-2-n/(a+2))+t^(2*n-3))) :
    let C1 := 2*C^2*(1+K)
    let C2 := 2*(3*C*C1*(1+2*K)+(|L|/2)*C^3+C^2+C^2*(1+2*K))
    |partialV D (partialV D
      (fun q => (1/(2*Real.sqrt (r q)))*partialV D r q*partialU D phi q)) p| ≤
        (64+C+C1+C2)^5*thirdScalarStripKernel a n t U := by
  intro C1 C2
  obtain ⟨hm1,hm2⟩ := third_scalar_mixed_from_solution hsol hcl hp hU hU1 ht ht1 ha hn hK hC
    hw hr hrhi hO hru hrv hpu hpv hrvv hpvv
  have he : EqOn
      (fun q => (1/(2*Real.sqrt (r q)))*partialV D r q*partialU D phi q)
      (fun q => ((1/2:ℝ)*(r q)^(-(1/2):ℝ))*partialV D r q*partialU D phi q) D := by
    intro q hq
    dsimp only
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (hrpos q hq).le]
    ring
  have he2 := Calc.iterate_partialV_congr 2 he hp
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at he2
  rw [he2, show -(1/2:ℝ) = -1/2 by ring, RiiOwnerC.riiD3Phi_integrand hsol hrpos hp]
  let B := 64+C+C1+C2
  have hc0 : 0 ≤ C := zero_le_one.trans hC
  have hc1 : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hc2 : 0 ≤ C2 := by dsimp only [C2]; positivity
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [hc0,hc1,hc2]
  have hBC : C ≤ B := by dsimp only [B]; linarith only [hc1,hc2]
  have hB1 : C1 ≤ B := by dsimp only [B]; linarith only [hc0,hc2]
  have hB2 : C2 ≤ B := by dsimp only [B]; linarith only [hc0,hc1]
  have hB64 : 64 ≤ B := by dsimp only [B]; linarith only [hc0,hc1,hc2]
  have scale {x y c : ℝ} (h : |x| ≤ c*y) (hy : 0 ≤ y) (hc : c ≤ B) :
      |x| ≤ B*y := h.trans (mul_le_mul_of_nonneg_right hc hy)
  have H := RiiOwnerC.scalarThird_polynomial_bound hB
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (scale (strip_inverse_radius_power hU hr (by norm_num : -(5/2:ℝ) ≤ 0) (by norm_num)) (by positivity) hB64)
    (scale (strip_inverse_radius_power hU hr (by norm_num : -(3/2:ℝ) ≤ 0) (by norm_num)) (by positivity) hB64)
    (scale (strip_inverse_radius_power hU hr (by norm_num : -(1/2:ℝ) ≤ 0) (by norm_num)) (by positivity) hB64)
    (scale hrv (by positivity) hBC) (scale hrvv (by positivity) hBC) (scale hrvvv (by positivity) hBC)
    (scale hpu (by positivity) hBC) (scale hm1 (by positivity) hB1) (scale hm2 (by positivity) hB2)
  rw [show (-5/2:ℝ) = -(5/2) by ring,
    show (-3/2:ℝ) = -(3/2) by ring, show (-1/2:ℝ) = -(1/2) by ring]
  apply H.trans_eq
  have he1 : U^(-(7/2):ℝ) = U^(-(5/2):ℝ)*U^(-(1:ℝ)) := by rw [← Real.rpow_add hU]; norm_num
  have he2 : U^(-(5/2):ℝ) = U^(-(3/2):ℝ)*U^(-(1:ℝ)) := by rw [← Real.rpow_add hU]; norm_num
  have he3 : U^(-(3/2):ℝ) = U^(-(1/2):ℝ)*U^(-(1:ℝ)) := by rw [← Real.rpow_add hU]; norm_num
  change B^5*_ = B^5*thirdScalarStripKernel a n t U
  dsimp only [thirdScalarStripKernel]
  simp only [he1,he2,he3]
  ring

end CriticalCollapse.RiiEps
