module

public import CriticalCollapse.Proofs.Rii283.BoundaryControl
public import CriticalCollapse.Proofs.Rii283.CurveCalculus
public import CriticalCollapse.Proofs.RrChainB.CurveData

@[expose] public section

namespace CriticalCollapse.Prio12
open Set

/-- RR-64-A (B1)–(B2), RR-64A-CLOSE §2.2. The exact approximate-radius
formula and the two radius errors give the relative outgoing scalar error
for every real perturbed parameter. -/
theorem rr64A_curveOutgoingResidual {c Λ u r ν f fa C Kmax : ℝ}
    (hΛ : Λ < 0) (hu : u < 0) (hU : |u| ≤ 1)
    (hc0 : (3/4 : ℝ) ≤ c^2) (hc1 : c^2 < 1)
    (hr : 0 ≤ r) (hν : 1/4 ≤ ν) (hC : 0 ≤ C)
    (hKmax : Riid288.curveK c Λ ≤ Kmax)
    (hR : |r-(vCurve c Λ u+|u|)/2| ≤ C*|u|^3)
    (hνerr : |ν-1/2| ≤ C*|u|^(2-alphaC c))
    (hfa : fa = Real.sqrt r*f/ν*dvRA c Λ (u,vCurve c Λ u) /
      Real.sqrt (|u|/2)) :
    let A := 2*C+Kmax
    let B := 4*(C+1/4)
    |ν-dvRA c Λ (u,vCurve c Λ u)| ≤ (C+1/4)*|u|^(2-alphaC c) ∧
    |f-fa| ≤ (A+B+A*B)*|u|^(2-alphaC c)*|f| := by
  intro A B
  let K := Riid288.curveK c Λ
  let β := 2-alphaC c
  let U := |u|
  let k := 1/(2*(c^2+2))
  have hcpos : 0 < c^2 := by linarith
  have hcne : c ≠ 0 := sq_pos_iff.mp hcpos
  have hU0 : 0 < U := abs_pos.mpr hu.ne
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  have hβ : 0 ≤ β := (Riid288.curveC_exponents hc0 hc1).2.1.le
  have hβ2 : β ≤ 2 := by
    dsimp [β,alphaC]
    have : 0 ≤ c^2*(c^2+1) := by positivity
    linarith
  have hβq : β ≤ c^2+1 := by
    have := (RrChainB.rr64A_curveMargins hc0 hc1.le).1
    change β ≤ c^2+1
    dsimp [β,alphaC]
    linarith
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk' : k ≤ 1/4 := by
    dsimp [k]
    apply (div_le_iff₀ (by positivity : 0 < 2*(c^2+2))).mpr
    nlinarith [sq_nonneg c]
  have hv : |vCurve c Λ u| = K*U^(c^2+2) := by
    rw [Riid288.vCurve_eq hcpos,abs_neg,abs_of_nonneg
      (mul_nonneg hK.le (Real.rpow_nonneg hU0.le _))]
  have hRad := Rii283.scalarApproxOnCurveC_radius_factor hU0 hU hβ hβ2 hβq
    hK.le hC hv hR
  have hA : 0 ≤ A := by dsimp [A]; linarith only [hKmax,hK,hC]
  have hRad' : |r-U/2| ≤ A*U^β*(U/2) := hRad.trans (by dsimp [A]; gcongr)
  have hda : dvRA c Λ (u,vCurve c Λ u) = 1/2+k*U^β :=
    Rii295.dvRA_on_curveC hcne hΛ.ne hu
  have ht : 0 ≤ U^β := Real.rpow_nonneg hU0.le _
  have hF := Rii283.scalarApproxOnCurveC_factor_bound (half_pos hU0) hr hA hC
    hk ht (Real.rpow_le_one hU0.le hU hβ) hν hRad' hνerr hda
  have hF' : |(Real.sqrt r/Real.sqrt (U/2)) *
      (dvRA c Λ (u,vCurve c Λ u)/ν)-1| ≤ (A+B+A*B)*U^β := by
    apply hF.trans
    have hB : 4*(C+k) ≤ B := by dsimp [B]; linarith
    gcongr
  refine ⟨?_,?_⟩
  · rw [hda]
    calc
      _ = |(ν-1/2)-k*U^β| := by congr 1; ring
      _ ≤ |ν-1/2|+|k*U^β| := abs_sub _ _
      _ ≤ (C+1/4)*U^β := by
        rw [abs_of_nonneg (mul_nonneg hk ht)]
        linarith only [hνerr,mul_le_mul_of_nonneg_right hk' ht]
  · rw [hfa]
    have hidentity : f-Real.sqrt r*f/ν*dvRA c Λ (u,vCurve c Λ u)/
        Real.sqrt (U/2) = -((Real.sqrt r/Real.sqrt (U/2))*
        (dvRA c Λ (u,vCurve c Λ u)/ν)-1)*f := by ring
    rw [hidentity,abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_right hF' (abs_nonneg f)

/-- RR-64-A (B2), RR-64A-CLOSE §2.2. Equality of the two curve traces fixes
the incoming scalar error, including at closed endpoints with unique
within-interval derivatives. -/
theorem rr64A_curveIncomingResidual {D E : Set (ℝ × ℝ)} {S : Set ℝ}
    {φ φa : ℝ × ℝ → ℝ} {c Λ u M : ℝ}
    (hΛ : Λ < 0) (hc : c ≠ 0) (hu : u < 0)
    (hφ : DifferentiableOn ℝ φ D) (hφa : DifferentiableOn ℝ φa E)
    (hD : MapsTo (fun t => (t,vCurve c Λ t)) S D)
    (hE : MapsTo (fun t => (t,vCurve c Λ t)) S E)
    (huS : u ∈ S) (hS : UniqueDiffWithinAt ℝ S u)
    (hInit : EqOn (fun t => φ (t,vCurve c Λ t)) (fun t => φa (t,vCurve c Λ t)) S)
    (hOut : |partialV D φ (u,vCurve c Λ u)-partialV E φa (u,vCurve c Λ u)| ≤
      M * |u|^(3/2-alphaC c) * |vCurve c Λ u|^(-1/2 : ℝ)) :
    |partialU D φ (u,vCurve c Λ u)-partialU E φa (u,vCurve c Λ u)| ≤
      ((c^2+2)*M)*|u|^(1-alphaC c)*Real.sqrt (|vCurve c Λ u|/|u|) := by
  let U := |u|
  let Y := |vCurve c Λ u|
  let k := Riid288.curveK c Λ*(c^2+2)*U^(c^2+1)
  have hk : 0 ≤ k := by
    have := Riid288.curveK_pos c hΛ
    dsimp [k]
    positivity
  have hU : 0 < U := abs_pos.mpr hu.ne
  have hv : vCurve c Λ u < 0 := by
    rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc)]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos c hΛ) (Real.rpow_pos_of_pos hU _))
  have hY : 0 < Y := abs_pos.mpr hv.ne
  have hspeed : k*U = (c^2+2)*Y := Rii283.vCurve_speed_normalized hc hΛ hu
  have H := Rii283.scalarApproxOnCurveC_incoming_identity hφ hφa hD hE huS hS
    (Rii283.vCurve_hasDerivAt hc hu).hasDerivWithinAt hInit
  rw [H]
  calc
    _ = k*|partialV D φ (u,vCurve c Λ u)-partialV E φa (u,vCurve c Λ u)| := by
        change abs (_ - (_ + k * _)) = _
        rw [show ∀ a b : ℝ, a - (a + k*b) = -(k*b) by
          intros
          ring,
          abs_neg,abs_mul,abs_of_nonneg hk]
    _ ≤ k*(M*U^(3/2-alphaC c)*Y^(-1/2 : ℝ)) := mul_le_mul_of_nonneg_left hOut hk
    _ = _ := by
      rw [show k = (c^2+2)*Y/U from (eq_div_iff hU.ne').mpr hspeed]
      rw [Real.sqrt_eq_rpow,Real.div_rpow hY.le hU.le]
      have hYpow : Y*Y^(-1/2 : ℝ) = Y^(1/2 : ℝ) := calc
        _ = Y^(1:ℝ)*Y^(-1/2 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hY]; norm_num
      have hUpow : U^(3/2-alphaC c)/U = U^(1-alphaC c)/U^(1/2 : ℝ) := calc
        _ = U^(3/2-alphaC c)/U^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hU,← Real.rpow_sub hU]; congr 1; ring
      calc
        _ = (c^2+2)*M*(U^(3/2-alphaC c)/U)*(Y*Y^(-1/2 : ℝ)) := by ring
        _ = _ := by rw [hYpow,hUpow]; ring

/-- RR-64-A (B2), RR-64A-CLOSE §2.2. The Garfinkle-scale outgoing
curve bound changes the relative error into the absolute scalar datum
with the precise incoming and outgoing weights. -/
theorem rr64A_curvePhysicalResidual {U Y c α f fa C M : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hY : 0 < Y) (hYU : Y ≤ U)
    (hc : |c| ≤ 1) (hα : α ≤ 2) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hf : |f-c/(Y+Real.sqrt (U*Y))| ≤ C*U^(1-α))
    (hfa : |f-fa| ≤ M*U^(2-α)*|f|) :
    |f-fa| ≤ (M*(1+C))*U^(3/2-α)*Y^(-1/2 : ℝ) := by
  let Q := Real.sqrt (U*Y)
  have hQ : 0 < Q := Real.sqrt_pos.mpr (mul_pos hU hY)
  have hQle : Q ≤ U := by
    dsimp [Q]
    exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hYU hU.le)).trans_eq
      (by rw [← pow_two,Real.sqrt_sq hU.le])
  have hG : |c/(Y+Q)| ≤ 1/Q := by
    rw [abs_div,abs_of_pos (add_pos hY hQ)]
    exact (div_le_div_of_nonneg_right hc (add_nonneg hY.le hQ.le)).trans
      (one_div_le_one_div_of_le hQ (le_add_of_nonneg_left hY.le))
  have hpow : U^(1-α) ≤ 1/Q := calc
    _ ≤ U^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
    _ = 1/U := by rw [Real.rpow_neg_one,one_div]
    _ ≤ _ := one_div_le_one_div_of_le hQ hQle
  have hF : |f| ≤ (1+C)/Q := calc
    _ ≤ |f-c/(Y+Q)| + |c/(Y+Q)| := by
      simpa only [sub_add_cancel] using abs_add_le (f-c/(Y+Q)) (c/(Y+Q))
    _ ≤ C*(1/Q)+1/Q := add_le_add (hf.trans (mul_le_mul_of_nonneg_left hpow hC)) hG
    _ = _ := by ring
  refine hfa.trans ((mul_le_mul_of_nonneg_left hF (by positivity)).trans_eq ?_)
  have hScale : U^(2-α)/Q = U^(3/2-α)*Y^(-1/2 : ℝ) := by
    dsimp [Q]
    rw [Real.sqrt_mul hU.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,div_mul_eq_div_div,
      ← Real.rpow_sub hU,div_eq_mul_inv,← Real.rpow_neg hY.le]
    congr 2 <;> ring
  calc
    _ = M*(1+C)*(U^(2-α)/Q) := by ring
    _ = _ := by rw [hScale]; ring

end CriticalCollapse.Prio12
