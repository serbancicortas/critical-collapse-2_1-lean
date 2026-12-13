module

public import CriticalCollapse.Proofs.Prio12.FirstStripThetaNormalization
public import CriticalCollapse.Proofs.GarfExact.Exact
public import CriticalCollapse.Proofs.RrChainA.CurveComparison
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry

@[expose] public section

namespace CriticalCollapse.Prio12

/-- RR-64-A (A3), the weighted scalar datum from the physical radius
and scalar rows on the matching curve at the real exponent x. A bound
Kmax for the curve coefficient fixes the error coefficient uniformly. -/
theorem rr64A_physicalThetaEstimate {U Y K Kmax c r ν f C : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hY : 0 < Y) (hYU : Y ≤ U)
    (hK : 0 < K) (hKmax : K ≤ Kmax)
    (hc0 : (3/4 : ℝ) ≤ c^2) (hc1 : c^2 ≤ 1)
    (hC : 0 ≤ C) (hν : (1 : ℝ)/4 ≤ ν)
    (hCurve : Y = K*U^(c^2+2))
    (hr : |r-(U-Y)/2| ≤ C*U^3)
    (hV : |ν-1/2| ≤ C*U^(2-c^2*(c^2+1)))
    (hf : |f-c/(Y+Real.sqrt (U*Y))| ≤ C*U^(1-c^2*(c^2+1))) :
    let B := C+Real.sqrt Kmax
    |r*f^2/ν-c^2/Y| ≤ (8*B*(1+B)^2+B*(2+B))*U^(2-c^2*(c^2+1))/Y := by
  intro B
  let x := c^2
  let β := 2-x*(x+1)
  let e := U^β
  let s := Real.sqrt (Y/U)
  let Z := Real.sqrt (U*Y)
  have hb0 : 0 ≤ β := by
    have h := mul_le_mul hc1 (show x+1 ≤ 2 by linarith only [hc1]) (by positivity) zero_le_one
    linarith only [h]
  have hb2 : β ≤ 2 := by
    dsimp [β,x]
    nlinarith only [sq_nonneg c,sq_nonneg (c^2)]
  have hbS : β ≤ (x+1)/2 := by
    have H : 0 ≤ (x-3/4)*(x+9/4) :=
      mul_nonneg (sub_nonneg.mpr hc0) (by linarith only [hc0])
    dsimp [β]
    nlinarith only [H]
  have he : e ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg hU.le _,Real.rpow_le_one hU.le hU1 hb0⟩
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = Y/U := Real.sq_sqrt (div_nonneg hY.le hU.le)
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hU).mpr hYU)
  have hZ2 : Z^2 = U*Y := Real.sq_sqrt (mul_nonneg hU.le hY.le)
  have hZ0 : 0 < Z := Real.sqrt_pos.mpr (mul_pos hU hY)
  have hZ : Z = U*s := by
    have hSq : Z^2 = (U*s)^2 := by
      rw [hZ2,mul_pow,hs2]
      field_simp
    exact (sq_eq_sq₀ hZ0.le (mul_nonneg hU.le hs0)).mp hSq
  have hYe : Y = Z*s := by
    rw [hZ,mul_assoc,← pow_two,hs2]
    field_simp
  have hsE : s ≤ Real.sqrt Kmax*e := by
    have hsF : s = Real.sqrt K*U^((x+1)/2) := by
      have hYF : Y/U = K*U^(x+1) := by
        rw [hCurve,mul_div_assoc,← Real.rpow_sub_one hU.ne']
        congr 2
        ring
      unfold s
      rw [hYF,Real.sqrt_mul hK.le,Real.sqrt_eq_rpow (U^(x+1)),← Real.rpow_mul hU.le]
      congr 2
      ring
    rw [hsF]
    exact mul_le_mul (Real.sqrt_le_sqrt hKmax)
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 hbS)
      (Real.rpow_nonneg hU.le _) (Real.sqrt_nonneg _)
  have hce : |c| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_one.mpr hc1
  have hB : 0 ≤ B := add_nonneg hC (Real.sqrt_nonneg _)
  have hR : |r/U-1/2| ≤ B*e := by
    have hmain : |(r-(U-Y)/2)/U| ≤ C*U^2 := by
      rw [abs_div,abs_of_pos hU]
      apply (div_le_iff₀ hU).2
      calc
        _ ≤ C*U^3 := hr
        _ = _ := by ring
    have hsq : s^2/2 ≤ Real.sqrt Kmax*e := by
      have hss := mul_le_mul_of_nonneg_left hs1 hs0
      rw [← pow_two, mul_one] at hss
      linarith only [hss,hsE,hs0]
    have hp := Real.rpow_le_rpow_of_exponent_ge hU hU1 hb2
    rw [Real.rpow_two] at hp
    rw [show r/U-1/2 = (r-(U-Y)/2)/U-s^2/2 by rw [hs2]; field_simp; ring]
    calc
      _ ≤ |(r-(U-Y)/2)/U|+|s^2/2| := abs_sub _ _
      _ ≤ C*e+Real.sqrt Kmax*e := by
        rw [abs_of_nonneg (by positivity : 0 ≤ s^2/2)]
        exact add_le_add (hmain.trans (mul_le_mul_of_nonneg_left hp hC)) hsq
      _ = _ := by dsimp [B]; ring
  have hP : |Z*f-c| ≤ B*e := by
    have hmain : |Z*(f-c/(Y+Z))| ≤ C*e := by
      rw [abs_mul,abs_of_pos hZ0]
      refine (mul_le_mul_of_nonneg_left hf hZ0.le).trans ?_
      rw [hZ]
      calc
        U*s*(C*U^(1-x*(x+1))) ≤ U*1*(C*U^(1-x*(x+1))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 hU.le) (by positivity)
        _ = C*e := by
          rw [mul_one,mul_left_comm]
          have hPow : U*U^(1-x*(x+1)) = e := by
            calc
              U * U^(1-x*(x+1)) = U^(1:ℝ) * U^(1-x*(x+1)) := by rw [Real.rpow_one]
              _ = e := by rw [← Real.rpow_add hU]; congr 1; dsimp [β]; ring
          rw [hPow]
    have hRat : |Z*(c/(Y+Z))-c| ≤ Real.sqrt Kmax*e := by
      have hsD : 0 < 1+s := by linarith only [hs0]
      have hid : Z*(c/(Y+Z))-c = -c*s/(1+s) := by
        rw [hYe,show Z*s+Z = Z*(1+s) by ring]
        field_simp
        ring
      rw [hid,abs_div,abs_mul,abs_neg,abs_of_pos hsD,abs_of_nonneg hs0]
      apply (div_le_iff₀ hsD).2
      exact (mul_le_mul_of_nonneg_right hce hs0).trans (by
        rw [one_mul]
        exact hsE.trans (le_mul_of_one_le_right (mul_nonneg (Real.sqrt_nonneg Kmax) he.1)
          (by linarith only [hs0])))
    calc
      _ ≤ |Z*(f-c/(Y+Z))|+|Z*(c/(Y+Z))-c| := by
        rw [show Z*f-c = Z*(f-c/(Y+Z))+(Z*(c/(Y+Z))-c) by ring]
        exact abs_add_le _ _
      _ ≤ C*e+Real.sqrt Kmax*e := add_le_add hmain hRat
      _ = _ := by dsimp [B]; ring
  have hV' := hV.trans (mul_le_mul_of_nonneg_right
    (show C ≤ B from le_add_of_nonneg_right (Real.sqrt_nonneg _)) he.1)
  have H := rr64A_normalizedThetaEstimate he hB hce hν hR hV' hP
  have hν0 : 0 < ν := by linarith
  have H' : |Y*(r*f^2/ν-c^2/Y)| ≤ (8*B*(1+B)^2+B*(2+B))*e := by
    convert H using 2
    rw [mul_pow,hZ2]
    field_simp
  rw [abs_mul,abs_of_pos hY] at H'
  exact (le_div_iff₀ hY).2 (by simpa only [mul_comm] using H')

/-- RR-64-A (A3), a single cutoff gives the one-quarter radius
error bound throughout the perturbed family. The upper bound on x is
fixed before the cone and can be taken to be the unperturbed c². -/
theorem rr64A_thetaSmallnessUniform {xMax C : ℝ}
    (hx0 : 0 ≤ xMax) (hx1 : xMax < 1) (hC : 0 ≤ C) :
    ∃ U₀ ∈ Set.Ioc (0:ℝ) 1, ∀ x ∈ Set.Icc (0:ℝ) xMax, ∀ U ∈ Set.Ioc (0:ℝ) U₀,
      C*U^(2-x*(x+1)) ≤ 1/4 := by
  let β := 2-xMax*(xMax+1)
  let v := 1/(4*(1+C))
  let U₀ := v^(1/β)
  have hβ : 0 < β := by
    have hlt := mul_lt_mul_of_pos_right hx1 (show 0 < xMax+1 by positivity)
    dsimp [β]
    linarith only [hlt,hx1]
  have hv : 0 < v := by dsimp [v]; positivity
  have hv1 : v ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hC])
  have hU₀ : U₀ ∈ Set.Ioc (0:ℝ) 1 := ⟨Real.rpow_pos_of_pos hv _,
    Real.rpow_le_one hv.le hv1 (one_div_nonneg.mpr hβ.le)⟩
  refine ⟨U₀,hU₀,?_⟩
  intro x hx U hU
  have hβx : β ≤ 2-x*(x+1) := by
    dsimp [β]
    have hle := mul_le_mul hx.2 (show x+1 ≤ xMax+1 by linarith only [hx.2]) (show 0 ≤ x+1 by linarith only [hx.1]) hx0
    linarith only [hle]
  have hP : U₀^β = v := by
    change (v^(1/β))^β = v
    rw [← Real.rpow_mul hv.le,one_div_mul_cancel hβ.ne',Real.rpow_one]
  calc
    _ ≤ C*U^β := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU.1 (hU.2.trans hU₀.2) hβx) hC
    _ ≤ C*U₀^β := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hU.1.le hU.2 hβ.le) hC
    _ = C*v := by rw [hP]
    _ ≤ 1/4 := by
      dsimp [v]
      rw [mul_one_div]
      exact (div_le_iff₀ (by positivity)).2 (by ring_nf; linarith)

/-- RR-64-A (A3), the θ datum at a point of the actual matching
curve. The outgoing radius derivative is bounded below by restricting to
the range in which its proved curve error is at most one quarter. -/
theorem rr64A_matchingCurveTheta {c Λ eps u r ν f C Kmax : ℝ}
    (hΛ : Λ < 0) (hU0 : u < 0) (hU1 : |u| ≤ 1) (hr0 : 0 ≤ r)
    (hc0 : (3/4 : ℝ) ≤ (NCData.cEps c eps)^2) (hc1 : (NCData.cEps c eps)^2 ≤ 1)
    (hC : 0 ≤ C) (hKmax : NCData.curveCoeffEps c Λ eps ≤ Kmax)
    (hp : u ≤ NCData.vCurveEps c Λ eps u)
    (hr : |r-(|u|-|NCData.vCurveEps c Λ eps u|)/2| ≤ C*|u|^3)
    (hV : |ν-1/2| ≤ C*|u|^(2-NCData.alphaEps c eps))
    (hVsmall : C*|u|^(2-NCData.alphaEps c eps) ≤ 1/4)
    (hf : |f-GarfExact.phiV (NCData.cEps c eps) (u,NCData.vCurveEps c Λ eps u)| ≤
      C*|u|^(1-NCData.alphaEps c eps)) :
    let x := (NCData.cEps c eps)^2
    let Y := |NCData.vCurveEps c Λ eps u|
    let B := C+Real.sqrt Kmax
    let θ := Real.sqrt r*f/ν
    |θ^2*ν-x/Y| ≤ (8*B*(1+B)^2+B*(2+B))*|u|^(2-NCData.alphaEps c eps)/Y := by
  intro x Y B θ
  let ce := NCData.cEps c eps
  let v := NCData.vCurveEps c Λ eps u
  let K := NCData.curveCoeffEps c Λ eps
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
  have hv : v < 0 := NCData.vCurveEps_neg c Λ eps u hΛ hce hU0
  have hY : 0 < Y := abs_pos.mpr hv.ne
  have hYU : Y ≤ |u| := by
    change |v| ≤ |u|
    rw [abs_of_neg hv,abs_of_neg hU0]
    exact neg_le_neg hp
  have hK : 0 < K := RrChainA.rrP_curveCoefficient_pos hΛ
  have hWidth : Y = K*|u|^(x+2) := by
    change |v| = _
    dsimp only [v]
    rw [RrChainA.rrP_curveFormula hce,abs_neg,abs_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hU0.ne) _))]
  have hΦ : GarfExact.phiV ce (u,v) = ce/(Y+Real.sqrt (|u| * Y)) := by
    unfold GarfExact.phiV GarfExact.a GarfExact.b
    change ce/(Real.sqrt (-v)*(Real.sqrt (-u)+Real.sqrt (-v))) = _
    have hYeq : Y = -v := abs_of_neg hv
    rw [hYeq,abs_of_neg hU0,Real.sqrt_mul (neg_nonneg.mpr hU0.le)]
    rw [mul_add,← pow_two,Real.sq_sqrt (neg_nonneg.mpr hv.le)]
    congr 1
    ring
  rw [hΦ] at hf
  have hν : (1:ℝ)/4 ≤ ν := by
    linarith only [(abs_le.mp (hV.trans hVsmall)).1]
  have hν0 : ν ≠ 0 := by linarith only [hν]
  have H := rr64A_physicalThetaEstimate (abs_pos.mpr hU0.ne) hU1 hY hYU hK hKmax
    hc0 hc1 hC hν hWidth hr hV hf
  have hForm : θ^2*ν = r*f^2/ν := by
    dsimp [θ]
    rw [div_pow,mul_pow,Real.sq_sqrt hr0]
    field_simp
  rw [hForm]
  exact H

end CriticalCollapse.Prio12
