module

public import CriticalCollapse.Proofs.RrChainB.CurveHigherWeights
public import CriticalCollapse.Proofs.RrChainB.CurvePhysicalChartJets
public import CriticalCollapse.Proofs.RrChainC.GarfinkleLapseChart
public import CriticalCollapse.Proofs.RrChainA.CurveInclusions

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set RrChainB

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM T2, L.1755–1810).
The signed Region I lapse remainder, with its cosmological shift in the
second derivative, contributes at most order W^(m-2) to the third
power-chart derivative at the matching curve. -/
theorem rrF1T2_curveLapseRemainderWeights
    {m N x U W K A L e₁ e₂ e₃ : ℝ}
    (hm : 1 ≤ m) (hmN : m ≤ N) (hx : 0 ≤ x)
    (hIndex : 2*m*(1-x) = 1)
    (hu : 0 < U) (hu1 : U ≤ 1) (hw : 0 < W) (hw1 : W ≤ 1)
    (hK : 0 < K) (hA : 0 ≤ A)
    (hCurve : W = K*U^(2-x*(x+1)))
    (he₁ : |e₁| ≤ A*U^(3/2+(x+1)/2-x*(x+1))*W^(-m))
    (he₂ : |e₂+L/2| ≤ A*(U/W^(2*m))^(x+1))
    (he₃ : |e₃| ≤ A*(U^(x+1)*(W^(2*m))^(-x-2))) :
    let B := A*(K⁻¹+K^(-m))+|L|/2
    let j₁ := 2*m*W^(2*m-1)
    let j₂ := -(2*m)*(2*m-1)*W^(2*m-2)
    let j₃ := 2*m*(2*m-1)*(2*m-2)*W^(2*m-3)
    |j₁*e₁| ≤ (2*N)*B*W^m ∧
    |j₂*e₁+j₁^2*e₂| ≤ 2*(2*N)^2*B*W^(m-1) ∧
    |j₃*e₁+3*j₁*j₂*e₂+j₁^3*e₃| ≤ 5*(2*N)^3*B*W^(m-2) := by
  intro B j₁ j₂ j₃
  have hk1 : U^(2-x*(x+1)) = K⁻¹*W := by rw [hCurve]; field_simp
  have hβ : (2-x*(x+1))*m = (x+2)/2 := by
    have h := congrArg (fun t : ℝ => t*(x+2)) hIndex
    nlinarith only [h]
  have hk2 : U^((x+2)/2) = K^(-m)*W^m := by
    rw [← hβ, Real.rpow_mul hu.le, hk1, Real.mul_rpow (inv_nonneg.mpr hK.le) hw.le,
      Real.inv_rpow hK.le, Real.rpow_neg hK.le]
  have hsmall₁ : U^(3/2+(x+1)/2-x*(x+1)) ≤ K⁻¹*W :=
    (Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith only [hx])).trans_eq hk1
  have hsmall₂ : U^(x+1) ≤ K^(-m)*W^m :=
    (Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith only [hx])).trans_eq hk2
  have hB₁ : A*K⁻¹ ≤ B := by dsimp only [B]; nlinarith only [Real.rpow_nonneg hK.le (-m),hA,abs_nonneg L]
  have hB₃ : A*K^(-m) ≤ B := by dsimp only [B]; nlinarith only [inv_nonneg.mpr hK.le,hA,abs_nonneg L]
  have hB₂ : A*K^(-m)+|L|/2 ≤ B := by dsimp only [B]; nlinarith only [inv_nonneg.mpr hK.le,hA]
  have hW₁ : W*W^(-m) = W^(m+1-2*m) := by
    conv_lhs => lhs; rw [← Real.rpow_one W]
    rw [← Real.rpow_add hw]
    congr 1
    ring
  have b₁ : |e₁| ≤ B*W^(m+1-2*m) := calc
    _ ≤ A*(K⁻¹*W)*W^(-m) :=
      he₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall₁ hA) (by positivity))
    _ = (A*K⁻¹)*W^(m+1-2*m) := by
      rw [show A*(K⁻¹*W)*W^(-m) = (A*K⁻¹)*(W*W^(-m)) by ring,
        hW₁]
    _ ≤ _ := mul_le_mul_of_nonneg_right hB₁ (by positivity)
  have b₂' : |e₂+L/2| ≤ (A*K^(-m))*W^(m+1-4*m) := by
    rw [Real.div_rpow hu.le (Real.rpow_nonneg hw.le _),
      div_eq_mul_inv (U^(x+1)), ← Real.rpow_neg (Real.rpow_nonneg hw.le _),
      ← Real.rpow_mul hw.le] at he₂
    calc
      _ ≤ A*((K^(-m)*W^m)*W^(2*m*-(x+1))) :=
        he₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall₂ (by positivity)) hA)
      _ = _ := by
        rw [show A*((K^(-m)*W^m)*W^(2*m*-(x+1))) =
          (A*K^(-m))*(W^m*W^(2*m*-(x+1))) by ring, ← Real.rpow_add hw]
        congr 2
        nlinarith only [hIndex]
  have hW₂ : 1 ≤ W^(m+1-4*m) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hw hw1
      (show m+1-4*m ≤ 0 by linarith only [hm])
  have b₂ : |e₂| ≤ B*W^(m+1-4*m) := calc
    _ = |e₂+L/2-L/2| := by ring_nf
    _ ≤ |e₂+L/2|+|L/2| := abs_sub _ _
    _ ≤ (A*K^(-m))*W^(m+1-4*m)+(|L|/2)*W^(m+1-4*m) := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact add_le_add b₂' (le_mul_of_one_le_right (by positivity) hW₂)
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hB₂ (by positivity)
  have b₃ : |e₃| ≤ B*W^(m+1-6*m) := by
    rw [← Real.rpow_mul hw.le] at he₃
    calc
      _ ≤ A*((K^(-m)*W^m)*W^(2*m*(-x-2))) :=
        he₃.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall₂ (by positivity)) hA)
      _ = (A*K^(-m))*W^(m+1-6*m) := by
        rw [show A*((K^(-m)*W^m)*W^(2*m*(-x-2))) =
          (A*K^(-m))*(W^m*W^(2*m*(-x-2))) by ring, ← Real.rpow_add hw]
        congr 2
        nlinarith only [hIndex]
      _ ≤ _ := mul_le_mul_of_nonneg_right hB₃ (by positivity)
  simpa only [add_sub_cancel_right, show m+1-2 = m-1 by ring, show m+1-3 = m-2 by ring]
    using RrChainB.rr64A_curvePowerJetWeights hm hmN hw b₁ b₂ b₃

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM T2, L.1805–1810).
The third within-fibre jet of the anomaly-subtracted lapse is the
exact Garfinkle leading term plus the real-index Region I error.
The source jet hypotheses use the within-domain Region I partials. -/
theorem rrF1T2_curveThirdLapseRemainder
    {D : Set (ℝ × ℝ)} {E : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    {u a b c m N K A Λ : ℝ}
    (hab : a < b) (hb : b < 0) (hua : u ≤ a)
    (hm : 1 ≤ m) (hmN : m ≤ N) (hIndex : 2*m*(1-c^2) = 1)
    (hu1 : |u| ≤ 1) (hb1 : |b| ≤ 1) (hK : 0 < K) (hA : 0 ≤ A)
    (hD : UniqueDiffOn ℝ D) (hE : ContDiffOn ℝ 3 E D)
    (hFibre : ∀ v ∈ Icc a b, (u,v) ∈ D) :
    let X := |u|
    let V := -|b|^(1/(2*m))
    let W := -V
    let J := Icc (-|a|^(1/(2*m))) V
    let G := fun w => Real.log (2*m*|w|^(2*m-1)*
      garfinkleOmega2 c (u,-|w|^(2*m)))
    let e₁ := partialV D E (u,b)
    let e₂ := partialV D (partialV D E) (u,b)
    let e₃ := partialV D (partialV D (partialV D E)) (u,b)
    W = K*X^(2-c^2*(c^2+1)) →
    |e₁| ≤ A*X^(3/2+(c^2+1)/2-c^2*(c^2+1))*W^(-m) →
    |e₂+Λ/2| ≤ A*(X/W^(2*m))^(c^2+1) →
    |e₃| ≤ A*(X^(c^2+1)*(W^(2*m))^(-c^2-2)) →
    ContDiffOn ℝ 3 F J →
    EqOn F (fun w => G w+E (u,outgoingPowerInverse m w)) J →
    |iteratedDerivWithin 3 F J V -
      4*c^2*iteratedDerivWithin 3
        (fun w => Real.log (1+|w|^m*X^(-(1:ℝ)/2))) J V| ≤
      5*(2*N)^3*(A*(K⁻¹+K^(-m))+|Λ|/2)*W^(m-2) := by
  intro X V W J G e₁ e₂ e₃ hCurve h₁ h₂ h₃ hF hEq
  have hm0 : 0 < m := by linarith only [hm]
  have hu : u < 0 := hua.trans_lt (hab.trans hb)
  have hW : 0 < W := by
    dsimp only [W,V]
    rw [neg_neg]
    exact Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _
  have hW1 : W ≤ 1 := by
    dsimp only [W,V]
    rw [neg_neg]
    exact Real.rpow_le_one (abs_nonneg _) hb1 (by positivity)
  obtain ⟨hJ,hSmooth,hJets⟩ := rr64A_physicalChartJets hab hb hm0 hD hE hFibre
  have hV : V ∈ J := ⟨hJ.le,le_rfl⟩
  let P := fun w => E (u,outgoingPowerInverse m w)
  have hJet := (hJets V hV).2.2
  change iteratedDerivWithin 3 P J V = _ at hJet
  rw [rrF1ChDef_powerInverse_left hm0 hb] at hJet
  have hErr := (rrF1T2_curveLapseRemainderWeights hm hmN (sq_nonneg c) hIndex
    (abs_pos.mpr hu.ne) hu1 hW hW1 hK hA hCurve h₁ h₂ h₃).2.2
  have hGS : ContDiffOn ℝ 3 G J := (hF.sub hSmooth).congr (by
    intro w hw
    change G w = F w-P w
    rw [hEq hw]
    change G w = G w+P w-P w
    ring)
  have hNeg (w : ℝ) (hw : w ∈ J) : w < 0 ∧ u ≤ -|w|^(2*m) := by
    have hw0 : w < 0 := hw.2.trans_lt (neg_pos.mp hW)
    have ha0 := hab.trans hb
    have hwA : -|a|^(1/(2*m)) ≤ w := hw.1
    have hA0 : -|a|^(1/(2*m)) < 0 :=
      neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ha0.ne) _)
    have hmapped := (rrF1ChDef_powerInverseGeometry hm0).2.monotoneOn hA0 hw0 hwA
    rw [rrF1ChDef_powerInverse_left hm0 ha0] at hmapped
    refine ⟨hw0,hua.trans ?_⟩
    simpa only [outgoingPowerInverse,abs_of_neg hw0] using hmapped
  have hcIndex : 2*m*c^2 = 2*m-1 := by nlinarith only [hIndex]
  have hG := rrF1T2_garfinkleChartLapseJets hu hm0 hcIndex hNeg (by decide : 0 < 3) hV
  change iteratedDerivWithin 3 G J V = _ at hG
  rw [iteratedDerivWithin_congr hEq hV,
    iteratedDerivWithin_fun_add hV (uniqueDiffOn_Icc hJ) (hGS V hV) (hSmooth V hV),
    hG,add_sub_cancel_left,hJet]
  exact hErr

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM §§3.4 T2, T4).
The actual negative matching coordinate has the required power-law
identity, with epsilon-uniform inverse coefficient bounds. -/
theorem rrF1T2_uniformCurveLapseCoefficient {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∀ c eps m : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      0 ≤ eps → eps ≤ 1/16 → 1 ≤ m →
      let x := (NCData.cEps c eps)^2
      2*m*(1-x) = 1 →
      let K := (NCData.curveCoeffEps c Λ eps)^(1/(2*m))
      0 < K ∧ K⁻¹+K^(-m) ≤ B ∧
      ∀ u : ℝ, |NCData.vCurveEps c Λ eps u|^(1/(2*m)) = K*|u|^(2-x*(x+1)) := by
  obtain ⟨k,hk,_,_,H⟩ := Rrx294.rrP_uniformCurveCoefficient hn hΛ
  let k₀ := min 1 k
  have hk₀ : 0 < k₀ := lt_min one_pos hk
  have hk₁ : k₀ ≤ 1 := min_le_left _ _
  refine ⟨2*k₀⁻¹,by positivity,?_⟩
  intro c eps m hc hε he hm x hIndex K
  let Q := NCData.curveCoeffEps c Λ eps
  have hQlo : k₀ ≤ Q := (min_le_right _ _).trans (H c eps hc hε he).1
  have hQ : 0 < Q := hk₀.trans_le hQlo
  have hm0 : 0 < 2*m := by linarith only [hm]
  have hneg : -(1/(2*m)) ∈ Icc (-1:ℝ) 0 := by
    refine ⟨?_,neg_nonpos.mpr (by positivity)⟩
    have h := (div_le_one hm0).2 (by linarith only [hm] : (1:ℝ) ≤ 2*m)
    linarith only [h]
  have hb (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 0) : Q^t ≤ k₀⁻¹ := calc
    _ ≤ k₀^t := Real.rpow_le_rpow_of_nonpos hk₀ hQlo ht.2
    _ ≤ _ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hk₀ hk₁ ht.1
  have hi : K⁻¹ = Q^(-(1/(2*m))) := by
    dsimp only [K,Q]
    rw [Real.rpow_neg hQ.le]
  have hr : K^(-m) = Q^(-(1:ℝ)/2) := by
    change (Q^(1/(2*m)))^(-m) = _
    rw [← Real.rpow_mul hQ.le, show (1/(2*m))*(-m) = -(1:ℝ)/2 by field_simp]
  refine ⟨Real.rpow_pos_of_pos hQ _,?_ ,?_⟩
  · rw [hi,hr]
    linarith only [hb _ hneg,hb (-(1:ℝ)/2) (by constructor <;> norm_num)]
  · intro u
    have hx : NCData.cEps c eps ≠ 0 := by
      intro h
      have hzero : x = 0 := by simp [x,h]
      rw [hzero] at hIndex
      linarith only [hIndex,hm]
    rw [RrChainA.rrP_curveFormula hx,abs_neg,abs_of_nonneg (by change 0 ≤ Q*|u|^(x+2); positivity),
      Real.mul_rpow hQ.le (Real.rpow_nonneg (abs_nonneg u) _),← Real.rpow_mul (abs_nonneg u)]
    change K*|u|^((x+2)*(1/(2*m))) = _
    have hpow : (x+2)*(1/(2*m)) = 2-x*(x+1) := by
      field_simp
      have h := congrArg (fun y : ℝ => y*(x+2)) hIndex
      nlinarith only [h]
    rw [hpow]

end CriticalCollapse.RrChainC
