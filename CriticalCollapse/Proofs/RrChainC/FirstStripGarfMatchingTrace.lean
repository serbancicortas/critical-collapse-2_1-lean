module

public import CriticalCollapse.Proofs.RrChainC.FirstStripIncomingCurve
public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set NCData Elem Rrx294 RrChainA

/-- RR-64-B1, RR64B-CLOSE §4.1. The physical Garfinkle derivative on
the clipped matching curve differs from the incoming leading term by
the required uniform weight. This formulation takes the exact rational
Garfinkle derivative used by the prescribed Region I supplier. -/
theorem rr64b1_garfMatchingIncoming {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ L > 0, ∀ {c eps u : ℝ}, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      eps ∈ Ioc (0 : ℝ) (1/16) → u ∈ Ico (-1 : ℝ) 0 →
      let d := cEps c eps
      abs (GarfExact.phiU d (u,vCurveEps c Λ eps u)-d/|u|) ≤ L*|u|^(1-alphaC d) := by
  obtain ⟨_,_,Kmax,hKmax,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  refine ⟨Real.sqrt Kmax,Real.sqrt_pos.2 hKmax,?_⟩
  intro c eps u hc he hu d
  have hpar := rrP_sourceParameterBounds hn hc
  have hshift := rrP_parameterShifts hpar.1 hpar.2 he.1.le he.2
  have ha : 3/4 ≤ d^2 := hshift.2.2.2.1.le
  have ha₁ : d^2 < 1 := hshift.2.2.2.2.1.trans_lt hpar.2
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans hshift.2.2.2.1)
  have hd₁ : |d| ≤ 1 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  let U := |u|
  let K := curveCoeffEps c Λ eps
  let V := vCurveEps c Λ eps u
  let x := Real.sqrt U
  let q := Real.sqrt K*U^((d^2+1)/2)
  have hU : 0 < U := abs_pos.mpr hu.2.ne
  have hU₁ : U ≤ 1 := by dsimp only [U]; rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hx := Real.sqrt_pos.2 hU
  have hx2 : x^2 = U := Real.sq_sqrt hU.le
  have hK₁ : K ≤ Kmax := (HK c eps hc he.1.le he.2).2
  have hV : -V = K*U^(d^2+2) := by dsimp only [V,K,U,d]; rw [rrP_curveFormula hd,neg_neg]
  have hK : 0 ≤ K := by
    have hv := neg_pos.mpr (vCurveEps_neg c Λ eps u hΛ hd hu.2)
    change 0 < -V at hv
    rw [hV] at hv
    exact le_of_lt (pos_of_mul_pos_left hv (Real.rpow_nonneg hU.le _))
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hroot : Real.sqrt (-V) = x*q := by
    rw [hV,Real.sqrt_mul hK]
    dsimp only [x,q]
    calc
      Real.sqrt K * Real.sqrt (U^(d^2+2)) =
          Real.sqrt K * U ^ (1/2+(d^2+1)/2 : ℝ) := by
        rw [Real.sqrt_eq_rpow (U^(d^2+2)),← Real.rpow_mul hU.le]
        congr 2
        ring
      _ = _ := by
        rw [Real.rpow_add hU,← Real.sqrt_eq_rpow U]
        ring
  have haG : GarfExact.a (u,V) = x := by
    unfold GarfExact.a
    dsimp only [x,U]
    rw [abs_of_neg hu.2]
  have hden : GarfExact.a (u,V)*(GarfExact.a (u,V)+GarfExact.b (u,V)) = U*(1+q) := by
    rw [haG]
    change x*(x+Real.sqrt (-V)) = U*(1+q)
    rw [hroot,← hx2]
    ring
  change abs (GarfExact.phiU d (u,V)-d/U) ≤ _
  rw [GarfExact.phiU,hden,show d/(U*(1+q))-d/U = -(d/U)*(q/(1+q)) by
    field_simp [hU.ne',show 1+q ≠ 0 by positivity]; ring]
  have hfrac : q/(1+q) ≤ q := div_le_self hq (by linarith only [hq])
  have hpow : (d^2-1)/2 ≥ 1-alphaC d := by
    dsimp [alphaC]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ d^2+5/4 by positivity)]
  rw [abs_mul,abs_neg,abs_div,abs_of_pos hU,abs_of_nonneg (div_nonneg hq (by positivity))]
  calc
    _ ≤ (1/U)*q := mul_le_mul (div_le_div_of_nonneg_right hd₁ hU.le) hfrac (by positivity) (by positivity)
    _ = Real.sqrt K*U^((d^2-1)/2) := by
      rw [one_div,← Real.rpow_neg_one]
      dsimp only [q]
      calc
        U^(-1:ℝ)*(Real.sqrt K*U^((d^2+1)/2)) =
            Real.sqrt K*(U^(-1:ℝ)*U^((d^2+1)/2)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hU]
          congr 2
          ring
    _ ≤ Real.sqrt Kmax*U^(1-alphaC d) :=
      mul_le_mul (Real.sqrt_le_sqrt hK₁) (Real.rpow_le_rpow_of_exponent_ge hU hU₁ hpow)
        (by positivity) (by positivity)

end CriticalCollapse.RrChainC
