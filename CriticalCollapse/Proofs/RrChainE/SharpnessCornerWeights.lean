module

public import CriticalCollapse.Proofs.RrChainC.FirstStripComparison
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve
public import CriticalCollapse.Proofs.RrChainA.CurveComparison

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Elem NCData Rrx294 RrChainA RrChainC

/-- RR-F1-FA (RR-F1-DOWNSTREAM §3.3): all three outgoing corner terms
have a fixed positive power gain at the actual perturbed similarity index.
The fixed coefficient controls the lapse curve contribution and the radius
and scalar outgoing weights; its scope precedes c and epsilon. -/
theorem rrF1FA_cornerWeights {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B ≥ (1 : ℝ), ∀ c eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ 1/(200*(n : ℝ)^2) →
      let m := firstStripIndex c eps
      let V := firstStripPowerV c eps (epsilonSeam c Λ eps)
      let T := |uEps eps|
      |V|^(m-1)*T^(-(1/2 : ℝ)) ≤ B*T^(1/2 : ℝ) ∧
      |V|^(2*m-2) ≤ B*T^(1/2 : ℝ) ∧ |V|^(m-2) ≤ B*T^(1/2 : ℝ) := by
  obtain ⟨_,_,Khi,_,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let B := max 1 Khi
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B,hB,?_⟩
  intro c eps hc he heN m V T
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he3200 : eps ≤ 1/3200 := heN.trans
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have he16 : eps ≤ 1/16 := he3200.trans (by norm_num)
  have hpar := rrP_sourceParameterBounds hn hc
  let s := (cEps c eps)^2
  let K := curveCoeffEps c Λ eps
  have hs := rrP_parameterShifts hpar.1 hpar.2 he.le he16
  have hsL : (87/100 : ℝ) ≤ s := by dsimp [s]; linarith only [hs.2.2.1,he3200,hpar.1]
  have hsU : s < 1 := hs.2.2.2.2.1.trans_lt hpar.2
  have hcE : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith)
  have hT : 0 < T := abs_pos.mpr (uEps_neg he).ne
  have hT1 : T ≤ 1 := by
    dsimp [T]
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (one_div_nonneg.mpr he.le))
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hKB : K ≤ B := (HK c eps hc he.le he16).2.trans (le_max_right _ _)
  have hmrel : 1/(2*m) = 1-s := by
    change 1/(2*(1/(2*(1-s)))) = 1-s
    field_simp [(sub_pos.mpr hsU).ne']
  have hv : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps (uEps eps) hΛ hcE (uEps_neg he)
  have hseam : |epsilonSeam c Λ eps| = K*T^(s+2) := by
    rw [abs_of_neg hv]
    change -(vCurveEps c Λ eps (uEps eps)) = _
    rw [rrP_curveFormula hcE]
    ring
  have hformula (j : ℝ) :
      |V|^j = K^((1-s)*j)*T^((s+2)*((1-s)*j)) := by
    change |- |epsilonSeam c Λ eps|^(1/(2*m))|^j = _
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      hmrel, ← Real.rpow_mul (abs_nonneg _), hseam,
      Real.mul_rpow hK.le (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le]
  have hmhalf : (1-s)*m = 1/2 := by
    change (1-s)*(1/(2*(1-s))) = 1/2
    field_simp [(sub_pos.mpr hsU).ne']
  have h1 : (1-s)*(m-1) = s-1/2 := by linarith only [hmhalf]
  have h2 : (1-s)*(2*m-2) = 2*s-1 := by linarith only [hmhalf]
  have h3 : (1-s)*(m-2) = 2*s-3/2 := by linarith only [hmhalf]
  have hKbound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : K^x ≤ B := by
    calc
      K^x ≤ B^x := Real.rpow_le_rpow hK.le hKB hx0
      _ ≤ B^1 := Real.rpow_le_rpow_of_exponent_le hB hx1
      _ = B := Real.rpow_one _
  have bound (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
      (hy : 1/2 ≤ (s+2)*x+y) :
      K^x*T^((s+2)*x)*T^y ≤ B*T^(1/2 : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add hT]
    exact mul_le_mul (hKbound x hx0 hx1)
      (Real.rpow_le_rpow_of_exponent_ge hT hT1 hy) (Real.rpow_nonneg hT.le _) (by linarith)
  have hpoly (x xMin : ℝ) (hx : xMin ≤ x) (hxMin : 0 ≤ xMin) :
      (87/100+2)*xMin ≤ (s+2)*x :=
    mul_le_mul (by linarith) hx hxMin (by linarith)
  refine ⟨?_,?_,?_⟩
  · rw [hformula,h1]
    apply bound <;> nlinarith only [hsL,hsU,hpoly (s-1/2) (37/100) (by linarith) (by norm_num)]
  · rw [hformula,h2]
    have hb := bound (2*s-1) 0 (by linarith) (by linarith)
      (by linarith only [hpoly (2*s-1) (74/100) (by linarith) (by norm_num)])
    simpa only [Real.rpow_zero,mul_one] using hb
  · rw [hformula,h3]
    have hb := bound (2*s-3/2) 0 (by linarith) (by linarith)
      (by linarith only [hpoly (2*s-3/2) (24/100) (by linarith) (by norm_num)])
    simpa only [Real.rpow_zero,mul_one] using hb

end CriticalCollapse.RrChainE
