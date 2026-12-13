module

public import CriticalCollapse.Proofs.RrChainE.FirstStripChartWeights

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2–2.3).
The logarithmic chart change is bounded by the physical outgoing
logarithm before any power loss is taken. -/
theorem rr64c1_chartLogBound {a eps v : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1)
    (he : 0 ≤ eps) (he₁ : eps ≤ 1) (hv : 0 < v) (hv₁ : v ≤ 1) :
    let ae := (1-eps)^2*a
    let mu := ((1-a)/(1-ae))*v^(ae-a)
    0 < mu ∧ |Real.log mu| ≤ (2*a/(1-a))*eps*(1+Real.log (1/v)) := by
  intro ae mu
  let k := a*eps*(2-eps)
  have hGap : 0 < 1-a := sub_pos.mpr ha₁
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg ha he) (by linarith)
  have hk₂ : k ≤ 2*a*eps := by
    dsimp [k]
    nlinarith only [mul_nonneg ha (sq_nonneg eps)]
  have hK : 2*a ≤ 2*a/(1-a) := by
    rw [le_div_iff₀ hGap]
    nlinarith only [sq_nonneg a]
  have hAe : 1-ae = (1-a)+k := by dsimp [ae,k]; ring
  have hp : 0 < 1+k/(1-a) := by positivity
  have hmu : mu = (1+k/(1-a))⁻¹*v^(-k) := by
    have hratio : (1-a)/(1-ae) = (1+k/(1-a))⁻¹ := by
      rw [hAe]
      symm
      apply inv_eq_of_mul_eq_one_left
      field_simp [hGap.ne', (add_pos_of_pos_of_nonneg hGap hk).ne']
    dsimp only [mu]
    rw [hratio, show ae-a = -k by dsimp [ae,k]; ring]
  rw [hmu]
  refine ⟨mul_pos (inv_pos.mpr hp) (Real.rpow_pos_of_pos hv _),?_⟩
  have hl : 0 ≤ Real.log (1/v) :=
    Real.log_nonneg ((le_div_iff₀ hv).mpr (by simpa using hv₁))
  have hlog : 0 ≤ Real.log (1+k/(1-a)) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hk hGap.le))
  have hlogUpper : Real.log (1+k/(1-a)) ≤ (2*a/(1-a))*eps := by
    refine (Real.log_le_sub_one_of_pos hp).trans ?_
    have h := (div_le_div_iff_of_pos_right hGap).mpr hk₂
    convert h using 1 <;> ring
  rw [Real.log_mul (inv_ne_zero hp.ne') (Real.rpow_pos_of_pos hv _).ne',
    Real.log_inv, Real.log_rpow hv, show Real.log v = -Real.log (1/v) by
      rw [one_div,Real.log_inv,neg_neg]]
  calc
    _ ≤ Real.log (1+k/(1-a))+k*Real.log (1/v) := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_neg,abs_of_nonneg hlog,neg_mul_neg,abs_of_nonneg (mul_nonneg hk hl)]
    _ ≤ (2*a/(1-a))*eps+((2*a/(1-a))*eps)*Real.log (1/v) :=
      add_le_add hlogUpper (mul_le_mul_of_nonneg_right
        (hk₂.trans (mul_le_mul_of_nonneg_right hK he)) hl)
    _ = _ := by ring

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2–2.3).
Write the physical outgoing magnitude as a power of the common-chart
magnitude. Both smallness and the chart logarithm transfer to that chart. -/
theorem rr64c1_commonChartLogBound {a eps y m L : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1)
    (he : 0 ≤ eps) (he₁ : eps ≤ 1) (hy : 0 < y) (hm : 1 ≤ m)
    (hv₁ : y^m ≤ 1) (hL : eps*Real.log (1/(y^m)) ≤ L) :
    let ae := (1-eps)^2*a
    let mu := ((1-a)/(1-ae))*y^(m*(ae-a))
    0 < mu ∧ y ≤ 1 ∧ eps*Real.log (1/y) ≤ L ∧
      |Real.log mu| ≤ ((2*a/(1-a))*m)*eps*(1+Real.log (1/y)) := by
  intro ae mu
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hy₁ : y ≤ 1 := by
    by_contra! hy'
    exact (not_lt_of_ge hv₁) (Real.one_lt_rpow hy' hm₀)
  have hLogY : 0 ≤ Real.log (1/y) :=
    Real.log_nonneg ((le_div_iff₀ hy).mpr (by simpa using hy₁))
  have hId : Real.log (1/(y^m)) = m*Real.log (1/y) := by
    rw [one_div,Real.log_inv,one_div,Real.log_inv,Real.log_rpow hy]
    ring
  rw [hId] at hL
  have hYLog := (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hLogY hm) he).trans hL
  obtain ⟨hMu,hBound⟩ := rr64c1_chartLogBound ha ha₁ he he₁
    (Real.rpow_pos_of_pos hy m) hv₁
  dsimp only [mu,ae]
  rw [Real.rpow_mul hy.le]
  rw [hId] at hBound
  refine ⟨hMu,hy₁,hYLog,hBound.trans ?_⟩
  let K := 2*a/(1-a)
  have hK : 0 ≤ K := div_nonneg (by positivity) (sub_nonneg.mpr ha₁.le)
  calc
    _ ≤ (K*eps)*(m+m*Real.log (1/y)) :=
      mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (mul_nonneg hK he)
    _ = _ := by dsimp only [K]; ring

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.3).
In the common outgoing chart, the lapse logarithm and outgoing slope
logarithm control the mixed-radius forcing. The relative radius error
enters additively, so it incurs no second logarithmic loss. -/
theorem rr64c1_mixedRadiusForcing {a Λ R M K J : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ {eps w y O OE r rE rv rvE mu : ℝ},
      0 ≤ eps → eps ≤ 1 → 0 < w → w ≤ 1 → 0 < y → y ≤ 1 →
      0 < O → 0 < OE → 0 < rv → 0 < rvE → 0 < mu → 0 < r →
      let lu := 1+Real.log (1/w)
      let ly := 1+Real.log (1/y)
      eps*Real.log (1/w) ≤ J → eps*Real.log (1/y) ≤ J →
      |Real.log (OE/rvE)-Real.log (O/rv)| ≤ M*eps*lu →
      |Real.log (mu*rvE)-Real.log rv| ≤ M*eps*lu →
      |Real.log mu| ≤ K*eps*ly →
      |rE/r-1| ≤ R*eps →
      O*r ≤ R*w^(a+1) →
      |(Λ/2)*(OE*rE-O*r)| ≤ C*eps*w^(a+1)*(lu+ly) := by
  let A := Real.exp ((2*M+K)*(1+J))
  let C := |Λ/2| *R*A*(R+2*M+K)
  have hA := Real.exp_pos ((2*M+K)*(1+J))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C+1,by linarith,?_⟩
  intro eps w y O OE r rE rv rvE mu he he₁ hw hw₁ hy hy₁ hO hOE hrv hrvE hmu hr
    lu ly hULog hYLog hG hSlope hMu hRad hBg
  have hlu : 1 ≤ lu := by
    dsimp [lu]
    have := Real.log_nonneg ((le_div_iff₀ hw).mpr (by simpa using hw₁))
    linarith
  have hly : 1 ≤ ly := by
    dsimp [ly]
    have := Real.log_nonneg ((le_div_iff₀ hy).mpr (by simpa using hy₁))
    linarith
  have heU : eps*lu ≤ 1+J := by dsimp [lu]; rw [mul_add,mul_one]; linarith
  have heY : eps*ly ≤ 1+J := by dsimp [ly]; rw [mul_add,mul_one]; linarith
  let d := Real.log OE-Real.log O
  have hAbs : |d| ≤ (2*M)*eps*lu+K*eps*ly := by
    let g := Real.log (OE/rvE)-Real.log (O/rv)
    let m := Real.log (mu*rvE)-Real.log rv
    have hId : d = (g+m)-Real.log mu := by
      dsimp [d,g,m]
      rw [Real.log_div hOE.ne' hrvE.ne',Real.log_div hO.ne' hrv.ne',
        Real.log_mul hmu.ne' hrvE.ne']
      ring
    rw [hId]
    calc
      _ ≤ (|g|+|m|)+|Real.log mu| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (M*eps*lu+M*eps*lu)+K*eps*ly := add_le_add (add_le_add hG hSlope) hMu
      _ = _ := by ring
  have hUniform : |d| ≤ (2*M+K)*(1+J) := by
    have h1 := mul_le_mul_of_nonneg_left heU (show 0 ≤ 2*M by positivity)
    have h2 := mul_le_mul_of_nonneg_left heY hK
    linarith only [hAbs,h1,h2]
  have hExp : Real.exp d ≤ A := Real.exp_le_exp.mpr ((le_abs_self _).trans hUniform)
  have hErr : |Real.exp d-1| ≤ A*((2*M)*eps*lu+K*eps*ly) :=
    (Rrx294.rrP_exp_sub_one hUniform).trans (mul_le_mul_of_nonneg_left hAbs hA.le)
  have hExpEq : Real.exp d = OE/O := by
    dsimp [d]
    rw [Real.exp_sub,Real.exp_log hOE,Real.exp_log hO]
  have hProd : OE*rE-O*r = (O*r)*(Real.exp d*(rE/r-1)+(Real.exp d-1)) := by
    rw [hExpEq]
    field_simp [hO.ne',hr.ne']
    ring
  have hLinear : |Real.exp d*(rE/r-1)+(Real.exp d-1)| ≤
      A*(R+2*M+K)*eps*(lu+ly) := by
    have hRadTerm : |Real.exp d*(rE/r-1)| ≤ A*(R*eps) := by
      rw [abs_mul,abs_of_pos (Real.exp_pos d)]
      exact mul_le_mul hExp hRad (abs_nonneg _) hA.le
    have hSum : R*eps+((2*M)*eps*lu+K*eps*ly) ≤ (R+2*M+K)*eps*(lu+ly) := by
      nlinarith only [mul_nonneg (mul_nonneg hR he) (show 0 ≤ lu+ly-1 by linarith),
        mul_nonneg (mul_nonneg hM he) (show 0 ≤ ly by linarith),
        mul_nonneg (mul_nonneg hK he) (show 0 ≤ lu by linarith)]
    exact (abs_add_le _ _).trans ((add_le_add hRadTerm hErr).trans (by
      rw [← mul_add]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hSum hA.le))
  rw [hProd, abs_mul,abs_mul,abs_of_pos (mul_pos hO hr)]
  have hMag : 0 ≤ eps*w^(a+1)*(lu+ly) := by
    exact mul_nonneg (mul_nonneg he (Real.rpow_nonneg hw.le _)) (by linarith)
  calc
    _ ≤ |Λ/2| *(R*w^(a+1)*(A*(R+2*M+K)*eps*(lu+ly))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hBg hLinear (abs_nonneg _) (by positivity)) (abs_nonneg _)
    _ = C*(eps*w^(a+1)*(lu+ly)) := by dsimp [C]; ring
    _ ≤ (C+1)*(eps*w^(a+1)*(lu+ly)) :=
      mul_le_mul_of_nonneg_right (by linarith) hMag
    _ = _ := by ring

end CriticalCollapse.RrChainE
