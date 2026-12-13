module

public import CriticalCollapse.Proofs.EpsChainB.RealScalarWeight
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarCurveTrace
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.EpsChainB.Approximate

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-A (A2), (A3), (C1) at order one: the two physical scalar data
rows at the actual curve give the incoming leading trace and weighted
outgoing trace after multiplying by the real power-chart Jacobian. The
data coefficient A is a standing parameter, and the resulting coefficient
is fixed before epsilon, the curve point, radius and scalar derivatives. -/
theorem firstStripPower_scalarCurveTrace_uniform
    (c Λ A : ℝ) (hc1 : c^2 < 1) (hΛ : Λ < 0) (hA : 0 ≤ A) :
    ∃ B > 0, ∀ eps ∈ Icc (0:ℝ) 1,
      let ce := cEps c eps
      let a := ce^2
      let m := 1/(2*(1-a))
      3/4 ≤ a → ∀ u : ℝ, -1 ≤ u → u < 0 → ∀ r du dv : ℝ,
      let v := vCurveEps c Λ eps u
      let V := negativePowerChart (1-a) v
      r ≤ |u| →
      |du - (ce/(|u|))*(1-Real.sqrt (v/u))| ≤ A*|u|^(1-a*(a+1)+(a+1)/2) →
      |dv - ce/(|v|+Real.sqrt (u*v))| ≤ A*|u|^(1-a*(a+1)) →
      |du - ce/(|u|)| ≤ B*|u|^(1-a*(a+1)) ∧
        |Real.sqrt r*(2*m*|V|^(2*m-1)*dv)| ≤ B*|V|^(m-1) := by
  let H := max 1 (|Λ|^2)
  let N := 1/(2*(1-c^2))
  let B := A+Real.sqrt H+2*N*(1+A*Real.sqrt H)+1
  have hH : 0 ≤ H := zero_le_one.trans (le_max_left _ _)
  have hN : 0 < N := by dsimp [N]; positivity
  have hB : 0 < B := by
    have hpos : 0 ≤ 2*N*(1+A*Real.sqrt H) := by positivity
    dsimp [B]
    linarith [Real.sqrt_nonneg H]
  refine ⟨B,hB,?_⟩
  intro eps heps ce a m ha u hu hu0 r du dv v V hr hdu hdv
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  have hx1 : |u| ≤ 1 := by rw [abs_of_neg hu0]; linarith
  have hce : |ce| ≤ |c| := by
    change |(1-eps)*c| ≤ |c|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr heps.2)]
    exact mul_le_of_le_one_left (abs_nonneg c) (by linarith [heps.1])
  have hac : a ≤ c^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg ce) (abs_nonneg c)).mpr hce
    simpa only [sq_abs] using hh
  have ha1 := hac.trans_lt hc1
  have ha0 : 0 < a := by linarith
  have hce1 : |ce| ≤ 1 := hce.trans (abs_le.mpr ⟨by nlinarith,by nlinarith⟩)
  have hd : 0 < 2*(1-a) := by linarith
  have hm : 0 < m := one_div_pos.mpr hd
  have hmN : m ≤ N := one_div_le_one_div_of_le (by positivity) (by linarith)
  let k := curveCoeffEps c Λ eps
  obtain ⟨hk,hkH⟩ := firstStrip_curveCoefficient_uniform hΛ ha
  have hv : v = -(k*|u|^(a+2)) := by
    change vCurveEps c Λ eps u = _
    rw [Eps290.vCurveEps_eq_vCurve,Riid288.vCurve_eq ha0]
    rfl
  have hv0 : v < 0 := by rw [hv]; exact neg_neg_of_pos (mul_pos hk (Real.rpow_pos_of_pos hx _))
  have hvabs : |v| = k*|u|^(a+2) := by rw [abs_of_neg hv0,hv,neg_neg]
  have hvRatio : v/u = k*|u|^(a+1) := by
    have hu' : u = -|u| := by rw [abs_of_neg hu0,neg_neg]
    calc
      _ = -(k*|u|^(a+2))/(-|u|) := congrArg₂ HDiv.hDiv hv hu'
      _ = k*|u|^(a+1) := by
        rw [neg_div_neg_eq,div_eq_mul_inv,← Real.rpow_neg_one, mul_assoc,← Real.rpow_add hx]
        congr 2
        ring
  have hroot : Real.sqrt (v/u) = Real.sqrt k*|u|^((a+1)/2) := by
    rw [hvRatio,Real.sqrt_mul hk.le]
    rw [Real.sqrt_eq_rpow (|u|^(a+1)),← Real.rpow_mul hx.le]
    congr 2
    ring
  have hlead : |(ce/(|u|))*(1-Real.sqrt (v/u))-ce/(|u|)| ≤
      Real.sqrt H*|u|^(1-a*(a+1)) := by
    have hbound : |ce/(|u|)| ≤ |u|^(-1:ℝ) := by
      rw [abs_div,abs_of_pos hx,Real.rpow_neg_one]
      exact (div_le_div_of_nonneg_right hce1 hx.le).trans_eq (one_div _)
    have hmargin : 1-a*(a+1) ≤ (a-1)/2 := by
      nlinarith only [mul_nonneg (show 0 ≤ a-3/4 by linarith)
        (show 0 ≤ a+9/4 by linarith)]
    rw [show (ce/(|u|))*(1-Real.sqrt (v/u))-ce/(|u|) =
        -(ce/(|u|)*Real.sqrt (v/u)) by ring,abs_neg,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _),hroot]
    apply (mul_le_mul_of_nonneg_right hbound (by positivity)).trans
    calc
      _ = Real.sqrt k*(|u|^(-1:ℝ)*|u|^((a+1)/2)) := by ring
      _ = Real.sqrt k*|u|^((a-1)/2) := by rw [← Real.rpow_add hx]; congr 2; ring
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hkH)
        (Real.rpow_le_rpow_of_exponent_ge hx hx1 hmargin) (by positivity) (Real.sqrt_nonneg _)
  constructor
  · have hdu' := hdu.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith : 1-a*(a+1) ≤
        1-a*(a+1)+(a+1)/2)) hA)
    exact ((abs_sub_le du ((ce/(|u|))*(1-Real.sqrt (v/u))) (ce/(|u|))).trans
      ((add_le_add hdu' hlead).trans (by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [B]
        linarith [show 0 ≤ 2*N*(1+A*Real.sqrt H) by positivity])))
  · have hvX : |V| = |v|^(1-a) := by
      change |-(-v)^(1-a)| = _
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (by linarith) _),abs_of_neg hv0]
    have hVp : 0 < |V| := by
      rw [hvX]
      exact Real.rpow_pos_of_pos (abs_pos.mpr hv0.ne) _
    have hm₁ : (1-a)*m = 1/2 := by
      dsimp [m]
      field_simp [(sub_pos.mpr ha1).ne']
    have hVtwo : |V|^(2*m) = |v| := by
      rw [hvX,← Real.rpow_mul (abs_nonneg _),
        show (1-a)*(2*m) = 1 by nlinarith only [hm₁],Real.rpow_one]
    have hVcurve : |V|^m*|u|^(-(1/2):ℝ) ≤ Real.sqrt H := by
      rw [hvX,← Real.rpow_mul (abs_nonneg _),hm₁,hvabs,Real.mul_rpow hk.le (by positivity),
        ← Real.rpow_mul hx.le, mul_assoc,← Real.rpow_add hx]
      rw [show (a+2)*(1/2:ℝ)+ -(1/2) = (a+1)/2 by ring,← Real.sqrt_eq_rpow]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one hx.le hx1 (by linarith))
        (Real.sqrt_nonneg _)).trans (by simpa only [H,k,mul_one] using Real.sqrt_le_sqrt hkH)
    have huv : u*v = |u| * |v| := by rw [abs_of_neg hu0,abs_of_neg hv0]; ring
    rw [huv,← hVtwo] at hdv
    have hW := RiiOwnerB.weighted_scalar_curve_trace hVp hx hx1 hr hce1
      (show a*(a+1) ≤ 2 by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ha1.le) (show 0 ≤ a+2 by linarith)])
      hA hm.le hdv hVcurve
    apply hW.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcomp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmN
      (by norm_num : (0:ℝ) ≤ 2)) (show 0 ≤ 1+A*Real.sqrt H by positivity)
    dsimp [B]
    linarith [Real.sqrt_nonneg H]

end CriticalCollapse.EpsChainB
