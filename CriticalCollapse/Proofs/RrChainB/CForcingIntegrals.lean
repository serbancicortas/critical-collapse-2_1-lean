module

public import CriticalCollapse.Proofs.RrChainB.TruncatedSlicing
public import CriticalCollapse.Proofs.Ri211.PowerKernels
public import CriticalCollapse.Proofs.RrChainB.WeightGeometry

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory NCData Elem

/-- Graph node RR-63-C, Step C2 (F3), P63-65-RERUNS section 3.3:
the actual truncated characteristic power integral has coefficient
( a - 1 ) inverse squared. Both integrations are proved here. -/
theorem rr63C_truncatedForcingPower {u v uE a : ℝ}
    (huv : u ≤ v) (huE : u ≤ uE) (hv : v < 0) (ha : 1 < a) :
    (∫ s in u..min v uE, ∫ t in s..v, |s|^(a-2)*|t|^(-a)) ≤
      |u|^(a-1)*|v|^(1-a)/(a-1)^2 := by
  have hc : ContinuousOn (fun q : ℝ × ℝ => |q.1|^(a-2)*|q.2|^(-a))
      (deltaTriangle uE (u,v)) := by
    apply ContinuousOn.mul
    · exact (continuous_fst.abs.continuousOn.rpow_const fun q hq =>
        Or.inl (abs_pos.mpr (hq.2.2.1.trans_lt (hq.2.2.2.trans_lt hv)).ne).ne')
    · exact (continuous_snd.abs.continuousOn.rpow_const fun q hq =>
        Or.inl (abs_pos.mpr (hq.2.2.2.trans_lt hv).ne).ne')
  have hs : ContinuousOn (fun s : ℝ => |s|^(a-2)) (Icc u (min v uE)) :=
    continuous_abs.continuousOn.rpow_const fun s hs =>
      Or.inl (abs_pos.mpr (hs.2.trans_lt ((min_le_left v uE).trans_lt hv)).ne).ne'
  have H := intervalIntegral.integral_mono_on (le_min huv huE)
    (rr63C_truncatedIntegrable huv huE hc)
    ((hs.mul_const (|v|^(1-a)/(a-1))).intervalIntegrable_of_Icc (le_min huv huE))
    (fun s hs' => by
      dsimp only [Prod.fst,Prod.snd]
      rw [intervalIntegral.integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have H := Ri211.integral_negative_power (d := a-1)
        (hs'.2.trans (min_le_left _ _)) hv (by linarith only [ha])
      rw [show -(a-1)-1 = -a by ring,show -(a-1) = 1-a by ring] at H
      exact H)
  rw [intervalIntegral.integral_mul_const] at H
  have HI := Ri211.riaEs_positive_power_integral (d := a-1)
    (le_min huv huE) ((min_le_left v uE).trans_lt hv) (by linarith only [ha])
  rw [show a-1-1 = a-2 by ring] at HI
  have HM := mul_le_mul_of_nonneg_right HI
    (show 0 ≤ |v|^(1-a)/(a-1) by positivity)
  exact H.trans (HM.trans_eq (by field_simp))

/-- Graph node RR-63-C, Step C2 (F3), P63-65-RERUNS section 3.3:
the reviewed uniform range a >= 7/4 gives the numerical coefficient four,
without a theta-dependent integral constant. -/
theorem rr63C_truncatedForcingPower_uniform {u v uE a : ℝ}
    (huv : u ≤ v) (huE : u ≤ uE) (hv : v < 0) (ha : 7/4 ≤ a) :
    (∫ s in u..min v uE, ∫ t in s..v, |s|^(a-2)*|t|^(-a)) ≤
      4*|u|^(a-1)*|v|^(1-a) := by
  apply (rr63C_truncatedForcingPower huv huE hv (by linarith only [ha])).trans
  apply (div_le_iff₀ (sq_pos_of_pos (show 0 < a-1 by linarith only [ha]))).2
  have hd : 1 ≤ 4*(a-1)^2 := by nlinarith only [ha,sq_nonneg (a-1-3/4)]
  have HM := mul_le_mul_of_nonneg_left hd (show 0 ≤ |u|^(a-1)*|v|^(1-a) by positivity)
  nlinarith only [HM]

/-- Graph node RR-63-C, Step C2 (F3), P63-65-RERUNS section 3.3:
the curve lower barrier absorbs the singular outgoing endpoint with the
exact remaining exponent 2 theta (1 - s). This is a numerical helper. -/
theorem rr63C_borderlineCurveWeight {U V K R s theta : ℝ}
    (hU : 0 < U) (hK : 0 < K) (hR : 0 ≤ R) (hRU : R ≤ U)
    (ha : 1 < 2*s+2*theta) (hcurve : K*U^(s+2) ≤ V) :
    R^3*U^(2*s+2*theta-1)*V^(1-2*s-2*theta) ≤
      K^(1-2*s-2*theta)*R*U^(3-s-2*s^2-4*theta)*U^(2*theta*(1-s)) := by
  have hV : 0 < V := (mul_pos hK (Real.rpow_pos_of_pos hU _)).trans_le hcurve
  have H := Real.rpow_le_rpow_of_nonpos
    (mul_pos hK (Real.rpow_pos_of_pos hU _)) hcurve
    (show 1-2*s-2*theta ≤ 0 by linarith only [ha])
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hU.le _),← Real.rpow_mul hU.le] at H
  calc
    _ ≤ R^3*U^(2*s+2*theta-1)*
        (K^(1-2*s-2*theta)*U^((s+2)*(1-2*s-2*theta))) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ ≤ (R*U^2)*U^(2*s+2*theta-1)*
        (K^(1-2*s-2*theta)*U^((s+2)*(1-2*s-2*theta))) := by
      have HR := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hRU 2) hR
      have HR' : R^3 ≤ R*U^2 := by nlinarith only [HR]
      gcongr
    _ = _ := by
      rw [← Real.rpow_two]
      have he : 2+(2*s+2*theta-1)+(s+2)*(1-2*s-2*theta) =
          (3-s-2*s^2-4*theta)+2*theta*(1-s) := by ring
      calc
        _ = K^(1-2*s-2*theta)*R*
            U^(2+(2*s+2*theta-1)+(s+2)*(1-2*s-2*theta)) := by
          rw [Real.rpow_add hU,Real.rpow_add hU]
          ring
        _ = _ := by rw [he,Real.rpow_add hU]; ring

/-- Graph node RR-63-C, Step C2 (F3), P63-65-RERUNS section 3.3:
the borderline double integral on the actual epsilon region has the
source energy weight and the strict theta/n gain, with a constant fixed
before theta, cone, epsilon and radius. No predecessor bound is assumed. -/
theorem rr63C_actualBorderlineIntegral {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ C > 0, ∀ c theta eps uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ))) →
      0 < eps → eps ≤ 1/16 → -1 ≤ uIn →
      ∀ p ∈ regionIEps uIn (uEps eps) c Lambda eps, ∀ R : ℝ,
        0 ≤ R → R ≤ |p.1| →
          R^3*(∫ s in p.1..min p.2 (uEps eps), ∫ t in s..p.2,
            |s|^(2*c^2+2*theta-2)*|t|^(-2*c^2-2*theta)) ≤
          C*R*|p.1|^(2-c^2*(c^2+1)+c^2*(c^2+1)*(1-c^2)/c^2-4*theta)*
            |uIn|^(theta/(n : ℝ)) := by
  obtain ⟨K,hK,Khi,_hKhi,HK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hLambda
  let B := max 1 (K^(-2 : ℝ))
  refine ⟨4*B,by dsimp [B]; positivity,?_⟩
  intro c theta eps uIn hc ht he0 he16 huIn p hp R hR hRU
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have htHalf : theta ≤ 1/2 := ht.2.trans ((div_le_iff₀ (by positivity : 0 < 40*(n : ℝ))).2
    (by linarith only [hn4]))
  have hsh := Rrx294.rrP_parameterShifts hc0 hc1 he0.le he16
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hsh.2.2.2.1])
  have hu : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he0)
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (vCurveEps_neg c Lambda eps p.1 hLambda hce hu)
  have hu0 : uIn < 0 := hp.1.trans_lt hu
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hU1 : |p.1| ≤ 1 := by rw [abs_of_neg hu]; linarith only [huIn,hp.1]
  have hUU : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hu,abs_of_neg hu0]
    linarith only [hp.1]
  have hcurve : K*|p.1|^(c^2+2) ≤ |p.2| := by
    have H := hp.2.2.2
    rw [RrChainA.rrP_curveFormula hce] at H
    rw [abs_of_neg hv]
    have Hpow := Real.rpow_le_rpow_of_exponent_ge hU hU1
      (show (cEps c eps)^2+2 ≤ c^2+2 by linarith only [hsh.2.2.2.2.1])
    have Hmul := mul_le_mul (HK c eps hc he0.le he16).1 Hpow
      (by positivity) (RrChainA.rrP_curveCoefficient_pos hLambda).le
    exact Hmul.trans (by linarith only [H])
  have hB : K^(1-2*c^2-2*theta) ≤ B := by
    by_cases hK1 : 1 ≤ K
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hK1
        (by linarith only [hc0,ht.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hK (not_le.mp hK1).le
        (show -2 ≤ 1-2*c^2-2*theta by linarith only [hc1,htHalf])).trans (le_max_right _ _)
  have hmargin : 2*theta*(1-c^2) = theta/(n : ℝ) := by
    rw [hc]
    field_simp
    ring
  have hcne : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
  have hbeta : 3-c^2-2*(c^2)^2 =
      2-c^2*(c^2+1)+c^2*(c^2+1)*(1-c^2)/c^2 := by
    field_simp [hcne]
    ring
  have HI := rr63C_truncatedForcingPower_uniform (uE := uEps eps)
    hp.2.2.1 hp.2.1 hv (show 7/4 ≤ 2*c^2+2*theta by linarith only [hc0,ht.1])
  have HW := rr63C_borderlineCurveWeight hU hK hR hRU
    (show 1 < 2*c^2+2*theta by linarith only [hc0,ht.1]) hcurve
  rw [hmargin,hbeta] at HW
  have Hpow := Real.rpow_le_rpow hU.le hUU (div_pos ht.1 hn0).le
  have HM := mul_le_mul hB Hpow (by positivity) (by dsimp [B]; positivity)
  have HW' := HW.trans (show
      K^(1-2*c^2-2*theta)*R*
        |p.1|^(2-c^2*(c^2+1)+c^2*(c^2+1)*(1-c^2)/c^2-4*theta)*|p.1|^(theta/(n : ℝ)) ≤
      B*R*|p.1|^(2-c^2*(c^2+1)+c^2*(c^2+1)*(1-c^2)/c^2-4*theta)*|uIn|^(theta/(n : ℝ)) from by
    have H := mul_le_mul_of_nonneg_right HM
      (show 0 ≤ R*|p.1|^(2-c^2*(c^2+1)+c^2*(c^2+1)*(1-c^2)/c^2-4*theta) by positivity)
    nlinarith only [H])
  have HI' := mul_le_mul_of_nonneg_left HI (pow_nonneg hR 3)
  have HW'' := mul_le_mul_of_nonneg_left HW' (show (0 : ℝ) ≤ 4 by norm_num)
  have he1 : -(2*c^2+2*theta) = -2*c^2-2*theta := by ring
  rw [he1,show 1-(2*c^2+2*theta) = 1-2*c^2-2*theta by ring] at HI'
  nlinarith only [HI',HW'']

/-- Graph node RR-63-C, Step C2 (F1),(F2), P63-65-RERUNS section 3.3:
the two less singular forcing kernels integrate to the exact logarithmic
width cost on the truncated characteristic triangle. -/
theorem rr63C_truncatedForcingLog {u v uE : ℝ}
    (huv : u ≤ v) (huE : u ≤ uE) (hv : v < 0) :
    (∫ s in u..min v uE, ∫ t in s..v, |s| *|t|⁻¹) ≤
      |u|^2*Real.log (|u|/|v|) := by
  have hu : u < 0 := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hlog : 0 ≤ Real.log (|u|/|v|) := Real.log_nonneg (by
    apply (le_div_iff₀ hV).2
    rw [one_mul,abs_of_neg hu,abs_of_neg hv]
    linarith only [huv])
  have hc : ContinuousOn (fun q : ℝ × ℝ => |q.1| *|q.2|⁻¹)
      (deltaTriangle uE (u,v)) := by
    apply ContinuousOn.mul continuous_fst.abs.continuousOn
    exact continuous_snd.abs.continuousOn.inv₀ fun q hq =>
      (abs_pos.mpr (hq.2.2.2.trans_lt hv).ne).ne'
  have H := intervalIntegral.integral_mono_on (le_min huv huE)
    (rr63C_truncatedIntegrable huv huE hc)
    ((continuous_abs.mul_const (Real.log (|u|/|v|))).intervalIntegrable _ _)
    (fun s hs => by
      dsimp only [Prod.fst,Prod.snd]
      rw [intervalIntegral.integral_const_mul,Ri211.integral_abs_inv
        (hs.2.trans (min_le_left _ _)) hv]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg s)
      apply Real.log_le_log (div_pos (abs_pos.mpr
        (hs.2.trans_lt ((min_le_left v uE).trans_lt hv)).ne) hV)
      apply div_le_div_of_nonneg_right _ hV.le
      rw [abs_of_neg hu,abs_of_neg (hs.2.trans_lt ((min_le_left v uE).trans_lt hv))]
      linarith only [hs.1])
  rw [intervalIntegral.integral_mul_const] at H
  have HI := Ri211.riaEs_nonnegative_power_integral (e := 1)
    (le_min huv huE) ((min_le_left v uE).trans_lt hv) (by norm_num)
  norm_num only [Real.rpow_one,show (1 : ℝ)+1=2 by norm_num,Real.rpow_two] at HI
  exact H.trans (mul_le_mul_of_nonneg_right HI hlog)

/-- Graph node RR-63-C, Step C2 and Step C3, P63-65-RERUNS section 3.3:
the curve lower barrier yields the logarithmic width estimate. The
constant depends on the barrier only and is uniform for theta in (0,1]. -/
theorem rr63C_curveLogWidth {U V K s theta : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hK : 0 < K) (hs : s ≤ 1)
    (ht : 0 < theta) (ht1 : theta ≤ 1) (hcurve : K*U^(s+2) ≤ V) :
    Real.log (U/V) ≤ (|Real.log K|+2)*theta⁻¹*U^(-theta) := by
  have hV : 0 < V := (mul_pos hK (Real.rpow_pos_of_pos hU _)).trans_le hcurve
  have HL := Real.log_le_log (mul_pos hK (Real.rpow_pos_of_pos hU _)) hcurve
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hU _).ne',Real.log_rpow hU] at HL
  have hlogU : Real.log U ≤ 0 := Real.log_nonpos hU.le hU1
  have HL' : Real.log (U/V) ≤ |Real.log K|+2*(-Real.log U) := by
    rw [Real.log_div hU.ne' hV.ne']
    have H := mul_le_mul_of_nonneg_right (show s+1 ≤ 2 by linarith only [hs]) (neg_nonneg.mpr hlogU)
    linarith only [HL,H,neg_le_abs (Real.log K)]
  have HP := Real.log_le_rpow_div (inv_nonneg.mpr hU.le) ht
  rw [Real.log_inv,Real.inv_rpow hU.le,← Real.rpow_neg hU.le] at HP
  have HP' : -Real.log U ≤ theta⁻¹*U^(-theta) := by simpa only [div_eq_mul_inv,mul_comm] using HP
  have hOne : 1 ≤ theta⁻¹*U^(-theta) := by
    have H1 : 1 ≤ theta⁻¹ := (one_le_inv₀ ht).2 ht1
    have H2 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hU hU1 (neg_nonpos.mpr ht.le)
    nlinarith only [mul_le_mul H1 H2 (by norm_num : (0 : ℝ) ≤ 1) (inv_nonneg.mpr ht.le)]
  have H := mul_le_mul_of_nonneg_left hOne (abs_nonneg (Real.log K))
  nlinarith only [HL',HP',H]

end CriticalCollapse.RrChainB
