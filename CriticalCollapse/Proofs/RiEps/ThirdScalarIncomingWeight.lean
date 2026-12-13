module

public import CriticalCollapse.Proofs.RiEps.ThirdScalarRadialTransport
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the mixed cubic forcing
is integrable with the incoming weight. This retains the factor
`|u|⁻¹/²` after division by the square root of radius. -/
theorem rieBC3_thirdScalar_incomingIntegral {a b v M : ℝ}
    (hab : a ≤ b) (hbv : b < v) (hv : v < 0) (hM : 0 ≤ M)
    {G : ℝ → ℝ} (hG : ContinuousOn G (Icc a b))
    (hbound : ∀ t ∈ Icc a b, |G t| ≤ M / ((-t)*(-v)^2*Real.sqrt (v-t))) :
    |∫ t in a..b, G t| ≤ 8*M*Real.sqrt (v-a)/(Real.sqrt (-a)*Real.sqrt (-v)*(-v)^2) := by
  let V := -v
  let R := Real.sqrt V
  let A := fun t : ℝ => Real.sqrt (v-t)/R
  let F := fun t : ℝ => -(2*M/(R*V^2))*Real.arctan (A t)
  let K := fun t : ℝ => M/((-t)*V^2*Real.sqrt (v-t))
  have hV : 0 < V := neg_pos.mpr hv
  have hR : 0 < R := Real.sqrt_pos.2 hV
  have hR2 : R^2 = V := Real.sq_sqrt hV.le
  have hK : ContinuousOn K (Icc a b) :=
    continuousOn_const.div (by fun_prop) (fun t ht => by
      have hvt := ht.2.trans_lt hbv
      have hts : 0 < Real.sqrt (v-t) := Real.sqrt_pos.2 (sub_pos.2 hvt)
      exact ne_of_gt (by positivity [neg_pos.mpr (hvt.trans hv)]))
  have hDeriv : ∀ t ∈ uIcc a b, HasDerivAt F (K t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hvt := ht.2.trans_lt hbv
    have ht0 : 0 < -t := neg_pos.mpr (hvt.trans hv)
    have hvt' := sub_pos.2 hvt
    have hS : 0 < Real.sqrt (v-t) := Real.sqrt_pos.2 hvt'
    have hS2 : (Real.sqrt (v-t))^2 = v-t := Real.sq_sqrt hvt'.le
    have hbase : HasDerivAt (fun x : ℝ => v-x) (0-1) t :=
      (hasDerivAt_const t v).sub (hasDerivAt_id t)
    have dA := (hbase.sqrt hvt'.ne').div_const R
    have dF := dA.arctan.const_mul (-(2*M/(R*V^2)))
    convert dF using 1
    dsimp only [K]
    have hratio : 1+(Real.sqrt (v-t)/R)^2 = (-t)/V := by
      rw [div_pow,hS2,hR2]
      dsimp [V]
      field_simp [hv.ne]; ring
    rw [show (1+(Real.sqrt (v-t)/R)^2) = (-t)/V from hratio]
    field_simp [hR.ne', hS.ne', hV.ne', (ne_of_lt (hvt.trans hv))]
    ring_nf
    rw [show R^2 = -v from hR2]
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    (hK.intervalIntegrable_of_Icc hab)
  have hAb : 0 ≤ Real.arctan (A b) := Real.arctan_nonneg.mpr (by positivity)
  have hFa : F b-F a ≤ (2*M/(R*V^2))*Real.arctan (A a) := by
    dsimp only [F]
    linarith only [mul_nonneg (show 0 ≤ 2*M/(R*V^2) by positivity) hAb]
  have hA : 0 ≤ A a := by positivity
  have hSa : 0 < Real.sqrt (v-a) :=
    Real.sqrt_pos.2 (sub_pos.2 (hab.trans_lt hbv))
  have ha0 : 0 < -a := neg_pos.mpr (hab.trans_lt (hbv.trans hv))
  have hZ : Real.arctan (A a) ≤ 4*Real.sqrt (v-a)/Real.sqrt (-a) := by
    rcases le_or_gt (-a) (2*V) with hnear | hfar
    · have hsq := Real.sq_sqrt ha0.le
      have hLe : Real.sqrt (-a) ≤ 2*R := by
        nlinarith only [hnear,hsq,hR2,Real.sqrt_nonneg (-a),sq_nonneg (Real.sqrt (-a)-2*R),
          mul_pos hR (show 0 < Real.sqrt (-a) from Real.sqrt_pos.2 ha0)]
      refine (Real.arctan_le_self hA).trans ?_
      change Real.sqrt (v-a)/R ≤ _
      apply (div_le_div_iff₀ hR (Real.sqrt_pos.2 ha0)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hLe hSa.le, mul_pos hSa hR]
    · have hLe : Real.sqrt (-a) ≤ 2*Real.sqrt (v-a) := by
        have h := Real.sqrt_le_sqrt (show -a ≤ 4*(v-a) by dsimp [V] at hfar; linarith)
        rwa [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)),show Real.sqrt (4:ℝ) = 2 by norm_num] at h
      refine (Real.arctan_lt_pi_div_two _).le.trans ?_
      apply (le_div_iff₀ (Real.sqrt_pos.2 ha0)).mpr
      have hpi := Real.pi_lt_four
      nlinarith only [mul_le_mul_of_nonneg_left hLe (by norm_num : (0:ℝ) ≤ 2),
        mul_lt_mul_of_pos_right (show Real.pi/2 < 2 by linarith) (Real.sqrt_pos.2 ha0)]
  calc
    _ ≤ ∫ t in a..b, |G t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, K t := intervalIntegral.integral_mono_on hab
      (hG.abs.intervalIntegrable_of_Icc hab) (hK.intervalIntegrable_of_Icc hab) hbound
    _ = F b-F a := hI
    _ ≤ _ := hFa.trans ((mul_le_mul_of_nonneg_left hZ (by positivity)).trans_eq (by ring))

end CriticalCollapse.RiEps

namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): incoming integration
propagates the sharp cubic weight from the prescribed characteristic. -/
theorem rieBC3_thirdScalar_incomingWeight {a b v M C : ℝ}
    (hab : a ≤ b) (hbv : b < v) (hv : v < 0) (hM : 0 ≤ M) (hC : 0 ≤ C)
    {G S Z : ℝ → ℝ} (hG : ContinuousOn G (Icc a b))
    (hbound : ∀ t ∈ Icc a b, |G t| ≤ M / ((-t)*(-v)^2*Real.sqrt (v-t)))
    (hSa : Real.sqrt (v-a) ≤ 2*S a)
    (hSb : 0 ≤ S b) (hSb' : S b ≤ 2*Real.sqrt (v-b))
    (hZ : |Z b| ≤ C/(Real.sqrt (-b)*Real.sqrt (-v)*(-v)^2))
    (hEq : S b*Z b-S a*Z a = ∫ t in a..b, G t) :
    |Z a| ≤ (4*C+16*M)/(Real.sqrt (-a)*Real.sqrt (-v)*(-v)^2) := by
  have hav := hab.trans_lt hbv
  have ha := neg_pos.mpr (hav.trans hv)
  have hb := neg_pos.mpr (hbv.trans hv)
  have hv' := neg_pos.mpr hv
  have hA := Real.sqrt_pos.2 ha
  have hB := Real.sqrt_pos.2 hb
  have hS := Real.sqrt_pos.2 (sub_pos.2 hav)
  have hSa' : 0 < S a := by linarith only [hS,hSa]
  let W := Real.sqrt (-v)*(-v)^2
  have hW : 0 < W := by dsimp [W]; positivity
  have hratio : Real.sqrt (v-b)/Real.sqrt (-b) ≤ Real.sqrt (v-a)/Real.sqrt (-a) := by
    rw [← Real.sqrt_div (sub_nonneg.2 hbv.le),← Real.sqrt_div (sub_nonneg.2 hav.le)]
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ hb ha).2
    nlinarith only [mul_nonneg (neg_nonneg.mpr hv.le) (sub_nonneg.mpr hab)]
  have hend : S b*|Z b| ≤ 4*C*S a/(Real.sqrt (-a)*W) := by
    calc
      _ ≤ (2*Real.sqrt (v-b))*(C/(Real.sqrt (-b)*W)) := mul_le_mul hSb' (by simpa only [W, mul_assoc] using hZ)
        (abs_nonneg _) (by positivity)
      _ = (2*C)*(Real.sqrt (v-b)/Real.sqrt (-b))/W := by ring
      _ ≤ (2*C)*(Real.sqrt (v-a)/Real.sqrt (-a))/W :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) hW.le
      _ = 2*C*Real.sqrt (v-a)/(Real.sqrt (-a)*W) := by ring
      _ ≤ _ := by
        rw [show 4*C*S a = 2*C*(2*S a) by ring]
        gcongr
  have hI := rieBC3_thirdScalar_incomingIntegral hab hbv hv hM hG hbound
  have hint : |∫ t in a..b, G t| ≤ 16*M*S a/(Real.sqrt (-a)*W) := by
    refine (show _ ≤ 8*M*Real.sqrt (v-a)/(Real.sqrt (-a)*W) by
      simpa only [W,mul_assoc] using hI).trans ?_
    rw [show 16*M*S a = 8*M*(2*S a) by ring]
    change 8*M*Real.sqrt (v-a)/(Real.sqrt (-a)*W) ≤ _
    gcongr
  have he : S a*Z a = S b*Z b-(∫ t in a..b, G t) := by linarith only [hEq]
  have H : S a*|Z a| ≤ S a*((4*C+16*M)/(Real.sqrt (-a)*W)) := calc
    _ = |S a*Z a| := by rw [abs_mul,abs_of_nonneg hSa'.le]
    _ ≤ S b*|Z b|+|∫ t in a..b, G t| := by
      rw [he]
      simpa only [abs_mul (S b),abs_of_nonneg hSb] using
        (abs_sub (S b*Z b) (∫ t in a..b, G t))
    _ ≤ 4*C*S a/(Real.sqrt (-a)*W)+16*M*S a/(Real.sqrt (-a)*W) := add_le_add hend hint
    _ = _ := by ring
  have H' := (mul_le_mul_iff_right₀ hSa').mp H
  simpa only [W,mul_assoc] using H'

end CriticalCollapse.RiEps
