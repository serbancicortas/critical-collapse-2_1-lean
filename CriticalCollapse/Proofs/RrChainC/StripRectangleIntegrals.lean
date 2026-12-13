module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.7): continuity on
the closed source rectangle suffices for the outer energy integral;
no integrability premise is imposed on the strip argument. -/
theorem strip2B_outerIntervalIntegrable {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun s => ∫ t in c..d, F (s,t)) volume a b ∧
    IntervalIntegrable (fun t => ∫ s in a..b, F (s,t)) volume c d := by
  have hi : IntegrableOn F (Ioc a b ×ˢ Ioc c d) :=
    (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le hcd] using hi.integral_prod_left
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le hab] using hi.integral_prod_right

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.7): continuous
source energy integrands can be integrated in either order on every
closed bootstrap subrectangle, including collapsed subrectangles. -/
theorem strip2B_rectangleSwap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    (∫ s in a..b, ∫ t in c..d, F (s,t)) =
      ∫ t in c..d, ∫ s in a..b, F (s,t) := by
  apply intervalIntegral_intervalIntegral_swap
  rw [uIoc_of_le hab, uIoc_of_le hcd]
  exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.5, F row): the
actual negative incoming forcing integral retains both the upper-cone
power and the singular terminal-cone power. In particular the width
term W^m is not bounded by an incoming-point power before integration. -/
theorem strip2B_forcingIntegral {T U W a m : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hW : 0 ≤ W) (ha : 0 ≤ a) :
    W*(∫ s in -U..-T, |s|^(-3 : ℝ)*(|s|^(a+2)+W^m)^2) ≤
      2*W*(U^(2*a+2)/(2*a+2)+W^(2*m)*T^(-2 : ℝ)/2) := by
  have hU : 0 < U := hT.trans_le hTU
  have hab : -U ≤ -T := neg_le_neg hTU
  have hspos : ∀ s ∈ Icc (-U) (-T), 0 < |s| :=
    fun s hs => abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne
  have hc (p : ℝ) : ContinuousOn (fun s : ℝ => |s|^p) (Icc (-U) (-T)) :=
    continuous_abs.continuousOn.rpow_const (fun s hs => Or.inl (hspos s hs).ne')
  have hpoint : ∀ s ∈ Icc (-U) (-T),
      |s|^(-3 : ℝ)*(|s|^(a+2)+W^m)^2 ≤
        2*|s|^(2*a+1)+2*W^(2*m)*|s|^(-3 : ℝ) := by
    intro s hs
    have hsq : (|s|^(a+2)+W^m)^2 ≤ 2*((|s|^(a+2))^2+(W^m)^2) := by
      nlinarith [sq_nonneg (|s|^(a+2)-W^m)]
    have hsp := hspos s hs
    have hp : |s|^(-3 : ℝ)*(|s|^(a+2))^2 = |s|^(2*a+1) := by
      rw [← Real.rpow_mul_natCast hsp.le,← Real.rpow_add hsp]
      congr 1
      ring
    have hwp : (W^m)^2 = W^(2*m) := by
      rw [← Real.rpow_mul_natCast hW]
      congr 1
      ring
    have hh := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hsp.le (-3))
    calc
      _ ≤ |s|^(-3 : ℝ)*(2*((|s|^(a+2))^2+(W^m)^2)) := hh
      _ = 2*(|s|^(-3 : ℝ)*(|s|^(a+2))^2)+2*(W^m)^2*|s|^(-3 : ℝ) := by ring
      _ = _ := by rw [hp,hwp]
  have hleft : ContinuousOn (fun s => |s|^(-3 : ℝ)*(|s|^(a+2)+W^m)^2)
      (Icc (-U) (-T)) := (hc (-3)).mul (((hc (a+2)).add continuousOn_const).pow 2)
  have hright : ContinuousOn (fun s => 2*|s|^(2*a+1)+2*W^(2*m)*|s|^(-3 : ℝ))
      (Icc (-U) (-T)) := ((hc (2*a+1)).const_mul 2).add ((hc (-3)).const_mul (2*W^(2*m)))
  have hbound := intervalIntegral.integral_mono_on (μ := volume) hab
    (hleft.intervalIntegrable_of_Icc hab) (hright.intervalIntegrable_of_Icc hab) hpoint
  have hnegInt (p : ℝ) : (∫ s in -U..-T, |s|^p) = ∫ s in T..U, s^p := by
    calc
      _ = ∫ s in -U..-T, (-s)^p := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hab] at hs
        change |s|^p = (-s)^p
        rw [abs_of_neg (hs.2.trans_lt (neg_neg_of_pos hT))]
      _ = _ := by
        simpa only [neg_neg] using
          (intervalIntegral.integral_comp_neg (a := -U) (b := -T) (fun s : ℝ => s^p))
  have hzero : (0 : ℝ) ∉ uIcc T U := by
    rw [uIcc_of_le hTU]
    intro h
    linarith [h.1]
  have hposInt : (∫ s in -U..-T, |s|^(2*a+1)) ≤ U^(2*a+2)/(2*a+2) := by
    rw [hnegInt,integral_rpow (Or.inl (by linarith : -1 < 2*a+1))]
    convert div_le_div_of_nonneg_right
      (sub_le_self (U^(2*a+2)) (Real.rpow_nonneg hT.le (2*a+2)))
      (show 0 ≤ 2*a+2 by linarith) using 1
    ring_nf
  have hsingInt : (∫ s in -U..-T, |s|^(-3 : ℝ)) ≤ T^(-2 : ℝ)/2 := by
    rw [hnegInt,integral_rpow (Or.inr ⟨by norm_num,hzero⟩)]
    norm_num
    have hnonneg : 0 ≤ (U^2)⁻¹ := by positivity
    linarith
  rw [intervalIntegral.integral_add
    ((hc (2*a+1)).const_mul 2 |>.intervalIntegrable_of_Icc hab)
    ((hc (-3)).const_mul (2*W^(2*m)) |>.intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hbound
  have hb : (∫ s in -U..-T, |s|^(-3 : ℝ)*(|s|^(a+2)+W^m)^2) ≤
      2*(U^(2*a+2)/(2*a+2))+2*W^(2*m)*(T^(-2 : ℝ)/2) := by
    refine hbound.trans (add_le_add (mul_le_mul_of_nonneg_left hposInt (by norm_num))
      (mul_le_mul_of_nonneg_left hsingInt (by positivity)))
  have hh := mul_le_mul_of_nonneg_left hb hW
  nlinarith only [hh]

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.5, approximate-scalar
row): the squared outgoing approximate datum gives its actual rectangular
integral bound, keeping T in the leading term and the width power in
the other term until after integration. -/
theorem strip2B_approximateScalarIntegral {T U W a q : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hW : 0 < W) (ha : 0 ≤ a) (hq : 0 ≤ q) :
    (∫ s in -U..-T, ∫ t in -W..0,
      |s|^(2*a)*(T^(2*a+3)+|t|^q)) ≤
      U^(2*a+1)/(2*a+1)*(W*T^(2*a+3)+W^(q+1)/(q+1)) := by
  have hab : -U ≤ -T := neg_le_neg hTU
  have hWle : -W ≤ (0 : ℝ) := neg_nonpos.mpr hW.le
  have hvc : Continuous (fun t : ℝ => |t|^q) :=
    (Real.continuous_rpow_const hq).comp continuous_abs
  have hVI : (∫ t in -W..0, |t|^q) = W^(q+1)/(q+1) := by
    calc
      _ = ∫ t in -W..0, (-t)^q := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hWle] at ht
        change |t|^q = (-t)^q
        rw [abs_of_nonpos ht.2]
      _ = ∫ t in 0..W, t^q := by
        simpa only [neg_zero,neg_neg] using
          (intervalIntegral.integral_comp_neg (a := -W) (b := 0) (fun t : ℝ => t^q))
      _ = _ := by
        rw [integral_rpow (Or.inl (by linarith : -1 < q)),
          Real.zero_rpow (by linarith : q+1 ≠ 0),sub_zero]
  let Q := W*T^(2*a+3)+W^(q+1)/(q+1)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hinner (s : ℝ) : (∫ t in -W..0,
      |s|^(2*a)*(T^(2*a+3)+|t|^q)) = |s|^(2*a)*Q := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hvc.intervalIntegrable (-W) 0),
      intervalIntegral.integral_const,hVI]
    simp only [sub_neg_eq_add,zero_add,smul_eq_mul]
    rfl
  have houter : (∫ s in -U..-T, |s|^(2*a)) ≤ U^(2*a+1)/(2*a+1) := by
    have heq : (∫ s in -U..-T, |s|^(2*a)) = ∫ s in T..U, s^(2*a) := by
      calc
        _ = ∫ s in -U..-T, (-s)^(2*a) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le hab] at hs
          change |s|^(2*a) = (-s)^(2*a)
          rw [abs_of_neg (hs.2.trans_lt (neg_neg_of_pos hT))]
        _ = _ := by
          simpa only [neg_neg] using
            (intervalIntegral.integral_comp_neg (a := -U) (b := -T) (fun s : ℝ => s^(2*a)))
    rw [heq,integral_rpow (Or.inl (by linarith : -1 < 2*a))]
    exact div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg hT.le _)) (by linarith)
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right houter hQ

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.6): a nonnegative
incoming power can be extracted from either source energy row on the
whole negative bootstrap rectangle. Both integrability requirements
are derived from continuity, and the square remains inside the integral. -/
theorem strip2B_weightedIntegralComparison {u uEnd VEnd V p beta : ℝ}
    {f : ℝ × ℝ → ℝ} (hu : u ≤ uEnd) (huEnd : uEnd < 0)
    (hV : VEnd ≤ V) (hbeta : 0 ≤ beta)
    (hf : ContinuousOn f (Icc u uEnd ×ˢ Icc VEnd V)) :
    (∫ s in u..uEnd, ∫ t in VEnd..V, |s|^(p+beta)*f (s,t)^2) ≤
      |u|^beta*(∫ s in u..uEnd, ∫ t in VEnd..V, |s|^p*f (s,t)^2) := by
  let R := Icc u uEnd ×ˢ Icc VEnd V
  have hspos : ∀ q ∈ R, 0 < |q.1| :=
    fun q hq => abs_pos.mpr (hq.1.2.trans_lt huEnd).ne
  have hc (a : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^a) R :=
    continuous_fst.abs.continuousOn.rpow_const (fun q hq => Or.inl (hspos q hq).ne')
  have hleft : ContinuousOn (fun q : ℝ × ℝ => |q.1|^(p+beta)*f q^2) R :=
    (hc (p+beta)).mul (hf.pow 2)
  have hright : ContinuousOn (fun q : ℝ × ℝ => |u|^beta*(|q.1|^p*f q^2)) R :=
    ((hc p).mul (hf.pow 2)).const_mul _
  have hpoint : ∀ q ∈ R, |q.1|^(p+beta)*f q^2 ≤ |u|^beta*(|q.1|^p*f q^2) := by
    intro q hq
    have hq0 : q.1 < 0 := hq.1.2.trans_lt huEnd
    have hu0 : u < 0 := hu.trans_lt huEnd
    have hqU : |q.1| ≤ |u| := by
      rw [abs_of_neg hq0,abs_of_neg hu0]
      exact neg_le_neg hq.1.1
    have hb := Real.rpow_le_rpow (abs_nonneg q.1) hqU hbeta
    rw [Real.rpow_add (hspos q hq)]
    have hh := mul_le_mul_of_nonneg_right hb
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg q.1) p) (sq_nonneg (f q)))
    nlinarith only [hh]
  have hLi := (strip2B_outerIntervalIntegrable hu hV hleft).1
  have hRi := (strip2B_outerIntervalIntegrable hu hV hright).1
  have houter := intervalIntegral.integral_mono_on (μ := volume) hu hLi hRi
    (fun s hs => by
      have hmap : ∀ t ∈ Icc VEnd V, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
      exact intervalIntegral.integral_mono_on hV
        ((hleft.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hV)
        ((hright.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hV)
        (fun t ht => hpoint (s,t) (hmap t ht)))
  simpa only [intervalIntegral.integral_const_mul] using houter

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.5, F row): the source
width relation absorbs the terminal-cone factor uniformly. For the
source values m=2n-1 and rho=(a+2)/(2n), the balance below is exact.
The coefficient K+K^(2m+1) precedes every cone scale. -/
theorem strip2B_uniformForcingRow {T U W a m rho K : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 < W)
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hrho : 0 ≤ rho) (hrhoa : rho ≤ a+1)
    (hbalance : rho*(2*m+2) = 2*a+4) (hK : 1 ≤ K)
    (hwidth : W ≤ K*T^rho) :
    W*(∫ s in -U..-T, |s|^(-3 : ℝ)*(|s|^(a+2)+W^m)^2) ≤
      (K+K^(2*m+1))*U^(2*a+2-rho) := by
  have hU : 0 < U := hT.trans_le hTU
  have hK0 : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1).trans hK
  have hH : 0 < 2*a+2 := by linarith
  have hbeta : 0 ≤ 2*a+2-rho := by linarith
  have hT1 : T ≤ 1 := hTU.trans hU1
  have hWle : W ≤ K := hwidth.trans (by
    have hp : T^rho ≤ 1 := Real.rpow_le_one hT.le hT1 hrho
    nlinarith only [mul_le_mul_of_nonneg_left hp hK0])
  have hlead : (2*W/(2*a+2))*U^(2*a+2) ≤ K*U^(2*a+2-rho) := by
    have hc : 2*W/(2*a+2) ≤ K := by
      apply (div_le_iff₀ hH).mpr
      nlinarith [mul_nonneg hK0 ha]
    exact (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hU.le _)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) hK0)
  have hpower : (K*T^rho)^(2*m+1)*T^(-2 : ℝ) =
      K^(2*m+1)*T^(2*a+2-rho) := by
    rw [Real.mul_rpow hK0 (Real.rpow_nonneg hT.le rho),← Real.rpow_mul hT.le]
    calc
      _ = K^(2*m+1)*(T^(rho*(2*m+1))*T^(-2 : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hT]
        congr 2
        nlinarith only [hbalance]
  have htail : W^(2*m+1)*T^(-2 : ℝ) ≤ K^(2*m+1)*U^(2*a+2-rho) := by
    calc
      _ ≤ (K*T^rho)^(2*m+1)*T^(-2 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hW.le hwidth (by linarith)) (Real.rpow_nonneg hT.le _)
      _ = K^(2*m+1)*T^(2*a+2-rho) := hpower
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hTU hbeta)
        (Real.rpow_nonneg hK0 _)
  have hsplit : 2*W*(U^(2*a+2)/(2*a+2)+W^(2*m)*T^(-2 : ℝ)/2) =
      (2*W/(2*a+2))*U^(2*a+2)+W^(2*m+1)*T^(-2 : ℝ) := by
    rw [Real.rpow_add hW,Real.rpow_one]
    ring
  have hh := strip2B_forcingIntegral (m := m) hT hTU hW.le ha
  rw [hsplit] at hh
  exact hh.trans (by nlinarith only [hlead,htail])

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.5, approximate-scalar
row): the source width balance gives the corrected uniform incoming
power with an explicit coefficient fixed before T,U,W. The T factor
in the outgoing datum is preserved until its power is absorbed. -/
theorem strip2B_uniformApproximateScalarRow {T U W a q rho K : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 < W)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hrho : 0 ≤ rho) (hrhoa : rho ≤ a+1)
    (hbalance : rho*(q+2) = a+2) (hK : 1 ≤ K)
    (hwidth : W ≤ K*T^rho) :
    (∫ s in -U..-T, ∫ t in -W..0, |s|^(2*a)*(T^(2*a+3)+|t|^q)) ≤
      (K+K^(q+1))*U^(3*a+3-rho) := by
  have hU : 0 < U := hT.trans_le hTU
  have hK0 : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1).trans hK
  have hT1 : T ≤ 1 := hTU.trans hU1
  have hbeta : 0 ≤ a+2-rho := by linarith
  have hlead : W*T^(2*a+3) ≤ K*U^(a+2-rho) := by
    calc
      _ ≤ (K*T^rho)*T^(2*a+3) :=
        mul_le_mul_of_nonneg_right hwidth (Real.rpow_nonneg hT.le _)
      _ = K*T^(rho+(2*a+3)) := by rw [mul_assoc,← Real.rpow_add hT]
      _ ≤ K*T^(a+2-rho) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hT hT1 (by linarith)) hK0
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hTU hbeta) hK0
  have htail : W^(q+1)/(q+1) ≤ K^(q+1)*U^(a+2-rho) := by
    have hcoeff : W^(q+1)/(q+1) ≤ W^(q+1) :=
      div_le_self (Real.rpow_nonneg hW.le _) (by linarith)
    have hpower : (K*T^rho)^(q+1) = K^(q+1)*T^(a+2-rho) := by
      rw [Real.mul_rpow hK0 (Real.rpow_nonneg hT.le _),← Real.rpow_mul hT.le]
      congr 2
      nlinarith only [hbalance]
    calc
      _ ≤ W^(q+1) := hcoeff
      _ ≤ (K*T^rho)^(q+1) := Real.rpow_le_rpow hW.le hwidth (by linarith)
      _ = K^(q+1)*T^(a+2-rho) := hpower
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hTU hbeta)
        (Real.rpow_nonneg hK0 _)
  have hbracket : W*T^(2*a+3)+W^(q+1)/(q+1) ≤
      (K+K^(q+1))*U^(a+2-rho) := by nlinarith only [hlead,htail]
  have hprefix : U^(2*a+1)/(2*a+1) ≤ U^(2*a+1) :=
    div_le_self (Real.rpow_nonneg hU.le _) (by linarith)
  have hh := strip2B_approximateScalarIntegral (q := q) hT hTU hW ha hq
  refine hh.trans ?_
  have hm := mul_le_mul hprefix hbracket (by positivity)
    (Real.rpow_nonneg hU.le (2*a+1))
  refine hm.trans_eq ?_
  calc
    _ = (K+K^(q+1))*(U^(2*a+1)*U^(a+2-rho)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hU]
      congr 2
      ring

end CriticalCollapse.RrChainC
