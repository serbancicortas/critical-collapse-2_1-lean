module

public import CriticalCollapse.Proofs.Rrx294.LogPower
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.2, chart factor).
For the ratio of outgoing derivatives, the loss in either direction
is linear in epsilon times the outgoing logarithm. The bound on
epsilon times that logarithm gives a uniform exponential coefficient. -/
theorem rr64c1_outgoingChartWeights {a eps v L theta : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1)
    (he : 0 ≤ eps) (he1 : eps ≤ 1)
    (hv : 0 < v) (hv1 : v ≤ 1)
    (hL : eps*Real.log (1/v) ≤ L) (ht : 0 < theta) (ht1 : theta ≤ 1) :
    let ae := (1-eps)^2*a
    let mu := ((1-a)/(1-ae))*v^(ae-a)
    let K := 2*a/(1-a)
    let M := K+2*a*L
    0 < mu ∧
    mu ≤ Real.exp M ∧ mu⁻¹ ≤ Real.exp M ∧
    |mu-1| ≤ Real.exp M*K*eps*theta⁻¹*v^(-theta) ∧
    |mu⁻¹-1| ≤ Real.exp M*K*eps*theta⁻¹*v^(-theta) := by
  intro ae mu K M
  let k := a*eps*(2-eps)
  let l := Real.log (1/v)
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg ha he) (by linarith)
  have haGap : 0 < 1-a := sub_pos.mpr ha1
  have hAe : 1-ae = (1-a)+k := by dsimp [ae,k]; ring
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hl : 0 ≤ l := Real.log_nonneg ((le_div_iff₀ hv).mpr (by simpa using hv1))
  have hkUpper : k ≤ 2*a*eps := by
    dsimp [k]
    nlinarith only [mul_nonneg ha (sq_nonneg eps)]
  have hak : 2*a ≤ K := by
    dsimp [K]
    rw [le_div_iff₀ haGap]
    nlinarith only [sq_nonneg a]
  have hq : 0 ≤ k/(1-a) := div_nonneg hk haGap.le
  have hlog1 : 0 ≤ Real.log (1+k/(1-a)) := Real.log_nonneg (by linarith)
  have hlog2 : Real.log (1+k/(1-a)) ≤ K*eps := by
    refine (Real.log_le_sub_one_of_pos (show 0 < 1+k/(1-a) by linarith)).trans ?_
    have h := (div_le_div_iff_of_pos_right haGap).mpr hkUpper
    convert h using 1 <;> ring
  have hmuPos : 0 < mu := by
    dsimp only [mu]
    rw [hAe]
    exact mul_pos (div_pos haGap (add_pos_of_pos_of_nonneg haGap hk))
      (Real.rpow_pos_of_pos hv _)
  have hmuLog : Real.log mu = k*l-Real.log (1+k/(1-a)) := by
    have hratio : (1-a)/(1-ae) = (1+k/(1-a))⁻¹ := by
      rw [hAe]
      symm
      apply inv_eq_of_mul_eq_one_left
      field_simp
    have hpow : ae-a = -k := by dsimp [ae,k]; ring
    have hlEq : l = -Real.log v := by dsimp [l]; rw [one_div,Real.log_inv]
    dsimp only [mu]
    rw [hratio,hpow,Real.log_mul (inv_ne_zero (show 1+k/(1-a) ≠ 0 by linarith))
      (Real.rpow_pos_of_pos hv _).ne',Real.log_inv,Real.log_rpow hv,hlEq]
    ring
  have habs : |Real.log mu| ≤ K*eps+k*l := by
    rw [hmuLog]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hk hl),abs_of_nonneg hlog1]
    linarith only [hlog2]
  have hBound : |Real.log mu| ≤ M := by
    refine habs.trans ?_
    have h1 := mul_le_mul_of_nonneg_left he1 hK
    have h2 := mul_le_mul_of_nonneg_right hkUpper hl
    change eps*l ≤ L at hL
    have h3 := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*a by positivity)
    dsimp [M]
    linarith only [h1,h2,h3]
  have hLoss : |Real.log mu| ≤ K*eps*(theta⁻¹*v^(-theta)) := by
    have h1 := mul_le_mul_of_nonneg_right (hkUpper.trans
      (mul_le_mul_of_nonneg_right hak he)) hl
    have hlog := Rrx294.rrP_one_add_log_le (one_div_pos.mpr hv) ht ht1
    rw [one_div,Real.inv_rpow hv.le,← Real.rpow_neg hv.le] at hlog
    calc
      _ ≤ K*eps+k*l := habs
      _ ≤ K*eps+K*eps*l := add_le_add le_rfl h1
      _ = K*eps*(1+l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [l,one_div] using hlog)
        (mul_nonneg hK he)
  have hmu := Real.exp_log hmuPos
  have hmuInv := Real.exp_neg (Real.log mu)
  rw [hmu] at hmuInv
  have hBInv : |-Real.log mu| ≤ M := by simpa using hBound
  have h1 := (Rrx294.rrP_exp_sub_one hBound).trans
    (mul_le_mul_of_nonneg_left hLoss (Real.exp_pos M).le)
  have h2 := (Rrx294.rrP_exp_sub_one hBInv).trans
    (mul_le_mul_of_nonneg_left (show |-Real.log mu| ≤ _ by simpa using hLoss)
      (Real.exp_pos M).le)
  rw [hmu] at h1
  rw [hmuInv] at h2
  refine ⟨hmuPos,?_,?_,?_,?_⟩
  · rw [← hmu]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hBound)
  · rw [← hmuInv]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hBInv)
  · exact h1.trans_eq (by ring)
  · exact h2.trans_eq (by ring)

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.2, (K1)–(K2)).
Either logarithmic bootstrap bound gives an exponential ratio estimate
with a coefficient fixed by the bootstrap coefficient and the uniform
incoming logarithmic cutoff. This applies to both the lapse and the
outgoing radius slope. -/
theorem rr64c1_bootstrapExpWeights {w eps L M theta delta : ℝ}
    (hw : 0 < w) (he : 0 ≤ eps) (he1 : eps ≤ 1) (hM : 0 ≤ M)
    (hL : eps*Real.log (1/w) ≤ L) (ht : 0 < theta) (ht1 : theta ≤ 1)
    (hDelta : |delta| ≤ M*eps*(1+Real.log (1/w))) :
    let C := Real.exp (M*(1+L))
    Real.exp delta ≤ C ∧
    |Real.exp delta-1| ≤ C*M*eps*(1+Real.log (1/w)) ∧
    |Real.exp delta-1| ≤ C*M*eps*theta⁻¹*w^(-theta) := by
  intro C
  have hDeltaUniform : |delta| ≤ M*(1+L) := by
    refine hDelta.trans ?_
    rw [mul_assoc,mul_add,mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add he1 hL) hM
  have hLinear : |Real.exp delta-1| ≤ C*M*eps*(1+Real.log (1/w)) := by
    calc
      _ ≤ C*|delta| := Rrx294.rrP_exp_sub_one hDeltaUniform
      _ ≤ C*(M*eps*(1+Real.log (1/w))) :=
        mul_le_mul_of_nonneg_left hDelta (Real.exp_pos _).le
      _ = _ := by ring
  have hLog := Rrx294.rrP_one_add_log_le (one_div_pos.mpr hw) ht ht1
  rw [one_div,Real.inv_rpow hw.le,← Real.rpow_neg hw.le] at hLog
  refine ⟨Real.exp_le_exp.mpr ((le_abs_self _).trans hDeltaUniform),hLinear,?_⟩
  have hPower : 1+Real.log (1/w) ≤ theta⁻¹*w^(-theta) := by
    simpa only [one_div] using hLog
  exact hLinear.trans ((mul_le_mul_of_nonneg_left hPower
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le hM) he)).trans_eq (by ring))

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.2 and §2.6).
On the matching curve the physical outgoing scale is bounded below
by (k |u|^{a+2}). Choosing the power loss before converting charts
preserves the full incoming exponent in the boundary scalar flux. -/
theorem rr64c1_matchingChartWeights {a eps v L theta k U : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1)
    (he : 0 ≤ eps) (he1 : eps ≤ 1)
    (hv : 0 < v) (hv1 : v ≤ 1)
    (hL : eps*Real.log (1/v) ≤ L) (ht : 0 < theta) (ht1 : theta ≤ 1)
    (hk : 0 < k) (hU : 0 < U) (hCurve : k*U^(a+2) ≤ v) :
    let ae := (1-eps)^2*a
    let mu := ((1-a)/(1-ae))*v^(ae-a)
    let K := 2*a/(1-a)
    let t := theta/(a+2)
    let C := Real.exp (K+2*a*L)*K*t⁻¹*k^(-t)
    |mu-1| ≤ C*eps*U^(-theta) ∧ |mu⁻¹-1| ≤ C*eps*U^(-theta) := by
  intro ae mu K t C
  have ha2 : 0 < a+2 := by linarith
  have ht' : 0 < t := div_pos ht ha2
  have ht1' : t ≤ 1 := (div_le_iff₀ ha2).mpr (by linarith)
  obtain ⟨_,_,_,hmu,hinv⟩ := rr64c1_outgoingChartWeights ha ha1 he he1 hv hv1 hL ht' ht1'
  have hPos : 0 < k*U^(a+2) := by positivity
  have hPower := Real.rpow_le_rpow_of_nonpos hPos hCurve (neg_nonpos.mpr ht'.le)
  rw [Real.mul_rpow hk.le (Real.rpow_nonneg hU.le _),← Real.rpow_mul hU.le] at hPower
  have hExponent : (a+2)*(-t) = -theta := by
    dsimp [t]
    field_simp
  rw [hExponent] at hPower
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hEstimate : Real.exp (K+2*a*L)*K*eps*t⁻¹*v^(-t) ≤ C*eps*U^(-theta) := by
    refine (mul_le_mul_of_nonneg_left hPower (show 0 ≤ Real.exp (K+2*a*L)*K*eps*t⁻¹ by
      positivity)).trans_eq ?_
    dsimp [C]
    ring
  exact ⟨hmu.trans hEstimate,hinv.trans hEstimate⟩

private theorem firstStripPowerJet {c eps left right v : ℝ}
    (hC : (NCData.cEps c eps)^2 < 1) (hRight : right < 0)
    (hv : v ∈ Set.Icc left right) :
    let p := 1-(NCData.cEps c eps)^2
    HasDerivWithinAt (RrChainC.firstStripPowerV c eps) (p*|v|^(p-1))
      (Set.Icc left right) v := by
  intro p
  have hp : 0 < p := sub_pos.mpr hC
  have hv0 : v < 0 := hv.2.trans_lt hRight
  have hIndex : 1/(2*RrChainC.firstStripIndex c eps) = p := by
    change 1/(2*(1/(2*p))) = p
    field_simp [hp.ne']
  have hJet := EpsChainB.negativePowerChart_hasDerivAt (p := p) hv0
  rw [← abs_of_neg hv0] at hJet
  refine hJet.hasDerivWithinAt.congr ?_ ?_
  · intro z hz
    dsimp [RrChainC.firstStripPowerV,EpsChainB.negativePowerChart]
    rw [hIndex,abs_of_neg (hz.2.trans_lt hRight)]
  · dsimp [RrChainC.firstStripPowerV,EpsChainB.negativePowerChart]
    rw [hIndex,abs_of_neg hv0]

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.2 and TeX L.2585).
The chart factor in the two scalar difference transports is the
ratio of the two actual outgoing power-chart derivatives. The formula
uses within-interval derivatives at both ends of the negative strip. -/
theorem rr64c1_powerChartRatio {c eps left right v : ℝ}
    (hc : c^2 < 1) (hce : (NCData.cEps c eps)^2 < 1)
    (hInterval : left < right) (hRight : right < 0)
    (hv : v ∈ Set.Icc left right) :
    let a := c^2
    let ae := (1-eps)^2*a
    let s := Set.Icc left right
    derivWithin (RrChainC.firstStripPowerV c 0) s v /
      derivWithin (RrChainC.firstStripPowerV c eps) s v =
        ((1-a)/(1-ae))*|v|^(ae-a) := by
  intro a ae s
  have h0 : (NCData.cEps c 0)^2 = a := by simp [NCData.cEps,a]
  have hE : (NCData.cEps c eps)^2 = ae := by dsimp [NCData.cEps,ae,a]; ring
  have hw : 0 < |v| := abs_pos.mpr (hv.2.trans_lt hRight).ne
  have hu := uniqueDiffOn_Icc hInterval v hv
  have hD := (firstStripPowerJet (eps := 0) (by rwa [h0]) hRight hv).derivWithin hu
  have hDE := (firstStripPowerJet hce hRight hv).derivWithin hu
  rw [hD,hDE,h0,hE,mul_div_mul_comm,← Real.rpow_sub hw]
  congr 2
  ring

end CriticalCollapse.RrChainE
