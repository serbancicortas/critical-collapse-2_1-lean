module

public import CriticalCollapse.Proofs.RrChainE.RayIntegration
public import CriticalCollapse.Proofs.RrChainE.FirstStripTransport
public import CriticalCollapse.Proofs.Rrx294.LogPower

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory DoubleNull

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.3).
Subtract the two radius wave equations in the common outgoing chart.
The source bracket contains both the radius ratio and the outgoing
radius-jet ratio. -/
theorem rr64c1_radiusSource {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D O r phi)
    (hSolE : IsDoubleNullSolution 3 Λ D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hr : r p ≠ 0) (hv : partialV D r p ≠ 0) (hvE : partialV D rE p ≠ 0) :
    let gamma := Model2.renormLapse D O r p
    let gammaE := Model2.renormLapse D OE rE p
    partialV D (fun q => partialU D rE q-partialU D r q) p =
      (Λ/2)*gamma*r p*partialV D r p*
        ((gammaE/gamma)*(rE p/r p)*(partialV D rE p/partialV D r p)-1) := by
  have hR : ContDiffOn ℝ 2 r D := hSol.2.2.2.1.of_le (by norm_num)
  have hRE : ContDiffOn ℝ 2 rE D := hSolE.2.2.2.1.of_le (by norm_num)
  have hO : O p ≠ 0 := (hSol.2.2.2.2.2.1 p hp).ne'
  have h1 := (hSol.2.2.2.2.2.2 p hp).2.1
  have h2 := (hSolE.2.2.2.2.2.2 p hp).2.1
  dsimp only
  rw [partialV_sub (hSol.2.1 p hp)
    (differentiableWithinAt_partialU hRE hSolE.2.1 hp)
    (differentiableWithinAt_partialU hR hSol.2.1 hp),
    ← partialU_partialV_comm hRE hSolE.2.1 hp hpi,
    ← partialU_partialV_comm hR hSol.2.1 hp hpi]
  unfold Model2.renormLapse
  field_simp [hr,hv,hvE,hO]
  linear_combination h2-h1

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.3).
The exact radius-source bracket has an incoming contribution from the
lapse, radius and corrected radius-jet ratios, and an outgoing contribution
from the inverse chart factor. -/
theorem rr64c1_radiusBracket {g r v m L E incoming outgoing : ℝ}
    (hG : |g-1| ≤ E*incoming) (hR : |r-1| ≤ E*incoming)
    (hV : |v-1| ≤ E*incoming) (hM : |m-1| ≤ E*outgoing)
    (hGcap : |g| ≤ L) (hRcap : |r| ≤ L) (hVcap : |v| ≤ L) :
    |g*r*v*m-1| ≤ E*((L^2+L+1)*incoming+L^3*outgoing) := by
  have hL : 0 ≤ L := (abs_nonneg g).trans hGcap
  have hGR : |g*r| ≤ L^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hGcap hRcap (abs_nonneg _) hL
  have hGRV : |g*r*v| ≤ L^3 := by
    rw [abs_mul,pow_succ]
    exact mul_le_mul hGR hVcap (abs_nonneg _) (sq_nonneg _)
  have hi : 0 ≤ E*incoming := (abs_nonneg _).trans hG
  have ho : 0 ≤ E*outgoing := (abs_nonneg _).trans hM
  calc
    |g*r*v*m-1| = |g*r*v*(m-1)+g*r*(v-1)+g*(r-1)+(g-1)| := by ring_nf
    _ ≤ |g*r*v*(m-1)|+|g*r*(v-1)|+|g*(r-1)|+|g-1| := by
      apply (abs_add_le _ _).trans
      gcongr
      apply (abs_add_le _ _).trans
      gcongr
      exact abs_add_le _ _
    _ ≤ L^3*(E*outgoing)+L^2*(E*incoming)+L*(E*incoming)+E*incoming := by
      simp only [abs_mul] at hGR hGRV ⊢
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul hGRV hM (abs_nonneg _) (pow_nonneg hL _))
        (mul_le_mul hGR hV (abs_nonneg _) (sq_nonneg _)))
        (mul_le_mul hGcap hR (abs_nonneg _) hL)) hG
    _ = _ := by ring

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.3).
The incoming radius derivative difference propagates from the matching curve.
Integrating the outgoing logarithm on the negative strip gives a coefficient
uniform in the right endpoint, followed by the required incoming power. -/
theorem rr64c1_radiusTransport {a b U d beta theta K M B eps : ℝ}
    {F source : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0)
    (hU : U ∈ Ioc (0 : ℝ) 1)
    (hBeta : beta ≤ 1) (hMargin : 1 ≤ d+beta)
    (hTheta : theta ∈ Ioo (0 : ℝ) 1)
    (hK : 0 < K) (hM : 0 ≤ M) (hEps : 0 ≤ eps)
    (hWidth : |a| ≤ K*U^beta)
    (hF : ∀ v ∈ Icc a b, HasDerivWithinAt F (source v) (Icc a b) v)
    (hSource : ContinuousOn source (Icc a b))
    (hCurve : |F a| ≤ B*eps*U^2)
    (hBound : ∀ v ∈ Icc a b,
      |source v| ≤ M*eps*U^(d+1)*
        ((1+Real.log (1/U))+(1+Real.log (1/|v|)))) :
    |F b| ≤ (B+M/theta*(K+K^(1-theta)/(1-theta)))*eps*U^(2-theta) := by
  have hAbs (v : ℝ) (hv : v ∈ Icc a b) : 0 < |v| :=
    abs_pos.mpr (hv.2.trans_lt hb).ne
  have hUpos : 0 < U := hU.1
  have ht : 0 < theta := hTheta.1
  have hRest : 0 < 1-theta := sub_pos.mpr hTheta.2
  have hPref : 0 ≤ M*eps*U^(d+1) := by positivity
  have hLog (x : ℝ) (hx : 0 < x) :
      1+Real.log (1/x) ≤ theta⁻¹*x^(-theta) := by
    have h := Rrx294.rrP_one_add_log_le (one_div_pos.mpr hx) ht hTheta.2.le
    simpa only [one_div, Real.inv_rpow hx.le, Real.rpow_neg hx.le] using h
  have hDiff := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun v hv => (hF v hv).continuousWithinAt)
    (fun v hv => (hF v ⟨hv.1.le,hv.2.le⟩).hasDerivAt (Icc_mem_nhds hv.1 hv.2))
    (hSource.intervalIntegrable_of_Icc hab)
  have hPow : ContinuousOn (fun v : ℝ => |v|^(-theta)) (Icc a b) :=
    continuous_abs.continuousOn.rpow_const (fun v hv => Or.inl (hAbs v hv).ne')
  let A := M*eps*U^(d+1)/theta
  have hInt : (∫ v in a..b, |source v|) ≤
      ∫ v in a..b, A*U^(-theta)+A*|v|^(-theta) := by
    refine intervalIntegral.integral_mono_on hab
      (hSource.abs.intervalIntegrable_of_Icc hab)
      ((continuousOn_const.add (hPow.const_mul A)).intervalIntegrable_of_Icc hab) ?_
    intro v hv
    refine (hBound v hv).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (hLog U hUpos) (hLog |v| (hAbs v hv))) hPref)
    dsimp [A]
    ring_nf
    exact le_rfl
  rw [intervalIntegral.integral_add (intervalIntegrable_const)
    ((hPow.const_mul A).intervalIntegrable_of_Icc hab), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    show (∫ v in a..b, |v|^(-theta)) =
        (|a|^(1-theta)-|b|^(1-theta))/(1-theta) by
      simpa only [sub_sub_cancel_left] using rm61omega_integralPower hab hb hRest] at hInt
  simp only [smul_eq_mul] at hInt
  have hWidth' : b-a ≤ K*U^beta := by
    have h := hWidth
    rw [abs_of_neg (hab.trans_lt hb)] at h
    linarith
  have hPower : (|a|^(1-theta)-|b|^(1-theta))/(1-theta) ≤
      K^(1-theta)*U^(beta*(1-theta))/(1-theta) := by
    apply (div_le_div_iff_of_pos_right (sub_pos.mpr hTheta.2)).mpr
    have h := Real.rpow_le_rpow (abs_nonneg a) hWidth (sub_nonneg.mpr hTheta.2.le)
    rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hU.1.le] at h
    exact (sub_le_self _ (by positivity)).trans h
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hFirst := mul_le_mul_of_nonneg_right hWidth'
    (mul_nonneg hA (Real.rpow_nonneg hU.1.le (-theta)))
  have hSecond := mul_le_mul_of_nonneg_left hPower hA
  have hSum : (∫ v in a..b, |source v|) ≤
      (M/theta*K)*eps*U^(d+1+beta-theta)+
      (M/theta*(K^(1-theta)/(1-theta)))*eps*U^(d+1+beta*(1-theta)) := by
    refine (hInt.trans (add_le_add hFirst hSecond)).trans_eq ?_
    dsimp [A]
    rw [show d+1+beta-theta = (d+1)+(beta+(-theta)) by ring,
      Real.rpow_add hUpos (d+1) (beta+(-theta)),
      Real.rpow_add hUpos beta (-theta),
      Real.rpow_add hUpos (d+1) (beta*(1-theta))]
    ring
  have hGain1 : 2-theta ≤ d+1+beta-theta := by linarith
  have hGain2 : 2-theta ≤ d+1+beta*(1-theta) := by
    nlinarith only [hMargin, mul_nonneg (sub_nonneg.mpr hBeta) hTheta.1.le]
  have hB : 0 ≤ B*eps :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hCurve) (sq_pos_of_pos hU.1)
  have hCurve' : |F a| ≤ B*eps*U^(2-theta) := by
    refine hCurve.trans (mul_le_mul_of_nonneg_left ?_ hB)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hU.1 hU.2 (by linarith [hTheta.1])
  have hTerm1 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hU.1 hU.2 hGain1)
    (show 0 ≤ M/theta*K*eps by positivity)
  have hTerm2 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hU.1 hU.2 hGain2)
    (show 0 ≤ M/theta*(K^(1-theta)/(1-theta))*eps by positivity)
  have hChange : |F b-F a| ≤ ∫ v in a..b, |source v| := by
    rw [← hDiff]
    exact intervalIntegral.abs_integral_le_integral_abs hab
  calc
    |F b| ≤ |F a|+|F b-F a| := by
      calc
      |F b| = |F a+(F b-F a)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      refine (add_le_add hCurve' (hChange.trans (hSum.trans (add_le_add hTerm1 hTerm2)))).trans_eq ?_
      ring

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.3).
On a closed outgoing slice of two frozen double-null solutions, the
radius wave equation supplies the precise forcing for the incoming
radius derivative difference, including at the slice endpoints. -/
theorem rr64c1_radiusTransportOnSlice {D : Set (ℝ × ℝ)} {Λ u a b d beta theta K M B eps : ℝ}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D O r phi)
    (hSolE : IsDoubleNullSolution 3 Λ D OE rE phiE)
    (hab : a ≤ b) (hb : b < 0) (hu : |u| ∈ Ioc (0 : ℝ) 1)
    (hBeta : beta ≤ 1) (hMargin : 1 ≤ d+beta)
    (hTheta : theta ∈ Ioo (0 : ℝ) 1)
    (hK : 0 < K) (hM : 0 ≤ M) (hEps : 0 ≤ eps)
    (hWidth : |a| ≤ K*|u|^beta)
    (hLine : MapsTo (fun v : ℝ => (u,v)) (Icc a b) D)
    (hInterior : MapsTo (fun v : ℝ => (u,v)) (Icc a b) (closure (interior D)))
    (hCurve : |partialU D rE (u,a)-partialU D r (u,a)| ≤ B*eps*|u|^2)
    (hBound : ∀ v ∈ Icc a b,
      |(Λ/2)*(OE (u,v)*rE (u,v)-O (u,v)*r (u,v))| ≤ M*eps*|u|^(d+1)*
        ((1+Real.log (1/|u|))+(1+Real.log (1/|v|)))) :
    |partialU D rE (u,b)-partialU D r (u,b)| ≤
      (B+M/theta*(K+K^(1-theta)/(1-theta)))*eps*|u|^(2-theta) := by
  let f : ℝ × ℝ → ℝ := fun p => partialU D rE p-partialU D r p
  let source : ℝ → ℝ := fun v => (Λ/2)*(OE (u,v)*rE (u,v)-O (u,v)*r (u,v))
  have hR : ContDiffOn ℝ 2 r D := hSol.2.2.2.1.of_le (by norm_num)
  have hRE : ContDiffOn ℝ 2 rE D := hSolE.2.2.2.1.of_le (by norm_num)
  have hd (v : ℝ) (hv : v ∈ Icc a b) :
      HasDerivWithinAt (fun w => f (u,w)) (source v) (Icc a b) v := by
    have hz : (u,v) ∈ D := hLine hv
    have hzi := hInterior hv
    have hDr := differentiableWithinAt_partialU hR hSol.2.1 hz
    have hDrE := differentiableWithinAt_partialU hRE hSolE.2.1 hz
    have hPath : HasDerivWithinAt (fun w : ℝ => (u,w)) ((0 : ℝ), (1 : ℝ)) (Icc a b) v :=
      (hasDerivWithinAt_const v (Icc a b) u).prodMk (hasDerivWithinAt_id v (Icc a b))
    have hDerivative : partialV D f (u,v) = source v := by
      dsimp only [f,source]
      rw [partialV_sub (hSol.2.1 (u,v) hz) hDrE hDr,
        ← partialU_partialV_comm hRE hSolE.2.1 hz hzi,
        ← partialU_partialV_comm hR hSol.2.1 hz hzi]
      have h1 := (hSol.2.2.2.2.2.2 (u,v) hz).2.1
      have h2 := (hSolE.2.2.2.2.2.2 (u,v) hz).2.1
      linarith only [h1,h2]
    rw [← hDerivative]
    exact (hDrE.sub hDr).hasFDerivWithinAt.comp_hasDerivWithinAt v hPath hLine
  have hC (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g D) :
      ContinuousOn (fun v => g (u,v)) (Icc a b) :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn hLine
  have hSource : ContinuousOn source (Icc a b) :=
    (((hC OE hSolE.2.2.1.continuousOn).mul (hC rE hRE.continuousOn)).sub
      ((hC O hSol.2.2.1.continuousOn).mul (hC r hR.continuousOn))).const_mul (Λ/2)
  exact rr64c1_radiusTransport (F := fun w => f (u,w)) hab hb hu hBeta hMargin hTheta hK hM hEps hWidth
    hd hSource hCurve hBound

end CriticalCollapse.RrChainE
