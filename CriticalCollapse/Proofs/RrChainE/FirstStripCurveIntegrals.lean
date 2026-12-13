module

public import CriticalCollapse.Proofs.RrChainE.RayIntegration
public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergyLosses

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.7, estimate (I)).
The incoming scale on the matching curve supplies the negative power
in the bulk kernel. The estimate is uniform as the upper end of the
negative outgoing interval approaches zero. -/
theorem rr64c1_matchingCurveIntegral {a b U beta K k e f : ℝ} {s : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (hU : 0 < U)
    (hK : 0 < K) (hk : 0 < k) (hf : f ≤ 0)
    (hExponent : 0 < e+f/beta+1)
    (hWidth : |a| ≤ K*U^beta)
    (hs : ∀ v ∈ Icc a b, k*|v|^(1/beta) ≤ s v)
    (hsc : ContinuousOn s (Icc a b)) :
    (∫ v in a..b, |v|^e*(s v)^f) ≤
      k^f*K^(e+f/beta+1)/(e+f/beta+1)*U^(beta*(e+f/beta+1)) := by
  let rho := e+f/beta+1
  have hpos : ∀ v ∈ Icc a b, 0 < |v| :=
    fun v hv => abs_pos.mpr (hv.2.trans_lt hb).ne
  have hspos : ∀ v ∈ Icc a b, 0 < s v :=
    fun v hv => (mul_pos hk (Real.rpow_pos_of_pos (hpos v hv) _)).trans_le (hs v hv)
  have hleft : ContinuousOn (fun v : ℝ => |v|^e*(s v)^f) (Icc a b) :=
    (continuous_abs.continuousOn.rpow_const (fun v hv => Or.inl (hpos v hv).ne')).mul
      (hsc.rpow_const (fun v hv => Or.inl (hspos v hv).ne'))
  have hright : ContinuousOn (fun v : ℝ => k^f*|v|^(rho-1)) (Icc a b) :=
    (continuous_abs.continuousOn.rpow_const
      (fun v hv => Or.inl (hpos v hv).ne')).const_mul (k^f)
  have hCmp := intervalIntegral.integral_mono_on (μ := volume) hab
    (hleft.intervalIntegrable_of_Icc hab) (hright.intervalIntegrable_of_Icc hab)
    (fun v hv => calc
      |v|^e*(s v)^f ≤ |v|^e*(k*|v|^(1/beta))^f :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos
            (mul_pos hk (Real.rpow_pos_of_pos (hpos v hv) _)) (hs v hv) hf) (by positivity)
      _ = k^f*|v|^(rho-1) := by
        rw [Real.mul_rpow hk.le (by positivity), ← Real.rpow_mul (abs_nonneg v)]
        rw [← mul_assoc, mul_comm (|v|^e) (k^f), mul_assoc, ← Real.rpow_add (hpos v hv)]
        have hexp : e+1/beta*f = rho-1 := by
          dsimp [rho]
          ring
        rw [hexp])
  rw [intervalIntegral.integral_const_mul, rm61omega_integralPower hab hb hExponent] at hCmp
  have hPower := Real.rpow_le_rpow (abs_nonneg a) hWidth hExponent.le
  rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hU.le] at hPower
  calc
    _ ≤ k^f*((|a|^rho-|b|^rho)/rho) := hCmp
    _ ≤ k^f*(K^rho*U^(beta*rho)/rho) :=
      mul_le_mul_of_nonneg_left
        ((div_le_div_iff_of_pos_right hExponent).mpr
          ((sub_le_self _ (Real.rpow_nonneg (abs_nonneg b) rho)).trans hPower))
        (by positivity)
    _ = _ := by dsimp [rho]; ring

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.6, (E2)).
The Region I incoming scalar trace bound gives the full outgoing
boundary flux estimate on the matching curve. Its coefficient is
independent of epsilon, the cone, and the energy bootstrap coefficients. -/
theorem rr64c1_matchingCurveIncomingFlux {n : ℕ} (hn : 4 ≤ n)
    {eta a b c eps C : ℝ} {Q : ℝ → ℝ}
    (hEta : 0 < eta) (hEta1 : eta ≤ 1)
    (hc : c^2 = 1-1/(2*(n : ℝ)))
    (hab : a ≤ b) (hb : b < 0) (ha : -1 ≤ a)
    (hQc : ContinuousOn Q (Icc a b))
    (hQ : ∀ x ∈ Icc a b,
      |Q x| ≤ C*eps*|x|^(1+(c^2+1)/2-c^2*(c^2+1)-4*(eta/(40*(n : ℝ))))) :
    (∫ x in a..b, |x|^(c^2)*(Q x)^2) ≤
      C^2*eps^2*|a|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-4*(eta/(40*(n : ℝ)))) := by
  let theta := eta/(40*(n : ℝ))
  let delta := 1+(c^2+1)/2-c^2*(c^2+1)-4*theta
  let rho := 4-2*(c^2)^2-8*theta
  let d := (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-4*theta
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have htheta : theta ≤ 1/160 :=
    (div_le_iff₀ (by positivity : 0 < 40*(n : ℝ))).mpr (by linarith)
  have hc1 : c^2 ≤ 1 := by rw [hc]; linarith [show 0 ≤ 1/(2*(n : ℝ)) by positivity]
  have hc4 : (c^2)^2 ≤ 1 := by
    simpa using (pow_le_pow_left₀ (sq_nonneg c) hc1 2)
  have hd : d ≤ 5/16 := by
    have hD : (5*(n : ℝ)-1)/(4*(n : ℝ)^2) ≤ 5/16 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
        (sub_nonneg.mpr hnR)]
    dsimp [d,theta]
    linarith only [hD,show 0 ≤ eta/(40*(n : ℝ)) by positivity]
  have hrho : 1 ≤ rho := by dsimp [rho]; linarith only [hc4,htheta]
  have hrhoPos : 0 < rho := by linarith
  have hpos : ∀ x ∈ Icc a b, 0 < |x| :=
    fun x hx => abs_pos.mpr (hx.2.trans_lt hb).ne
  have hleft : ContinuousOn (fun x : ℝ => |x|^(c^2)*(Q x)^2) (Icc a b) :=
    (continuous_abs.continuousOn.rpow_const (fun x hx => Or.inl (hpos x hx).ne')).mul
      (hQc.pow 2)
  have hright : ContinuousOn (fun x : ℝ => (C^2*eps^2)*|x|^(rho-1)) (Icc a b) :=
    (continuous_abs.continuousOn.rpow_const
      (fun x hx => Or.inl (hpos x hx).ne')).const_mul _
  have hCmp := intervalIntegral.integral_mono_on (μ := volume) hab
    (hleft.intervalIntegrable_of_Icc hab) (hright.intervalIntegrable_of_Icc hab)
    (fun x hx => calc
      |x|^(c^2)*(Q x)^2 = |x|^(c^2)*|Q x|^2 := by rw [sq_abs]
      _ ≤ |x|^(c^2)*(C*eps*|x|^delta)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hQ x hx) 2)
          (by positivity)
      _ = (C^2*eps^2)*|x|^(rho-1) := by
        rw [mul_pow,mul_pow, ← Real.rpow_mul_natCast (abs_nonneg x)]
        push_cast
        calc
          _ = (C^2*eps^2)* (|x|^(c^2)*|x|^(delta*2)) := by ring
          _ = _ := by
            rw [← Real.rpow_add (hpos x hx)]
            congr 1
            dsimp [rho,delta]
            ring)
  rw [intervalIntegral.integral_const_mul, rm61omega_integralPower hab hb hrhoPos] at hCmp
  have haPos := hpos a (left_mem_Icc.mpr hab)
  have ha1 : |a| ≤ 1 := by rw [abs_of_neg (hab.trans_lt hb)]; linarith
  have hpow := Real.rpow_le_rpow_of_exponent_ge haPos ha1 (show d ≤ rho by linarith)
  have hNumerator : |a|^rho-|b|^rho ≤ |a|^d*rho := by
    calc
      _ ≤ |a|^rho := sub_le_self _ (by positivity)
      _ ≤ |a|^d := hpow
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hrho
  exact hCmp.trans (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ hrhoPos).mpr hNumerator) (by positivity))

end CriticalCollapse.RrChainE
