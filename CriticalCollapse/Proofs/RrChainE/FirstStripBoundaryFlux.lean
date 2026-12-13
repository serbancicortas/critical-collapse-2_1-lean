module

public import CriticalCollapse.Proofs.RrChainE.FirstStripCurveIntegrals

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.6, (E1)).
Integrate the first-order matching-curve flux with the actual
outgoing power scale. The coefficient is chosen before the cone,
the endpoint, and epsilon. The local trace estimate uses the common
physical outgoing coordinate in the matched-chart difference. -/
theorem rr64c1_matchingCurveOutgoingFlux {n : ℕ} (hn : 4 ≤ n)
    {c eta K k C : ℝ} (hc : c^2 = 1-1/(2*(n : ℝ)))
    (hEta : 0 < eta) (hEta1 : eta ≤ 1) (hK : 0 < K) (hk : 0 < k) :
    let theta := eta/(40*(n : ℝ))
    let beta := (c^2+2)*(1-c^2)
    ∃ B ≥ 0, ∀ {a b U eps : ℝ} {s P : ℝ → ℝ},
      a ≤ b → b < 0 → 0 < U → U ≤ 1 →
      |a| ≤ K*U^beta →
      ContinuousOn s (Icc a b) → ContinuousOn P (Icc a b) →
      (∀ v ∈ Icc a b, k*|v|^(1/beta) ≤ s v) →
      (∀ v ∈ Icc a b, |P v| ≤ C*eps*|v|^((n : ℝ)-1)*(s v)^(-1/2-theta)) →
      (∫ v in a..b, (P v)^2) ≤ B*eps^2*U^((c^2)^2+2*c^2-1-4*theta) := by
  intro theta beta
  let e := 2*(n : ℝ)-2
  let f := -1-2*theta
  let rho := e+f/beta+1
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hInv : 0 < 1/(2*(n : ℝ)) := by positivity
  have hBeta : 0 < beta := by
    dsimp [beta]
    exact mul_pos (by positivity) (by rw [hc]; linarith)
  have htheta : 0 ≤ theta := by dsimp [theta]; positivity
  have hthetaUpper : theta ≤ 1/160 :=
    (div_le_iff₀ (by positivity : 0 < 40*(n : ℝ))).mpr (by linarith)
  have hcLo : 7/8 ≤ c^2 := by
    rw [hc]
    have h := (div_le_iff₀ (by positivity : 0 < 2*(n : ℝ))).2
      (show (1 : ℝ) ≤ (1/8)*(2*(n : ℝ)) by linarith)
    linarith
  have hScale : 2*(n : ℝ)*(1-c^2) = 1 := by rw [hc]; field_simp; ring
  have hPower : beta*rho = (c^2)^2+2*c^2-1-2*theta := by
    dsimp only [rho]
    rw [mul_add, mul_add, mul_div_cancel₀ _ hBeta.ne', mul_one]
    dsimp only [beta,e,f]
    linear_combination (c^2+2)*hScale
  have hRho : 0 < rho := by
    by_contra! h
    have hprod := mul_nonpos_of_nonneg_of_nonpos hBeta.le h
    rw [hPower] at hprod
    nlinarith only [hprod,hcLo,hthetaUpper, sq_nonneg (c^2)]
  refine ⟨C^2*(k^f*K^rho/rho),by positivity,?_⟩
  intro a b U eps s P hab hb hU hU1 hWidth hsC hPC hs hP
  have hAbs : ∀ v ∈ Icc a b, 0 < |v| :=
    fun v hv => abs_pos.mpr (hv.2.trans_lt hb).ne
  have hS : ∀ v ∈ Icc a b, 0 < s v :=
    fun v hv => (mul_pos hk (Real.rpow_pos_of_pos (hAbs v hv) _)).trans_le (hs v hv)
  have hmajor : ContinuousOn (fun v : ℝ => C^2*eps^2*(|v|^e*(s v)^f)) (Icc a b) :=
    ((continuous_abs.continuousOn.rpow_const (fun v hv => Or.inl (hAbs v hv).ne')).mul
      (hsC.rpow_const (fun v hv => Or.inl (hS v hv).ne'))).const_mul _
  have hCmp := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hPC.pow 2).intervalIntegrable_of_Icc hab) (hmajor.intervalIntegrable_of_Icc hab)
    (fun v hv => calc
      (P v)^2 = |P v|^2 := (sq_abs (P v)).symm
      _ ≤ (C*eps*|v|^((n : ℝ)-1)*(s v)^(-1/2-theta))^2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hP v hv) 2
      _ = _ := by
        simp only [mul_pow, ← Real.rpow_mul_natCast (abs_nonneg v),
          ← Real.rpow_mul_natCast (hS v hv).le, Nat.cast_ofNat]
        rw [show ((n : ℝ)-1)*2 = e by dsimp [e]; ring,
          show (-1/2-theta)*2 = f by dsimp [f]; ring]
        ring)
  rw [intervalIntegral.integral_const_mul] at hCmp
  have hKernel := rr64c1_matchingCurveIntegral hab hb hU hK hk
    (show f ≤ 0 by dsimp [f]; linarith) hRho hWidth hs hsC
  change _ ≤ k^f*K^rho/rho*U^(beta*rho) at hKernel
  have hExp : (c^2)^2+2*c^2-1-4*theta ≤ beta*rho := by rw [hPower]; linarith
  have hMono := Real.rpow_le_rpow_of_exponent_ge hU hU1 hExp
  calc
    _ ≤ C^2*eps^2*(∫ v in a..b, |v|^e*(s v)^f) := hCmp
    _ ≤ C^2*eps^2*(k^f*K^rho/rho*U^(beta*rho)) :=
      mul_le_mul_of_nonneg_left hKernel (by positivity)
    _ ≤ C^2*eps^2*(k^f*K^rho/rho*U^((c^2)^2+2*c^2-1-4*theta)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMono (by positivity)) (by positivity)
    _ = _ := by ring

end CriticalCollapse.RrChainE
