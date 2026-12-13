module

public import CriticalCollapse.Proofs.CondO2_M2.Average
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.O2Chain.GeometricWeights

@[expose] public section

namespace CriticalCollapse.Cond.O2M2

open Set Elem

/-- The quotient of the endpoint powers contributes exactly the chart loss
and the matching-curve coefficient. The two positive integrals supply the
remaining logarithmic factor. -/
theorem sourceRatio_of_matchingPower {a y K c d ε W We : ℝ}
    (ha : 0 < a) (hK : 0 < K) (hd : d ^ 2 = (1 - ε) ^ 2 * c ^ 2)
    (hcurve : y = K * a ^ (d ^ 2 + 2)) (hW : 0 < W) (hWe : 0 < We) :
    let k := c ^ 2 * (d ^ 2 + 2)
    let ke := d ^ 2 * (d ^ 2 + 2)
    let L := ε * (2 - ε) * c ^ 2 * Real.log (1 / y)
    let ρ := Real.log (We / W) + (d ^ 2 - c ^ 2) * Real.log K
    a ^ (-ke) * We = (a ^ (-k) * W) * Real.exp (-L + ρ) := by
  intro k ke L ρ
  have hδ : ε * (2 - ε) * c ^ 2 = c ^ 2 - d ^ 2 := by rw [hd]; ring
  have hpower : a ^ (-ke) = a ^ (-k) * Real.exp (-L + (d ^ 2 - c ^ 2) * Real.log K) := by
    rw [show -ke = -k + (k - ke) by ring, Real.rpow_add ha]
    congr 1
    rw [Real.rpow_def_of_pos ha, Real.exp_eq_exp]
    dsimp only [k, ke, L]
    rw [hδ, hcurve, one_div, Real.log_inv,
      Real.log_mul hK.ne' (Real.rpow_pos_of_pos ha _).ne', Real.log_rpow ha]
    ring
  have hexp : Real.exp (-L + ρ) =
      Real.exp (-L + (d ^ 2 - c ^ 2) * Real.log K) * (We / W) := by
    rw [show -L + ρ = (-L + (d ^ 2 - c ^ 2) * Real.log K) + Real.log (We / W) by
      dsimp only [ρ]
      ring, Real.exp_add, Real.exp_log (div_pos hWe hW)]
  rw [hpower, hexp]
  field_simp [hW.ne']

/-- The cancellation identity on the closed incoming segment, including
the endpoint at which both source integrals vanish. -/
theorem cancellationIdentity {x xe L ρ : ℝ}
    (hx : 0 ≤ x) (hxe : xe = x * Real.exp (-L + ρ)) :
    L + Real.log ((1 + xe) / (1 + x)) =
      ρ + Real.log ((x + Real.exp (L - ρ)) / (1 + x)) := by
  have hxe0 : 0 ≤ xe := hxe.symm ▸ mul_nonneg hx (Real.exp_pos _).le
  have hxp : 0 < 1 + x := by linarith
  have hxep : 0 < 1 + xe := by linarith
  have heq : (x + Real.exp (L - ρ)) / (1 + x) =
      Real.exp (L - ρ) * ((1 + xe) / (1 + x)) := by
    rw [hxe, ← mul_div_assoc]
    congr 1
    have hprod : Real.exp (L - ρ) * Real.exp (-L + ρ) = 1 := by
      rw [← Real.exp_add, show L - ρ + (-L + ρ) = 0 by ring, Real.exp_zero]
    linear_combination -x * hprod
  rw [heq, Real.log_mul (Real.exp_pos _).ne' (div_pos hxep hxp).ne', Real.log_exp]
  ring

/-- Subtracting the matching slope difference leaves the chart index,
the integrated radius residual, and the cancelled logarithmic term. -/
theorem restartedLog_sub_matching {δ index L s se sc sce H He x xe A B C : ℝ}
    (hx : 0 ≤ x) (hxe : 0 ≤ xe)
    (hchart : δ = index + L + (Real.log se - Real.log s))
    (hs : Real.log s = Real.log sc + H + Real.log (1 + x))
    (hse : Real.log se = Real.log sce + He + Real.log (1 + xe))
    (hindex : |index| ≤ A) (hres : |He - H| ≤ B)
    (hbrace : |L + Real.log ((1 + xe) / (1 + x))| ≤ C) :
    |δ - (Real.log sce - Real.log sc)| ≤ A + B + C := by
  have hEq : δ - (Real.log sce - Real.log sc) =
      index + (He - H) + (L + Real.log ((1 + xe) / (1 + x))) := by
    rw [hchart, hs, hse, Real.log_div (by linarith : 1 + xe ≠ 0) (by linarith : 1 + x ≠ 0)]
    ring
  rw [hEq]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hindex hres)) hbrace)

/-- The observation bound with the two logarithmic scales kept explicit. -/
theorem restartedLog_endpointBound {δ δC a t A B ε : ℝ}
    (hrestart : |δ - δC| ≤ A * ε * ell t)
    (hmatch : |δC| ≤ B * ε * ell a) :
    |δ| ≤ A * ε * ell t + B * ε * ell a := by
  calc
    |δ| = |(δ - δC) + δC| := by rw [sub_add_cancel]
    _ ≤ |δ - δC| + |δC| := abs_add_le _ _
    _ ≤ _ := add_le_add hrestart hmatch

/-- Any uniform observation-scale logarithmic estimate supplies the same
estimate for the endpoint term, up to the already bounded transport error. -/
theorem matchingLog_bound_of_restartedLog {δ δC t A C ε : ℝ}
    (hrestart : |δ - δC| ≤ A * ε * ell t)
    (hobs : |δ| ≤ C * ε * ell t) :
    |δC| ≤ (A + C) * ε * ell t := by
  calc
    |δC| = |δ - (δ - δC)| := by rw [sub_sub_cancel]
    _ ≤ |δ| + |δ - δC| := abs_sub _ _
    _ ≤ C * ε * ell t + A * ε * ell t := add_le_add hobs hrestart
    _ = _ := by ring

/-- The matching-curve envelope gives the required observation-scale bound
where the matching scale is bounded below by a fixed power of the observation scale. -/
theorem restartedLog_bound_of_powerSeparation {δ δC a t A B ε P : ℝ}
    (ht : 0 < t) (hP : 1 ≤ P) (hsep : t ^ P ≤ a)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hrestart : |δ - δC| ≤ A * ε * ell t)
    (hmatch : |δC| ≤ B * ε * ell a) :
    |δ| ≤ (A + B * P) * ε * ell t := by
  have hlog : ell (t ^ P) ≤ P * ell t := by
    unfold ell
    rw [one_div, Real.log_inv, Real.log_rpow ht, one_div, Real.log_inv]
    linarith only [hP]
  have hmatch' := mul_le_mul_of_nonneg_left
    ((ell_antitone (Real.rpow_pos_of_pos ht P) hsep).trans hlog) (mul_nonneg hB hε)
  calc
    |δ| ≤ A * ε * ell t + B * ε * ell a := restartedLog_endpointBound hrestart hmatch
    _ ≤ A * ε * ell t + B * ε * (P * ell t) := add_le_add le_rfl hmatch'
    _ = _ := by ring

/-- In the region `X ≤ Y`, strip geometry transfers the available matching
envelope to the observation scale. Here `a = |uCurve v|`, `t = |u|`, `y = |v|`. -/
theorem restartedLog_bound_of_X_le_Y {δ δC a t y q A B ε : ℝ}
    (ht : 0 < t) (hy : 0 < y) (hq : 0 < q) (hya : y ≤ a)
    (hXY : t ^ (q + 2) ≤ y ^ q) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hrestart : |δ - δC| ≤ A * ε * ell t)
    (hmatch : |δC| ≤ B * ε * ell a) :
    |δ| ≤ (A + B * ((q + 2) / q)) * ε * ell t := by
  have hP : 1 ≤ (q + 2) / q := (le_div_iff₀ hq).mpr (by linarith)
  have hsep : t ^ ((q + 2) / q) ≤ y := by
    apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg ht.le _) hy.le hq).mp
    rwa [← Real.rpow_mul ht.le, div_mul_cancel₀ (q + 2) hq.ne']
  exact restartedLog_bound_of_powerSeparation ht hP (hsep.trans hya) hB hε hrestart hmatch

theorem terminalMatching_logScale {ε : ℝ} (hε : 0 < ε) :
    ε * ell |uEps ε| = ε + Real.log 2 := by
  rw [ell, one_div, Real.log_inv, abs_uEps, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  field_simp

/-- Any fixed multiplier of the incoming-cone log scale fits strictly inside
the terminal matching budget for all sufficiently small positive perturbations. -/
theorem terminalMatching_budget {B N uIn : ℝ} (hB : 0 < B) :
    ∃ E > 0, ∀ ε ∈ Ioo 0 E, N * ell |uIn| < B / 2 * ell |uEps ε| := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := max 1 (N * ell |uIn|)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B * Real.log 2 / (2 * K), by positivity, ?_⟩
  intro ε hε
  have hsmall : ε * (2 * K) < B * Real.log 2 :=
    (lt_div_iff₀ (by positivity : 0 < 2 * K)).mp hε.2
  apply (mul_lt_mul_iff_right₀ hε.1).mp
  have hKN := mul_le_mul_of_nonneg_right (le_max_right 1 (N * ell |uIn|)) hε.1.le
  have hscale := congrArg (fun z : ℝ => B / 2 * z) (terminalMatching_logScale hε.1)
  nlinarith only [hsmall, hKN, hscale, mul_pos hB hε.1]

/-- The two scalar logarithmic envelopes alone do not improve the
bootstrap coefficient. The endpoint scale is the actual terminal incoming
scale, and both cutoffs can be arbitrarily small. -/
theorem matchingLogEnvelope_no_uniform_improvement {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) :
    ∃ M > 0, ∀ U > 0, ∀ E > 0, ∃ t ε δ : ℝ,
      -t ∈ Ico (-U) 0 ∧ t ≤ 1 ∧ ε ∈ Ioo 0 (min E (eps1 (-t))) ∧
      0 < |uEps ε| ∧ |uEps ε| ≤ t ∧
      |δ| ≤ B * ε * ell |uEps ε| ∧ |δ| ≤ M * ε * ell t ∧
      C * ε * ell t < |δ| ∧ |uEps ε| < t ^ (4 : ℝ) := by
  let M := C + 1
  have hM : 0 < M := by dsimp only [M]; linarith
  refine ⟨M, hM, ?_⟩
  intro U hU E hE
  let t := min U (1 / 2)
  have ht : 0 < t := lt_min hU (by norm_num)
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hcone : -t ∈ Ico (-U) 0 := ⟨neg_le_neg (min_le_left _ _), neg_neg_of_pos ht⟩
  have hcone1 : -1 < -t := neg_lt_neg ht1
  have hlogb : 0 < Real.logb 2 (1 / |-t|) := by
    rw [abs_neg, abs_of_pos ht]
    exact Real.logb_pos (by norm_num) ((one_lt_div ht).2 (by simpa using ht1))
  have heps1 : 0 < eps1 (-t) := one_div_pos.mpr hlogb
  have hell : 0 < ell t := zero_lt_one.trans_le (one_le_ell ht ht1.le)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε := min (E / 2) (min (eps1 (-t) / 8) (B * Real.log 2 / (M * ell t)))
  have he : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have heE : ε < E := (min_le_left _ _).trans_lt (by linarith)
  have he8 : ε ≤ eps1 (-t) / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have he1 : ε < eps1 (-t) := he8.trans_lt (by linarith)
  have heM : ε * (M * ell t) ≤ B * Real.log 2 := (le_div_iff₀ (mul_pos hM hell)).mp
    ((min_le_right (E / 2) _).trans (min_le_right (eps1 (-t) / 8) _))
  have hu := ((bn01_between_iff hcone.2 hcone1 he).2 he1).1
  have hu0 := uEps_neg he
  have hAbs : |uEps ε| ≤ t := by rw [abs_of_neg hu0]; linarith
  have he4 : 0 < 4 * ε := by positivity
  have hu4 := ((bn01_between_iff hcone.2 hcone1 he4).2 (by linarith only [he8, heps1]))
  have hAbs4 : |uEps (4 * ε)| < t := by rw [abs_of_neg hu4.2]; linarith only [hu4.1]
  have hScale : |uEps (4 * ε)| ^ (4 : ℝ) = |uEps ε| := by
    rw [abs_uEps, abs_uEps, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    field_simp
  have hsaturated : |uEps ε| < t ^ (4 : ℝ) :=
    hScale ▸ Real.rpow_lt_rpow (abs_nonneg _) hAbs4 (by norm_num)
  have heLog := terminalMatching_logScale he
  let δ := M * ε * ell t
  have hδ : 0 < δ := mul_pos (mul_pos hM he) hell
  refine ⟨t, ε, δ, hcone, ht1.le, ⟨he, lt_min heE he1⟩, abs_pos.mpr hu0.ne,
    hAbs, ?_, by rw [abs_of_pos hδ], ?_, hsaturated⟩
  · rw [abs_of_pos hδ, mul_assoc B, heLog]
    dsimp only [δ]
    nlinarith only [heM, mul_pos hB he]
  · rw [abs_of_pos hδ]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by dsimp only [M]; linarith) he) hell

end CriticalCollapse.Cond.O2M2
