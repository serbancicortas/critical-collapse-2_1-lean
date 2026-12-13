module

public import CriticalCollapse.Proofs.RrChainE.SharpnessPerturbedScale
public import CriticalCollapse.Proofs.RrChainE.SharpnessPrintedWeights
public import CriticalCollapse.Proofs.RrChainE.FirstStripExponentMargins

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Filter Elem NCData Rrx294 RrChainC
open scoped Topology

/-- RR-F1-FA (RR-F1-DOWNSTREAM §3.3): at the actual test point the
three literal outgoing weights satisfy the remainder estimates in
the perturbed exponent. The point lies strictly between the incoming
endpoints, on the terminal ray of the closed strip. -/
theorem rrF1FA_terminalScale {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B ≥ (1 : ℝ), ∀ c uIn delta : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → -1 < uIn → uIn < 0 → 0 < delta →
      ∀ᶠ eps : ℝ in 𝓝[>] 0, eps < eps1 uIn →
        let U := min |uIn| ((delta*eps)^((c^2+1)⁻¹))
        let a := (cEps c eps)^2
        let m := firstStripIndex c eps
        let v := epsilonSeam c Λ eps
        let V := |firstStripPowerV c eps v|
        let W := V^(m-1)*|inverseEpsilonCurve c Λ eps v|^(-(1/2 : ℝ))
        0 < eps ∧ eps ≤ 2*delta ∧ cEps c eps ≠ 0 ∧
        0 < U ∧ uIn < -U ∧ -U < uEps eps ∧
        U^(c^2+1) = delta*eps ∧ U^(a+1) ≤ 2*delta*eps ∧
        (-U,v) ∈ RrChainC.firstStrip c Λ uIn eps ∧
        2 ≤ m ∧ V ≤ 1 ∧
        W ≤ B*eps^2 ∧ V^(2*m-2) ≤ B*eps^2*U^(a+2) ∧ V^(2*m-2) ≤ U^(a+2) ∧
        V^(m-2) ≤ B*eps^2*U^(a+3/2) := by
  obtain ⟨B,hB,H⟩ := rrF1FA_sourceCornerAtScale hn hΛ
  refine ⟨B,hB,?_⟩
  intro c uIn delta hc hu1 hu hd
  have hSmall : 0 < min 1 (2*delta) := lt_min one_pos (by positivity)
  have hE : 0 < 1/(200*(n : ℝ)^2) := by positivity
  have hBcut : 0 < 1/(1+B) := by positivity
  filter_upwards [H c uIn delta hc hu1 hu hd,rrF1FA_testPerturbedPower (c := c) hu hd,
    Ioo_mem_nhdsGT hSmall,Ioo_mem_nhdsGT hE,Ioo_mem_nhdsGT hBcut] with e hcorner hpower he heE heB
  intro hsource U a m v V W
  obtain ⟨hU,hIn,hEnd,_,hMem,hW,_,hRad,hScalar,_⟩ := hcorner hsource
  have he1 : e < 1 := he.2.trans_le (min_le_left _ _)
  have hc0 : c ≠ 0 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    apply sq_pos_iff.mp
    rw [hc]
    exact div_pos (by linarith) (by linarith)
  have hcE : cEps c e ≠ 0 := mul_ne_zero (sub_pos.mpr he1).ne' hc0
  have huE := uEps_neg he.1
  have hv : v < 0 := vCurveEps_neg c Λ e _ hΛ hcE huE
  obtain ⟨hInv, hInvV⟩ := rr64bW_inverseCurve hΛ hcE hv
  have hEq : inverseEpsilonCurve c Λ e v = uEps e :=
    (rr64bW_curveStrictMono hΛ hcE).injOn hInv.le huE.le hInvV
  have hU1 : U ≤ 1 := by
    have hh : |uIn| ≤ 1 := by rw [abs_of_neg hu]; linarith only [hu1]
    exact (min_le_left _ _).trans hh
  have ha : a ≤ c^2 := by
    change ((1-e)*c)^2 ≤ c^2
    rw [mul_pow]
    have hsq : (1-e)^2 ≤ (1 : ℝ)^2 := sq_le_sq.mpr (by
      rw [abs_of_pos (sub_pos.mpr he1),abs_one]; linarith only [he.1])
    simpa only [one_pow,one_mul] using mul_le_mul_of_nonneg_right hsq (sq_nonneg c)
  have hm0 : 0 < m := by
    change 0 < 1/(2*(1-a))
    have hs := (RrChainA.rrP_sourceParameterBounds hn hc).2
    have h1a : a < 1 := ha.trans_lt hs
    exact one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr h1a))
  have hm2 : 2 ≤ m := by
    have h := (rr64b_realExponentMargins hn hc he.1.le heE.2.le).1
    change 1/2 < m-2-m/(a+2) at h
    have ha0 : 0 ≤ a := sq_nonneg _
    linarith only [h,div_nonneg hm0.le (show 0 ≤ a+2 by linarith)]
  have hRad' : V^(2*m-2) ≤ B*e^2*U^(a+2) :=
    hRad.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [ha] : a+2 ≤ c^2+2))
      (by positivity))
  have hBe : B*e^2 ≤ 1 := by
    have hcut := (lt_div_iff₀ (by positivity : 0 < 1+B)).mp heB.2
    nlinarith only [hcut,he.1,
      mul_nonneg (mul_nonneg (show 0 ≤ B by linarith) he.1.le) (sub_nonneg.mpr he1.le)]
  have hRadAbs : V^(2*m-2) ≤ U^(a+2) := by
    exact hRad'.trans (mul_le_of_le_one_left (Real.rpow_nonneg hU.le _) hBe)
  have hV1 : V ≤ 1 := by
    have hpos : 0 < 2*m-2 := by linarith
    have hRV : V^(2*m-2) ≤ (1 : ℝ)^(2*m-2) := by
      rw [Real.one_rpow]
      exact hRadAbs.trans (Real.rpow_le_one hU.le hU1 (by dsimp [a]; positivity))
    exact (Real.rpow_le_rpow_iff (abs_nonneg _) zero_le_one hpos).mp hRV
  have hScale : U^(c^2+1) = delta*e := by
    have hin : U < |uIn| := by rw [abs_of_neg hu]; linarith only [hIn]
    have hRoot : (delta*e)^((c^2+1)⁻¹) ≤ |uIn| := by
      by_contra hnle
      have heq : U = |uIn| := min_eq_left (le_of_lt (lt_of_not_ge hnle))
      exact hin.ne heq
    dsimp only [U]
    rw [min_eq_right hRoot,Real.rpow_inv_rpow (mul_nonneg hd.le he.1.le) (by positivity)]
  refine ⟨he.1,he.2.le.trans (min_le_right _ _),hcE,hU,hIn,hEnd,hScale,hpower,hMem,hm2,hV1,
    ?_,hRad',hRadAbs,?_⟩
  · dsimp only [W]
    rw [hEq]
    exact hW
  · exact hScalar.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [ha] : a+3/2 ≤ c^2+3/2))
      (by positivity))

end CriticalCollapse.RrChainE
