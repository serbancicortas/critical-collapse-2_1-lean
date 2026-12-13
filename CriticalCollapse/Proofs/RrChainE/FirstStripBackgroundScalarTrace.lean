module

public import CriticalCollapse.Proofs.RrChainE.FirstStripAbsoluteScalarTrace
public import CriticalCollapse.Proofs.RrChainE.FirstStripMatchingPartials
public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangle

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set B0 Elem NCData

/-- Graph node RR-64-C1 (RR-63D-64C1 §§1.5 and 2.6).
The absolute perturbed outgoing scalar trace follows on the entire closed
matching curve from the Region I difference and the background scalar trace.
The geometric comparison constant is fixed before the data and epsilon. -/
theorem rr64c1_backgroundToPerturbedScalarTrace {n : ℕ} (hn : 4 ≤ n)
    {Λ eta C Cbg : ℝ} (hΛ : Λ < 0) (heta : 0 < eta) (heta₁ : eta ≤ 1) (hC : 0 ≤ C) :
    let c := b0c n
    let a := c^2
    let theta := eta/(40*(n : ℝ))
    let d := 1+(a+1)/2-a*(a+1)
    ∃ U ∈ Ioc (0 : ℝ) 1, ∃ Cphi : ℝ,
    ∀ {uIn eps : ℝ}, uIn ∈ Ico (-U) 0 →
      0 < eps → eps ≤ 1/16 → eps < eps1 uIn →
      let v := vCurveEps c Λ eps
      let I := regionIEps uIn (uEps eps) c Λ eps
      let T := {p : ℝ × ℝ | p.1 ∈ Icc uIn (uEps eps) ∧
        v p.1 ≤ p.2 ∧ p.2 ≤ v (uEps eps)}
      ∀ {phi phiE : ℝ × ℝ → ℝ},
        DifferentiableOn ℝ phi (I ∪ T) → DifferentiableOn ℝ phiE (I ∪ T) →
        ∀ x ∈ Icc uIn (uEps eps),
          let p := (x,v x)
          |partialV I phi p| ≤ Cbg*|v x|^(-1/2 : ℝ)*|x|^(-1/2 : ℝ) →
          |partialV I (RiEps.scalarDifference phi phiE eps) p| ≤
            C*eps*(|x|^(a+1)*|v x|^(-a)*|x/v x|^theta+|x|^(d-4*theta)) →
          |partialV I phiE p| ≤ Cphi*|v x|^(-1/2 : ℝ)*|x|^(-1/2 : ℝ) := by
  intro c a theta d
  obtain ⟨U,hU,H⟩ := rr64c1_matchingPartials hn hΛ
  obtain ⟨K,hK,_,_,hWidth⟩ := rr64c1_prescribedCurveWidth hn hΛ
  let k := K^(2*(n : ℝ))
  refine ⟨min U 1,⟨lt_min hU zero_lt_one,min_le_right _ _⟩,
    Cbg+C*(k^(-(a-1/2+theta))+1),?_⟩
  intro uIn eps hu he he₁ heRange v I T phi phiE hf hfE x hx p hBg hDiff
  have hu' : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  obtain ⟨hI,hMatching⟩ := H hu' he he₁ heRange
  have hp : p ∈ I := (hMatching phi hf x hx).1
  have hx₀ := hx.2.trans_lt (uEps_neg he)
  have hxLo : -1 ≤ x := (neg_le_neg (min_le_right U 1)).trans (hu.1.trans hx.1)
  have hx₁ : |x| ≤ 1 := by rw [abs_of_neg hx₀]; linarith only [hxLo]
  have hcE : cEps c eps ≠ 0 :=
    mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  have hv₀ : v x < 0 := vCurveEps_neg c Λ eps x hΛ hcE hx₀
  have hv₁ : |v x| ≤ 1 := by
    rw [abs_of_neg hv₀]
    simpa only [neg_neg] using neg_le_neg (hxLo.trans hp.2.2.1)
  have hn₀ : (0 : ℝ) < n := by positivity
  have ha : a = (2*(n : ℝ)-1)/(2*(n : ℝ)) := by
    change (b0c n)^2 = _
    rw [b0Par_c_sq n hn]
    field_simp
  have hPower := (hWidth (c := c) ha he he₁ ⟨hxLo,hx.2⟩).1
  change K*|x|^((a+2)/(2*(n:ℝ))) ≤ |v x|^(1/(2*(n:ℝ))) at hPower
  have hLower := Real.rpow_le_rpow (by positivity) hPower (show 0 ≤ 2*(n : ℝ) by positivity)
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg x), ← Real.rpow_mul (abs_nonneg (v x)),
    div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity), Real.rpow_one] at hLower
  have hfI : DifferentiableWithinAt ℝ phi I p := (hf p (Or.inl hp)).mono subset_union_left
  have hfEI : DifferentiableWithinAt ℝ phiE I p := (hfE p (Or.inl hp)).mono subset_union_left
  unfold RiEps.scalarDifference at hDiff
  rw [DoubleNull.partialV_sub (hI p hp) hfEI (hfI.const_mul _),
    GT03.partialV_const_mul _ (hI p hp) hfI, abs_div] at hDiff
  exact rr64c1_absoluteScalarTrace hn ha heta heta₁ (Real.rpow_pos_of_pos hK _) hC
    (abs_pos.mpr hx₀.ne) hx₁ (abs_pos.mpr hv₀.ne) hv₁ hLower he.le (by linarith) hBg hDiff

end CriticalCollapse.RrChainE
