module

public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-B1, RR64B-CLOSE sections 3.1 and 4.2: the outgoing scalar weight is
uniformly bounded on the closed real-parameter first strip. The precise
curve coefficient k^(1-a) cancels the apparently unbounded real exponent
m-1; no integer-index theorem or upper bound for m is assumed. -/
theorem realFirstStrip_scalarWeight
    {a k uIn uE : ℝ} (ha : 3/4 ≤ a) (ha1 : a < 1)
    (hk : 0 < k) (huIn : -1 ≤ uIn) (huE : uE < 0)
    {q : ℝ × ℝ}
    (hq : q ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
      -(k^(1-a)*|z.1|^(2-a*(a+1))) ≤ z.2 ∧
        z.2 ≤ -(k^(1-a)*|uE|^(2-a*(a+1)))}) :
    |q.2|^(1/(2*(1-a))-1)*|q.1|^(-(1/2):ℝ) ≤ max 1 k := by
  let m := 1/(2*(1-a))
  let β := 2-a*(a+1)
  have hd : 0 < 2*(1-a) := by linarith
  have hdn : 1-a ≠ 0 := (sub_pos.mpr ha1).ne'
  have hm : 0 ≤ m-1 := by
    have hh : 1 ≤ m := (le_div_iff₀ hd).mpr (by linarith)
    linarith
  have he : (1-a)*(m-1) = a-1/2 := by dsimp [m]; field_simp [hdn]; ring
  have hex : 0 ≤ β*(m-1)-1/2 := by
    have heq : β*(m-1)-1/2 = a^2+(3/2)*a-3/2 := by
      dsimp [β,m]
      field_simp [hdn]
      ring
    rw [heq]
    have hh := mul_nonneg (show 0 ≤ a-3/4 by linarith)
      (show 0 ≤ a+9/4 by linarith)
    nlinarith only [hh]
  have hu0 : q.1 < 0 := hq.2.1.trans_lt huE
  have hx : 0 < |q.1| := abs_pos.mpr hu0.ne
  have hx1 : |q.1| ≤ 1 := by rw [abs_of_neg hu0]; linarith [hq.1]
  have hK : 0 < k^(1-a) := Real.rpow_pos_of_pos hk _
  have hv0 : q.2 < 0 := hq.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) _)))
  have hv : |q.2| ≤ k^(1-a)*|q.1|^β := by
    rw [abs_of_neg hv0]
    linarith [hq.2.2.1]
  have hh := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) hv hm)
    (Real.rpow_nonneg (abs_nonneg q.1) (-(1/2):ℝ))
  have hformula : (k^(1-a)*|q.1|^β)^(m-1)*|q.1|^(-(1/2):ℝ) =
      k^(a-1/2)*|q.1|^(β*(m-1)-1/2) := by
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hk.le,← Real.rpow_mul (abs_nonneg q.1),he,
      mul_assoc,← Real.rpow_add hx]
    congr 2
  rw [hformula] at hh
  have hkpow : k^(a-1/2) ≤ max 1 k := by
    by_cases hsmall : k ≤ 1
    · exact (Real.rpow_le_one hk.le hsmall (by linarith)).trans (le_max_left _ _)
    · exact (Real.rpow_le_self_of_one_le (le_of_not_ge hsmall)
        (by linarith : a-1/2 ≤ 1)).trans (le_max_right _ _)
  have hxpow := Real.rpow_le_one hx.le hx1 hex
  have hb := mul_le_mul hkpow hxpow (Real.rpow_nonneg hx.le _)
    (show 0 ≤ max 1 k by positivity)
  exact hh.trans (by simpa only [mul_one] using hb)

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE section 3.1 (T1): the physical matching-curve coefficient
itself is bounded independently of epsilon on the real-parameter range.
This also controls its fractional powers in the scalar transport weights. -/
theorem firstStrip_curveCoefficient_uniform {c Λ eps : ℝ}
    (hΛ : Λ < 0) (ha : 3/4 ≤ (cEps c eps)^2) :
    0 < curveCoeffEps c Λ eps ∧ curveCoeffEps c Λ eps ≤ max 1 (|Λ|^2) := by
  have ha0 : 0 < (cEps c eps)^2 := by linarith
  have hpos : 0 < curveCoeffEps c Λ eps := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hp0 : 0 ≤ 1/(cEps c eps)^2 := by positivity
  have hp2 : 1/(cEps c eps)^2 ≤ 2 := (div_le_iff₀ ha0).mpr (by linarith)
  have hLam : |Λ|^(1/(cEps c eps)^2) ≤ max 1 (|Λ|^2) := by
    by_cases hsmall : |Λ| ≤ 1
    · exact (Real.rpow_le_one (abs_nonneg _) hsmall hp0).trans (le_max_left _ _)
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hsmall) hp2
      rw [Real.rpow_two] at hh
      exact hh.trans (le_max_right _ _)
  have hz : zEps c eps ≤ 0 := by
    unfold zEps
    have hh : 0 ≤ 1/(2*(cEps c eps)^2) := by positivity
    linarith
  have hfour : (4:ℝ)^(zEps c eps) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hz
  refine ⟨hpos,?_⟩
  exact (mul_le_mul_of_nonneg_right hfour
    (Real.rpow_nonneg (abs_nonneg Λ) _)).trans (by simpa only [one_mul] using hLam)

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-B1 (B1-phi), RR64B-CLOSE section 4.2: the actual source outgoing
scalar weight has a Lambda-only bound on the literal power-chart image,
uniformly in epsilon, both cone endpoints and the real index n_epsilon. -/
theorem firstStripPower_scalarWeight_uniform {c Λ eps uIn uE : ℝ}
    (hΛ : Λ < 0) (ha : 3/4 ≤ (cEps c eps)^2) (ha1 : (cEps c eps)^2 < 1)
    (huIn : -1 ≤ uIn) (huE : uE < 0) {q : ℝ × ℝ}
    (hq : q ∈ (fun z : ℝ × ℝ => (z.1,negativePowerChart (1-(cEps c eps)^2) z.2)) ''
      {z : ℝ × ℝ | z ∈ regionIIEps uIn uE c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps uE}) :
    |q.2|^(1/(2*(1-(cEps c eps)^2))-1)*|q.1|^(-(1/2):ℝ) ≤ max 1 (|Λ|^2) := by
  have hc : cEps c eps ≠ 0 := by intro hh; simp only [hh,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow] at ha; norm_num at ha
  rw [firstStripPower_eq_realFirstStrip hΛ hc ha1 huE] at hq
  obtain ⟨hk,hkb⟩ := firstStrip_curveCoefficient_uniform hΛ ha
  have hh := realFirstStrip_scalarWeight ha ha1 hk huIn huE hq
  exact hh.trans (max_le (le_max_left _ _) hkb)

end CriticalCollapse.EpsChainB
