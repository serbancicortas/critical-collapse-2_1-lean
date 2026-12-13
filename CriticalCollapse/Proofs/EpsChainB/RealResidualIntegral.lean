module

public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set MeasureTheory

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.2, row 3: domination of a nonnegative interval integrand
by a continuous majorant. This form does not assume regularity of the
residual being estimated. -/
theorem nonnegative_intervalIntegral_le {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hg : ContinuousOn g (Icc a b)) (hfg : ∀ t ∈ Icc a b, f t ≤ g t) :
    (∫ t in a..b, f t) ≤ ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  apply MeasureTheory.integral_mono_of_nonneg
  · exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ (fun t ht => hf t (Ioc_subset_Icc_self ht)))
  · exact (hg.intervalIntegrable_of_Icc hab).1
  · exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ (fun t ht => hfg t (Ioc_subset_Icc_self ht)))

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.2, row 3 (arXiv v1 L.1702): the squared-residual model has
the actual curved double-integral bound at real m. Its leading exponent
is exactly the A1 boundary exponent, without an integer-index premise. -/
theorem realFirstStrip_residualModelIntegral
    {n m u uR V K Kmax : ℝ} (hn : 4 ≤ n)
    (hml : n-0.02 ≤ m) (hmn : m ≤ n)
    (hu : u ≤ uR) (huR : uR < 0) (hu1 : -1 ≤ u)
    (hV : V ≤ 0) (hK : 0 < K) (hKmax : K ≤ Kmax) :
    let a := RiiEps.squareParameter m
    let α := RiiEps.alphaParameter m
    let β := 2-α
    (∫ t in u..uR, ∫ W in -(K*(-t)^β)..V,
      (-t)^(2-2*α)*(-W)^(2*m-2)+(-t)^(2*a+1)) ≤
        (2*max 1 (Kmax^(2*n-1)))*(-u)^(2+(4*m-1)/(4*m^2)) := by
  intro a α β
  have hm := RiiEps.real_parameter_lower hn hml
  have hm0 : 0 < m := by linarith
  obtain ⟨ha0,ha1,hα0,hα1,_⟩ := RiiEps.real_bulk_ranges hm
  have hI : β*(2*m-1) = α+a :=
    (RiiEps.real_parameter_identities hm0).2.2.1
  let e₁ := 3+a-α
  let e₂ := 2*a+4-α
  let q := 2+(4*m-1)/(4*m^2)
  let H := max 1 (Kmax^(2*n-1))
  have hH : 0 ≤ H := le_trans (by norm_num) (le_max_left _ _)
  have he₁ : 2-2*α+β*(2*m-1)+1 = e₁ := by dsimp [e₁]; linarith only [hI]
  have he₂ : 2*a+1+β*1+1 = e₂ := by dsimp [e₂,β]; ring
  have hq : q = e₁ := by
    dsimp [q,e₁,a,α,RiiEps.squareParameter,RiiEps.alphaParameter]
    field_simp
    ring
  have hq₂ : q ≤ e₂ := by rw [hq]; dsimp [e₁,e₂]; linarith
  have h₁ := RiiEps.real_bulk_monomial_uniform (a := 2-2*α)
    (q := 2*m-1) (Q := 2*n-1) (beta := β) hu huR hV hK hKmax
    (by linarith) (by linarith) (by rw [he₁]; dsimp [e₁]; linarith)
  have h₂ := RiiEps.real_bulk_monomial_uniform (a := 2*a+1)
    (q := 1) (Q := 2*n-1) (beta := β) hu huR hV hK hKmax le_rfl
    (by linarith) (by rw [he₂]; dsimp [e₂]; linarith)
  simp only [he₁,show 2*m-1-1 = 2*m-2 by ring] at h₁
  simp only [sub_self,Real.rpow_zero,mul_one] at h₂
  have he₂' : 2*a+1+β+1 = e₂ := by dsimp [e₂,β]; ring
  rw [he₂'] at h₂
  have ht (t : ℝ) (ht : t ∈ Icc u uR) : 0 < -t := neg_pos.mpr (ht.2.trans_lt huR)
  have hpow (p : ℝ) : ContinuousOn (fun t : ℝ => (-t)^p) (Icc u uR) :=
    continuousOn_id.neg.rpow_const (fun t ht' => Or.inl (ht t ht').ne')
  have hinner (p b : ℝ) (hb : -1 < b) (t : ℝ) :
      (∫ W in -(K*(-t)^β)..V, (-t)^p*(-W)^b) =
        (-t)^p*((K*(-t)^β)^(b+1)-(-V)^(b+1))/(b+1) := by
    rw [intervalIntegral.integral_const_mul,RiiEps.negative_power_integral hb,neg_neg]
    ring
  have hcont (p b : ℝ) (hb : -1 < b) : ContinuousOn
      (fun t => ∫ W in -(K*(-t)^β)..V, (-t)^p*(-W)^b) (Icc u uR) := by
    simp_rw [hinner p b hb]
    exact ((hpow p).mul (((continuousOn_const.mul (hpow β)).rpow_const
      (fun t ht' => Or.inl (mul_pos hK (Real.rpow_pos_of_pos (ht t ht') _)).ne')).sub
        continuousOn_const)).div_const _
  have hcont₁ := hcont (2-2*α) (2*m-2) (by linarith)
  have hcont₂ : ContinuousOn (fun t => ∫ _W in -(K*(-t)^β)..V,
      (-t)^(2*a+1)) (Icc u uR) := by
    simpa using hcont (2*a+1) 0 (by norm_num)
  have hsplit : (∫ t in u..uR, ∫ W in -(K*(-t)^β)..V,
      (-t)^(2-2*α)*(-W)^(2*m-2)+(-t)^(2*a+1)) =
      (∫ t in u..uR, ∫ W in -(K*(-t)^β)..V, (-t)^(2-2*α)*(-W)^(2*m-2)) +
      (∫ t in u..uR, ∫ _W in -(K*(-t)^β)..V, (-t)^(2*a+1)) := by
    rw [← intervalIntegral.integral_add
      (hcont₁.intervalIntegrable_of_Icc hu) (hcont₂.intervalIntegrable_of_Icc hu)]
    apply intervalIntegral.integral_congr
    intro t ht'
    have hw : IntervalIntegrable (fun W : ℝ => (-W)^(2*m-2)) volume
        (-(K*(-t)^β)) V := by
      exact (continuous_id.neg.rpow_const
        (fun _ => Or.inr (show 0 ≤ 2*m-2 by linarith))).intervalIntegrable _ _
    exact intervalIntegral.integral_add (hw.const_mul _) intervalIntegrable_const
  have hx : 0 < -u := neg_pos.mpr (hu.trans_lt huR)
  have hx1 : -u ≤ 1 := by linarith
  rw [hsplit]
  calc
    _ ≤ H*(-u)^e₁+H*(-u)^e₂ := add_le_add h₁ h₂
    _ ≤ H*(-u)^q+H*(-u)^q := by
      rw [← hq]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx1 hq₂) hH) _
    _ = _ := by dsimp [H,q]; ring

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.2, row 3 (arXiv v1 L.1702): integrate the squared physical
residual with its literal source weights on the curved real-power region.
The residual may be any function satisfying the pointwise T4 estimate;
no numerical double-integral estimate is assumed. -/
theorem realFirstStrip_residualSquareIntegral
    {n m u uR V K Kmax C : ℝ} {F : ℝ × ℝ → ℝ} (hn : 4 ≤ n)
    (hml : n-0.02 ≤ m) (hmn : m ≤ n)
    (hu : u ≤ uR) (huR : uR < 0) (hu1 : -1 ≤ u)
    (hK : 0 < K) (hKmax : K ≤ Kmax) (hC : 0 ≤ C)
    (hmatch : -(K*(-uR)^(2-RiiEps.alphaParameter m)) = V)
    (hF : ∀ t ∈ Icc u uR,
      ∀ W ∈ Icc (-(K*(-t)^(2-RiiEps.alphaParameter m))) V,
      |t| *|W|^(4*m-2)*F (t,W)^2 ≤
        C*((-t)^(2-2*RiiEps.alphaParameter m)*(-W)^(2*m-2)+
          (-t)^(2*RiiEps.squareParameter m+1))) :
    (∫ t in u..uR, ∫ W in -(K*(-t)^(2-RiiEps.alphaParameter m))..V,
      |t| *|W|^(4*m-2)*F (t,W)^2) ≤
        (2*C*max 1 (Kmax^(2*n-1)))*(-u)^(2+(4*m-1)/(4*m^2)) := by
  let a := RiiEps.squareParameter m
  let α := RiiEps.alphaParameter m
  let β := 2-α
  let G := fun t W : ℝ => (-t)^(2-2*α)*(-W)^(2*m-2)+(-t)^(2*a+1)
  have hm := RiiEps.real_parameter_lower hn hml
  have hm0 : 0 < m := by linarith
  have ha1 : a < 1 := by
    dsimp [a,RiiEps.squareParameter]
    linarith only [one_div_pos.mpr (show 0 < 2*m by positivity)]
  have ha0 := (RiiEps.real_bulk_ranges hm).1
  have hβ : 0 < β := by
    dsimp [β,α,RiiEps.alphaParameter]
    have hh := mul_pos (sub_pos.mpr ha1) (show 0 < a+2 by dsimp [a]; linarith)
    change 0 < 2-a*(a+1)
    nlinarith only [hh]
  have hV : V < 0 := by
    rw [← hmatch]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (neg_pos.mpr huR) _))
  have ht (t : ℝ) (ht : t ∈ Icc u uR) : 0 < -t := neg_pos.mpr (ht.2.trans_lt huR)
  have hseg (t : ℝ) (ht : t ∈ Icc u uR) : -(K*(-t)^β) ≤ V := by
    have hh := Real.rpow_le_rpow (neg_pos.mpr huR).le (neg_le_neg ht.2) hβ.le
    have hh' := mul_le_mul_of_nonneg_left hh hK.le
    change -(K*(-t)^β) ≤ V
    rw [← hmatch]
    linarith only [hh']
  have hGcont (t : ℝ) : Continuous (G t) :=
    (continuous_const.mul (continuous_id.neg.rpow_const
      (fun _ => Or.inr (show 0 ≤ 2*m-2 by linarith)))).add continuous_const
  have hinnerEq (p b : ℝ) (hb : -1 < b) (t : ℝ) :
      (∫ W in -(K*(-t)^β)..V, (-t)^p*(-W)^b) =
        (-t)^p*((K*(-t)^β)^(b+1)-(-V)^(b+1))/(b+1) := by
    rw [intervalIntegral.integral_const_mul,RiiEps.negative_power_integral hb,neg_neg]
    ring
  have hpow (p : ℝ) : ContinuousOn (fun t : ℝ => (-t)^p) (Icc u uR) :=
    continuousOn_id.neg.rpow_const (fun t ht' => Or.inl (ht t ht').ne')
  have hcont (p b : ℝ) (hb : -1 < b) : ContinuousOn
      (fun t => ∫ W in -(K*(-t)^β)..V, (-t)^p*(-W)^b) (Icc u uR) := by
    simp_rw [hinnerEq p b hb]
    exact ((hpow p).mul (((continuousOn_const.mul (hpow β)).rpow_const
      (fun t ht' => Or.inl (mul_pos hK (Real.rpow_pos_of_pos (ht t ht') _)).ne')).sub
        continuousOn_const)).div_const _
  have hsplit (t : ℝ) : (∫ W in -(K*(-t)^β)..V, G t W) =
      (∫ W in -(K*(-t)^β)..V, (-t)^(2-2*α)*(-W)^(2*m-2))+
      (∫ _W in -(K*(-t)^β)..V, (-t)^(2*a+1)) := by
    apply intervalIntegral.integral_add
    · exact ((continuous_const.mul (continuous_id.neg.rpow_const
        (fun _ => Or.inr (show 0 ≤ 2*m-2 by linarith)))).intervalIntegrable _ _)
    · exact intervalIntegrable_const
  have houtercont : ContinuousOn (fun t => ∫ W in -(K*(-t)^β)..V, G t W)
      (Icc u uR) := by
    simp_rw [hsplit]
    exact (hcont (2-2*α) (2*m-2) (by linarith)).add
      (by simpa using hcont (2*a+1) 0 (by norm_num))
  have hinner (t : ℝ) (ht' : t ∈ Icc u uR) :
      (∫ W in -(K*(-t)^β)..V, |t| *|W|^(4*m-2)*F (t,W)^2) ≤
        C*(∫ W in -(K*(-t)^β)..V, G t W) := by
    rw [← intervalIntegral.integral_const_mul]
    exact nonnegative_intervalIntegral_le (hseg t ht')
      (fun W _ => by positivity) (continuous_const.mul (hGcont t)).continuousOn
      (hF t ht')
  have H := nonnegative_intervalIntegral_le hu
    (fun t ht' => intervalIntegral.integral_nonneg (hseg t ht') (fun W _ => by positivity))
    (continuousOn_const.mul houtercont) hinner
  simp only [Pi.mul_apply] at H
  rw [intervalIntegral.integral_const_mul] at H
  have Hmodel := realFirstStrip_residualModelIntegral hn hml hmn hu huR hu1 hV.le hK hKmax
  calc
    _ ≤ C*(∫ t in u..uR, ∫ W in -(K*(-t)^β)..V, G t W) := H
    _ ≤ C*((2*max 1 (Kmax^(2*n-1)))*(-u)^(2+(4*m-1)/(4*m^2))) :=
      mul_le_mul_of_nonneg_left Hmodel hC
    _ = _ := by ring

end CriticalCollapse.EpsChainB
