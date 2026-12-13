module

public import CriticalCollapse.Proofs.Phias301.PhiAAsymptotic

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory Phias301

/-- Graph node P:dv-phi-a-leading-asymptotic#phi-a-asymptotic
(arXiv v1 L.1507, L.1463): integration from the matching curve with arbitrary
standing trace constant A. The private integration argument in
Phias301/PhiAAsymptotic.lean is reproduced with its general A unchanged;
its public analysis lemmas and the landed derivative characterization are reused. -/
theorem phiA_value_from_trace_and_dv
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {c : ℝ} (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    {A C₁ uIn : ℝ} (hA : 0 ≤ A) (hC₁ : 0 < C₁) (huIn : uIn < 0)
    {θC φC : ℝ → ℝ}
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0))
    (hφ : ContDiffOn ℝ 1 φC (Ico uIn 0))
    (hφC : ∀ u ∈ Ico uIn 0,
      |φC u - (-c * Real.log (-u) -
          2 * c * Real.log (1 / 2 * (1 + Real.sqrt (vCurve c Λ u / u))))| ≤
        A * |u| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)))
    (hdv_inst : ∀ q ∈ regionII c Λ uIn, ∃ e : ℝ, |e| ≤ C₁ * |q.1| ^ (2 - alphaC c) ∧
      partialV (regionII c Λ uIn) (phiA c Λ θC φC) q = c / Real.sqrt (q.1 * q.2) * (1 + e))
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn) (hu1 : |p.1| ≤ 1) :
    |phiA c Λ θC φC p - (-c * Real.log (-p.1) + 2 * c * Real.log 2)| ≤
      ((A + 2 * |c| * Real.sqrt (Riid288.curveK c Λ)) +
        2 * |c| * (1 + C₁) * Real.sqrt (Riid288.curveK c Λ)) * |p.1| ^ (2 - alphaC c) := by
  obtain ⟨hc1, hc2, hc⟩ := Phia285.canonicalParameter_bounds hn hcn
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  set K := Riid288.curveK c Λ
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  obtain ⟨hβ_pos, hβ_le1, _⟩ := two_sub_alphaC_bounds hc1 hc2
  have hdvEq := Phia285.phiA_partialV_eitherSign hn hc hcn hΛ huIn θC φC hθ hφ
  have hθCont : ContinuousOn (thetaA c Λ θC) (regionII c Λ uIn) := by
    obtain ⟨hv, hR, _, hθa, _⟩ :=
      Phia285.approximation_square_parameter (c := |c|) (d := c) (Λ := Λ) (uIn := uIn)
        (sq_abs c) θC φC
    have hθ' : ContDiffOn ℝ 1 θC (Ico (vCurve |c| Λ uIn) 0) := by rwa [hv]
    have hc' : 0 < |c| := abs_pos.mpr hc
    have hcn' : |c| ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := (sq_abs c).trans hcn
    have hcd := (Rii295.thetaA_contDiffOn_and_transport hn hc' hcn' hΛ θC hθ').1
    rw [hR, hθa] at hcd
    exact hcd.continuousOn
  obtain ⟨u, v⟩ := p
  have hu : u ∈ Ico uIn 0 := ⟨hp.1, hp.2.1⟩
  have hu0 : u < 0 := hp.2.1
  have huabs : 0 < |u| := abs_pos.mpr hu0.ne
  have hφC_u := phiC_asymptotic_of_trace hc hc1 hc2 hΛ hA hu0 hu1 (hφC u hu)
  set a := vCurve c Λ u
  have hab : a ≤ v := hp.2.2.1
  have hv0 : v < 0 := hp.2.2.2
  let R := regionII c Λ uIn
  let f : ℝ → ℝ := fun v' =>
    thetaA c Λ θC (u, v') * dvRA c Λ (u, v') / Real.sqrt (-u / 2)
  have hf_cont : ContinuousOn f (Icc a v) := by
    have hmap : MapsTo (fun v' : ℝ => (u, v')) (Icc a v) R :=
      fun v' hv' => mem_regionII_v_segment hp hv'
    have hθ_seg : ContinuousOn (fun v' : ℝ => thetaA c Λ θC (u, v')) (Icc a v) :=
      hθCont.comp (continuousOn_const.prodMk continuousOn_id) hmap
    have hdvr_seg : ContinuousOn (fun v' : ℝ => dvRA c Λ (u, v')) (Icc a v) := by
      unfold dvRA
      dsimp only
      refine continuousOn_const.add ((continuousOn_const.mul ?_).mul continuousOn_const)
      refine ContinuousOn.rpow_const (continuousOn_id.abs) ?_
      intro v' hv'
      left
      exact abs_ne_zero.mpr (hv'.2.trans_lt hv0).ne
    exact (hθ_seg.mul hdvr_seg).div_const _
  let M : ℝ := |c| * (1 + C₁) / Real.sqrt |u|
  have hM_nonneg : 0 ≤ M := by positivity
  have hf_bound : ∀ v' ∈ Ioc a v, ‖f v'‖ ≤ M * (-v') ^ (-(1 / 2 : ℝ)) := by
    intro v' hv'
    have hv'Icc : v' ∈ Icc a v := Ioc_subset_Icc_self hv'
    have hp' : (u, v') ∈ R := mem_regionII_v_segment hp hv'Icc
    obtain ⟨e, he, hdv_p'⟩ := hdv_inst (u, v') hp'
    have hfv' : f v' = partialV R (phiA c Λ θC φC) (u, v') := (hdvEq (u, v') hp').symm
    have hv'0 : v' < 0 := hv'.2.trans_lt hv0
    have he1 : |1 + e| ≤ 1 + C₁ := by
      have hw1 : |u| ^ (2 - alphaC c) ≤ 1 := Real.rpow_le_one (abs_nonneg _) hu1 hβ_pos.le
      have he' : |e| ≤ C₁ := he.trans (mul_le_of_le_one_right hC₁.le hw1)
      calc
        |1 + e| ≤ |1| + |e| := abs_add_le 1 e
        _ ≤ 1 + C₁ := by norm_num; exact he'
    have hprod : u * v' = (-u) * (-v') := by ring
    have hsqrt_uv : Real.sqrt (u * v') = Real.sqrt |u| * Real.sqrt (-v') := by
      rw [hprod, abs_of_neg hu0, Real.sqrt_mul (by linarith)]
    have hsq_pos : 0 < Real.sqrt |u| * Real.sqrt (-v') := by
      have : 0 < -v' := by linarith
      positivity
    rw [hfv', hdv_p', Real.norm_eq_abs, abs_mul, abs_div, hsqrt_uv,
      abs_of_pos hsq_pos]
    calc
      |c| / (Real.sqrt |u| * Real.sqrt (-v')) * |1 + e|
        ≤ |c| / (Real.sqrt |u| * Real.sqrt (-v')) * (1 + C₁) := by
          gcongr
      _ = M * (-v') ^ (-(1 / 2 : ℝ)) := by
          have hv'pos : 0 < -v' := by linarith
          rw [Real.rpow_neg hv'pos.le, ← Real.sqrt_eq_rpow]
          dsimp [M]
          ring
  let g : ℝ → ℝ := fun v' => M * (-v') ^ (-(1 / 2 : ℝ))
  have hg_cont : ContinuousOn g (Icc a v) := by
    intro v' hv'
    have hv'0 : -v' ≠ 0 := by linarith [hv'.2.trans_lt hv0]
    exact continuousWithinAt_const.mul
      ((continuousWithinAt_id.neg).rpow_const (Or.inl hv'0))
  have hint_norm : ‖∫ v' in a..v, f v'‖ ≤ ∫ v' in a..v, g v' :=
    intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hf_bound)
      (hg_cont.intervalIntegrable_of_Icc hab)
  have hint_g : ∫ v' in a..v, g v' = M * ∫ v' in a..v, (-v') ^ (-(1 / 2 : ℝ)) :=
    intervalIntegral.integral_const_mul M _
  have hint_le : ‖∫ v' in a..v, f v'‖ ≤ 2 * |c| * (1 + C₁) * Real.sqrt K * |u| ^ (2 - alphaC c) := by
    have h1 : ∫ v' in a..v, g v' ≤ M * (2 * Real.sqrt |a|) := by
      rw [hint_g]
      exact mul_le_mul_of_nonneg_left (integral_neg_rpow_neg_half_le hab hv0) hM_nonneg
    have ha_abs : |a| = K * |u| ^ (c ^ 2 + 2) := by
      dsimp [a]
      rw [Riid288.vCurve_eq hc0, abs_neg, abs_of_nonneg (by positivity)]
    have hsqrt_a : Real.sqrt |a| = Real.sqrt K * |u| ^ ((c ^ 2 + 2) / 2) := by
      rw [ha_abs, Real.sqrt_mul hK.le, Real.sqrt_eq_rpow (|u| ^ (c ^ 2 + 2)),
        ← Real.rpow_mul (abs_nonneg u)]
      congr 2
      ring
    have hsplit : |u| ^ ((c ^ 2 + 2) / 2) / Real.sqrt |u| = |u| ^ ((c ^ 2 + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub huabs]
      congr 1
      ring
    have hpow2 : |u| ^ ((c ^ 2 + 1) / 2) ≤ |u| ^ (2 - alphaC c) :=
      Real.rpow_le_rpow_of_exponent_ge huabs hu1 hβ_le1
    calc
      ‖∫ v' in a..v, f v'‖ ≤ M * (2 * Real.sqrt |a|) := hint_norm.trans h1
      _ = 2 * |c| * (1 + C₁) * Real.sqrt K * (|u| ^ ((c ^ 2 + 2) / 2) / Real.sqrt |u|) := by
          rw [hsqrt_a]
          dsimp [M]
          ring
      _ = 2 * |c| * (1 + C₁) * Real.sqrt K * |u| ^ ((c ^ 2 + 1) / 2) := by rw [hsplit]
      _ ≤ 2 * |c| * (1 + C₁) * Real.sqrt K * |u| ^ (2 - alphaC c) := by gcongr
  have hphi_eq : phiA c Λ θC φC (u, v) = φC u + ∫ v' in a..v, f v' := rfl
  rw [hphi_eq]
  calc
    |(φC u + ∫ v' in a..v, f v') - (-c * Real.log (-u) + 2 * c * Real.log 2)|
      = |(φC u - (-c * Real.log (-u) + 2 * c * Real.log 2)) + ∫ v' in a..v, f v'| := by
          congr 1; ring
    _ ≤ |φC u - (-c * Real.log (-u) + 2 * c * Real.log 2)| + |∫ v' in a..v, f v'| :=
          abs_add_le _ _
    _ ≤ (A + 2 * |c| * Real.sqrt K) * |u| ^ (2 - alphaC c) +
          2 * |c| * (1 + C₁) * Real.sqrt K * |u| ^ (2 - alphaC c) := by
          gcongr
          simpa only [Real.norm_eq_abs] using hint_le
    _ = ((A + 2 * |c| * Real.sqrt K) + 2 * |c| * (1 + C₁) * Real.sqrt K) * |u| ^ (2 - alphaC c) := by
          ring

end CriticalCollapse.RiiOwnerA
