module

public import Mathlib
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.Rii295.ScalarApprox
public import CriticalCollapse.Proofs.Phia285.ParameterSign
public import CriticalCollapse.Proofs.Phia285.TraceExport

@[expose] public section

namespace CriticalCollapse.Phias301

open Set MeasureTheory

/-- For `3/4 ≤ c^2 < 1`, the Region II asymptotic exponent `2 - α` is positive and bounded above
by `(c^2 + 1) / 2` (arXiv v1 L.1372, L.1463). -/
lemma two_sub_alphaC_bounds {c : ℝ} (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1) :
    0 < 2 - alphaC c ∧ 2 - alphaC c ≤ (c ^ 2 + 1) / 2 ∧
      2 - alphaC c ≤ 2 - alphaC c + alphaC c / (2 * c ^ 2) := by
  have hc0 : 0 < c ^ 2 := by linarith
  have hα_pos : 0 ≤ alphaC c := by unfold alphaC; positivity
  have hβ : 0 < 2 - alphaC c := by
    unfold alphaC
    nlinarith [mul_pos (sub_pos.mpr hc2) (show 0 < c ^ 2 + 2 by positivity)]
  have hle1 : 2 - alphaC c ≤ (c ^ 2 + 1) / 2 := by
    unfold alphaC
    nlinarith
  have hle2 : 2 - alphaC c ≤ 2 - alphaC c + alphaC c / (2 * c ^ 2) :=
    le_add_of_nonneg_right (div_nonneg hα_pos (by positivity))
  exact ⟨hβ, hle1, hle2⟩

/-- On the matching curve `𝒞`, a trace `φC` satisfying the `(phi on C)` bound obeys
`φC(u) = -c log(-u) + 2c log 2 + O(|u|^{2-α})` for `|u| ≤ 1` (arXiv v1 L.1365, L.1463). -/
lemma phiC_asymptotic_of_trace {c Λ A : ℝ} (hc : c ≠ 0)
    (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1) (hΛ : Λ < 0) (hA : 0 ≤ A)
    {φC : ℝ → ℝ} {u : ℝ} (hu0 : u < 0) (hu1 : |u| ≤ 1)
    (hφC : |φC u - (-c * Real.log (-u) -
        2 * c * Real.log (1 / 2 * (1 + Real.sqrt (vCurve c Λ u / u))))| ≤
      A * |u| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2))) :
    |φC u - (-c * Real.log (-u) + 2 * c * Real.log 2)| ≤
      (A + 2 * |c| * Real.sqrt (Riid288.curveK c Λ)) * |u| ^ (2 - alphaC c) := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have huabs : 0 < |u| := abs_pos.mpr hu0.ne
  set K := Riid288.curveK c Λ
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  obtain ⟨_, hβ_le1, hβ_le2⟩ := two_sub_alphaC_bounds hc1 hc2
  have hvc : vCurve c Λ u = -(K * |u| ^ (c ^ 2 + 2)) := Riid288.vCurve_eq hc0 u
  have hx : vCurve c Λ u / u = K * |u| ^ (c ^ 2 + 1) := by
    have hpow : |u| ^ (c ^ 2 + 2) = |u| ^ (c ^ 2 + 1) * |u| := by
      rw [show c ^ 2 + 2 = (c ^ 2 + 1) + 1 by ring, Real.rpow_add huabs, Real.rpow_one]
    have huinv : u⁻¹ = (-|u|)⁻¹ := by rw [abs_of_neg hu0]; ring
    calc
      vCurve c Λ u / u = -(K * |u| ^ (c ^ 2 + 2)) * u⁻¹ := by rw [hvc, div_eq_mul_inv]
      _ = -(K * (|u| ^ (c ^ 2 + 1) * |u|)) * (-|u|)⁻¹ := by rw [hpow, huinv]
      _ = K * |u| ^ (c ^ 2 + 1) := by field_simp [huabs.ne']
  have hsqrt_pos : 0 ≤ Real.sqrt (vCurve c Λ u / u) := Real.sqrt_nonneg _
  have hlog_split :
      Real.log (1 / 2 * (1 + Real.sqrt (vCurve c Λ u / u))) =
        Real.log (1 + Real.sqrt (vCurve c Λ u / u)) - Real.log 2 := by
    rw [show (1 / 2 : ℝ) * (1 + Real.sqrt (vCurve c Λ u / u)) =
        (1 + Real.sqrt (vCurve c Λ u / u)) / 2 by ring]
    exact Real.log_div (by linarith) (by norm_num)
  have hlog_err : |Real.log (1 + Real.sqrt (vCurve c Λ u / u))| ≤ Real.sqrt (vCurve c Λ u / u) := by
    have hlo : 0 ≤ Real.log (1 + Real.sqrt (vCurve c Λ u / u)) :=
      Real.log_nonneg (by linarith)
    have hhi : Real.log (1 + Real.sqrt (vCurve c Λ u / u)) ≤ Real.sqrt (vCurve c Λ u / u) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    rw [abs_of_nonneg hlo]
    exact hhi
  have hsqrt_eq : Real.sqrt (vCurve c Λ u / u) = Real.sqrt K * |u| ^ ((c ^ 2 + 1) / 2) := by
    rw [hx, Real.sqrt_mul hK.le, Real.sqrt_eq_rpow (|u| ^ (c ^ 2 + 1)),
      ← Real.rpow_mul (abs_nonneg u)]
    congr 2
    ring
  have hpow1 : |u| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)) ≤ |u| ^ (2 - alphaC c) :=
    Real.rpow_le_rpow_of_exponent_ge huabs hu1 hβ_le2
  have hpow2 : |u| ^ ((c ^ 2 + 1) / 2) ≤ |u| ^ (2 - alphaC c) :=
    Real.rpow_le_rpow_of_exponent_ge huabs hu1 hβ_le1
  have hrewrite :
      φC u - (-c * Real.log (-u) + 2 * c * Real.log 2) =
        (φC u -
          (-c * Real.log (-u) - 2 * c * Real.log (1 / 2 * (1 + Real.sqrt (vCurve c Λ u / u))))) -
          2 * c * Real.log (1 + Real.sqrt (vCurve c Λ u / u)) := by
    rw [hlog_split]
    ring
  rw [hrewrite]
  calc
    |φC u -
        (-c * Real.log (-u) - 2 * c * Real.log (1 / 2 * (1 + Real.sqrt (vCurve c Λ u / u)))) -
        2 * c * Real.log (1 + Real.sqrt (vCurve c Λ u / u))|
      ≤ |φC u -
          (-c * Real.log (-u) - 2 * c * Real.log (1 / 2 * (1 + Real.sqrt (vCurve c Λ u / u))))| +
          |2 * c * Real.log (1 + Real.sqrt (vCurve c Λ u / u))| := abs_sub _ _
    _ ≤ A * |u| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)) +
          2 * |c| * Real.sqrt (vCurve c Λ u / u) := by
        gcongr
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left hlog_err (by positivity)
    _ ≤ A * |u| ^ (2 - alphaC c) + 2 * |c| * (Real.sqrt K * |u| ^ (2 - alphaC c)) := by
        rw [hsqrt_eq]
        gcongr
    _ = (A + 2 * |c| * Real.sqrt K) * |u| ^ (2 - alphaC c) := by ring

/-- Graph node `P:dv-phi-a-leading-asymptotic#phi-a-asymptotic` (arXiv v1 L.1507, L.1463):
elementary integral of `(-v')^{-1/2}` over `[a, b]` with `b < 0` is bounded by `2 √|a|`. -/
lemma integral_neg_rpow_neg_half_le {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    ∫ v' in a..b, (-v') ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt |a| := by
  have hderiv : ∀ v' ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => -2 * Real.sqrt (-t)) ((-v') ^ (-(1 / 2 : ℝ))) v' := by
    intro v' hv'
    rw [uIcc_of_le hab] at hv'
    have hv0 : 0 < -v' := by linarith [hv'.2]
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) v' := (hasDerivAt_id v').neg
    have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (-v'))) (-v') :=
      Real.hasDerivAt_sqrt hv0.ne'
    have h3 : HasDerivAt (fun t : ℝ => -2 * Real.sqrt (-t))
        ((-2 : ℝ) * ((1 / (2 * Real.sqrt (-v'))) * (-1))) v' :=
      (h2.comp v' h1).const_mul (-2)
    convert h3 using 1
    rw [Real.rpow_neg hv0.le, ← Real.sqrt_eq_rpow]
    have hs : Real.sqrt (-v') ≠ 0 := (Real.sqrt_pos.mpr hv0).ne'
    field_simp
  have hcont : ContinuousOn (fun v' : ℝ => (-v') ^ (-(1 / 2 : ℝ))) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro v' hv'
    have hv0 : -v' ≠ 0 := by linarith [hv'.1, hv'.2]
    exact ((continuousAt_id.neg).rpow_const (Or.inl hv0)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have ha0 : a < 0 := hab.trans_lt hb
  rw [abs_of_neg ha0]
  have hs : 0 ≤ 2 * Real.sqrt (-b) := by positivity
  linarith

/-- If `(u, v) ∈ regionII c Λ uIn` and `v' ∈ Icc (vCurve c Λ u) v`, then `(u, v') ∈ regionII c Λ uIn`. -/
lemma mem_regionII_v_segment {c Λ uIn u v v' : ℝ} (hp : (u, v) ∈ regionII c Λ uIn)
    (hv' : v' ∈ Icc (vCurve c Λ u) v) : (u, v') ∈ regionII c Λ uIn :=
  ⟨hp.1, hp.2.1, hv'.1, hv'.2.trans_lt hp.2.2.2⟩

/-- Pointwise integration step for `P:dv-phi-a-leading-asymptotic#phi-a-asymptotic` (arXiv v1 L.1507,
L.1463) at fixed parameter `c` from the trace `(phi on C)` bound and the `#dv-phi-a-asymptotic`
derivative estimate. -/
private lemma phiA_asymptotic_of_trace_estimates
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

/-- Graph node `P:dv-phi-a-leading-asymptotic#phi-a-asymptotic` (arXiv v1 L.1507, L.1463):
full `φ_a` asymptotic on `ℛ^II` in supplied-trace form for arbitrary `C¹` curve traces
`θC, φC` and both signs allowed by `c² = (2n - 1)/(2n)`, with `U` and `C` depending only on
`n` and `|Λ|`. -/
theorem dvPhiALeadingAsymptotic_phiAAsymptotic (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, ∀ hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n),
      ∀ uIn ∈ Ico (-U) 0, ∀ θC φC : ℝ → ℝ,
      ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0) →
      ContDiffOn ℝ 1 φC (Ico uIn 0) →
      ∀ rC vrC fC : ℝ → ℝ,
      (∀ q ∈ curveC c Λ uIn,
        θC q.2 = Real.sqrt (rC q.2) * fC q.2 / vrC q.2 ∧
        |fC q.2 - c / (|q.2| + Real.sqrt (q.1 * q.2))| ≤
          (Phia285.sourceCurveDataConstant Λ hΛ c
            (Phia285.canonicalParameter_bounds hn hcn).1
            (Phia285.canonicalParameter_bounds hn hcn).2.1) * |q.1| ^ (1 - alphaC c) ∧
        |rC q.2 - (q.2 - q.1) / 2| ≤
          (Phia285.sourceCurveDataConstant Λ hΛ c
            (Phia285.canonicalParameter_bounds hn hcn).1
            (Phia285.canonicalParameter_bounds hn hcn).2.1) * |q.1| ^ 3 ∧
        |vrC q.2 - 1 / 2| ≤
          (Phia285.sourceCurveDataConstant Λ hΛ c
            (Phia285.canonicalParameter_bounds hn hcn).1
            (Phia285.canonicalParameter_bounds hn hcn).2.1) * |q.1| ^ (2 - alphaC c) ∧
        |φC q.1 - (-c * Real.log (-q.1) - 2 * c * Real.log (1 / 2 * (1 + Real.sqrt (q.2 / q.1))))| ≤
          (Phia285.sourceCurveDataConstant Λ hΛ c
            (Phia285.canonicalParameter_bounds hn hcn).1
            (Phia285.canonicalParameter_bounds hn hcn).2.1) *
            |q.1| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2))) →
      ∀ p ∈ regionII c Λ uIn,
        |phiA c Λ θC φC p - (-c * Real.log (-p.1) + 2 * c * Real.log 2)| ≤ C * |p.1| ^ (2 - alphaC c) := by
  obtain ⟨U₁, hU₁, C₁, hC₁, hDv⟩ :=
    Phia285.dvPhiALeadingAsymptotic_dvPhiAAsymptotic_sourceTraces n hn Λ hΛ
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith only [hnR]) (by positivity)
  let c₀ := Real.sqrt q
  have hc₀ : 0 < c₀ := Real.sqrt_pos.2 hq
  have hcn₀ : c₀ ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq.le
  have hcn_neg : (-c₀) ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by simpa only [neg_sq] using hcn₀
  let A_pos := Phia285.sourceCurveDataConstant Λ hΛ c₀
    (Phia285.canonicalParameter_bounds hn hcn₀).1
    (Phia285.canonicalParameter_bounds hn hcn₀).2.1
  let A_neg := Phia285.sourceCurveDataConstant Λ hΛ (-c₀)
    (Phia285.canonicalParameter_bounds hn hcn_neg).1
    (Phia285.canonicalParameter_bounds hn hcn_neg).2.1
  have hA_pos : 0 < A_pos := Phia285.sourceCurveDataConstant_pos Λ hΛ c₀ _ _
  have hA_neg : 0 < A_neg := Phia285.sourceCurveDataConstant_pos Λ hΛ (-c₀) _ _
  let C_pos := (A_pos + 2 * |c₀| * Real.sqrt (Riid288.curveK c₀ Λ)) +
    2 * |c₀| * (1 + C₁) * Real.sqrt (Riid288.curveK c₀ Λ)
  let C_neg := (A_neg + 2 * |-c₀| * Real.sqrt (Riid288.curveK (-c₀) Λ)) +
    2 * |-c₀| * (1 + C₁) * Real.sqrt (Riid288.curveK (-c₀) Λ)
  have hC_pos : 0 < C_pos := by dsimp [C_pos]; positivity
  refine ⟨min 1 U₁, lt_min one_pos hU₁, max C_pos C_neg,
    hC_pos.trans_le (le_max_left _ _), ?_⟩
  intro c hcn uIn huIn θC φC hθ hφ rC vrC fC hdata p hp
  have huIn₁ : uIn ∈ Ico (-U₁) 0 := ⟨by linarith [huIn.1, min_le_right 1 U₁], huIn.2⟩
  have hu1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    linarith [hp.1, huIn.1, min_le_left 1 U₁]
  have hdata4 : ∀ q ∈ curveC c Λ uIn,
      θC q.2 = Real.sqrt (rC q.2) * fC q.2 / vrC q.2 ∧
      |fC q.2 - c / (|q.2| + Real.sqrt (q.1 * q.2))| ≤
        (Phia285.sourceCurveDataConstant Λ hΛ c
          (Phia285.canonicalParameter_bounds hn hcn).1
          (Phia285.canonicalParameter_bounds hn hcn).2.1) * |q.1| ^ (1 - alphaC c) ∧
      |rC q.2 - (q.2 - q.1) / 2| ≤
        (Phia285.sourceCurveDataConstant Λ hΛ c
          (Phia285.canonicalParameter_bounds hn hcn).1
          (Phia285.canonicalParameter_bounds hn hcn).2.1) * |q.1| ^ 3 ∧
      |vrC q.2 - 1 / 2| ≤
        (Phia285.sourceCurveDataConstant Λ hΛ c
          (Phia285.canonicalParameter_bounds hn hcn).1
          (Phia285.canonicalParameter_bounds hn hcn).2.1) * |q.1| ^ (2 - alphaC c) := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, _⟩ := hdata q hq
    exact ⟨h1, h2, h3, h4⟩
  have hdv_inst : ∀ q ∈ regionII c Λ uIn, ∃ e : ℝ, |e| ≤ C₁ * |q.1| ^ (2 - alphaC c) ∧
      partialV (regionII c Λ uIn) (phiA c Λ θC φC) q = c / Real.sqrt (q.1 * q.2) * (1 + e) := by
    intro q hq
    obtain ⟨_, _, e₃, _, _, he₃, _, _, hl, _⟩ :=
      hDv c hcn uIn huIn₁ θC φC hθ hφ rC vrC fC hdata4 q hq
    exact ⟨e₃, he₃, hl⟩
  have hφC : ∀ u ∈ Ico uIn 0,
      |φC u - (-c * Real.log (-u) -
          2 * c * Real.log (1 / 2 * (1 + Real.sqrt (vCurve c Λ u / u))))| ≤
        (Phia285.sourceCurveDataConstant Λ hΛ c
          (Phia285.canonicalParameter_bounds hn hcn).1
          (Phia285.canonicalParameter_bounds hn hcn).2.1) *
          |u| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)) := by
    intro u hu
    have hmem : (u, vCurve c Λ u) ∈ curveC c Λ uIn :=
      Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩
    exact (hdata (u, vCurve c Λ u) hmem).2.2.2.2
  have hsign : c = c₀ ∨ c = -c₀ := by
    rcases le_or_gt 0 c with hc | hc
    · left; nlinarith only [hcn, hcn₀, hc, hc₀]
    · right; nlinarith only [hcn, hcn₀, hc, hc₀]
  rcases hsign with rfl | rfl
  · exact (phiA_asymptotic_of_trace_estimates hn hΛ hcn hA_pos.le hC₁ huIn.2 hθ hφ hφC hdv_inst hp hu1).trans
      (mul_le_mul_of_nonneg_right (le_max_left C_pos C_neg) (by positivity))
  · exact (phiA_asymptotic_of_trace_estimates hn hΛ hcn hA_neg.le hC₁ huIn.2 hθ hφ hφC hdv_inst hp hu1).trans
      (mul_le_mul_of_nonneg_right (le_max_right C_pos C_neg) (by positivity))

end CriticalCollapse.Phias301
