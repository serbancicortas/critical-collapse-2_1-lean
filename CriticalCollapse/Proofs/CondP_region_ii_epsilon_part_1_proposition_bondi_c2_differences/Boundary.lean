module

public import CriticalCollapse.Proofs.Rrx294.LogPower
public import CriticalCollapse.Proofs.RrChainA.ParameterSource
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.Cond

set_option autoImplicit false

open Set B0 Elem NCData RrChainA RrChainC

/-- Convert the target's Region I second scalar datum to the incoming
transport trace weight. The curve comparison is `K * |u|^(a+2) ≤ |v|`. -/
theorem firstStrip_bondi_second_scalar_trace_weight {a θ x y r K B BR ε Δ : ℝ}
    (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hx : 0 < x) (hy : 0 < y) (hK : 0 < K)
    (hB : 0 ≤ B) (hBR : 0 ≤ BR) (hε : 0 ≤ ε) (hr : r ≤ B * x)
    (hcurve : K * x^(a + 2) ≤ y)
    (htrace : |Δ| ≤ BR * ε * r * y⁻¹ * (x / y)^(a + 1 / 2 + 4 * θ)) :
    |Δ| ≤ (BR * B * K^(-(a + 3 / 2 + 4 * θ))) * ε *
      x^(-(a^2 + 5 * a / 2 + 3 / 2 + 4 * (a + 1) * θ)) := by
  let d := a + 1 / 2 + 4 * θ
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hpow : y^(-1 - d) ≤ (K * x^(a + 2))^(-1 - d) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hcurve (by linarith)
  calc
    _ ≤ BR * ε * r * y⁻¹ * (x / y)^d := htrace
    _ ≤ BR * ε * (B * x) * y⁻¹ * (x / y)^d := by gcongr
    _ = BR * ε * B * x^(1 + d) * y^(-1 - d) := by
      rw [Real.div_rpow hx.le hy.le, Real.rpow_add hx 1 d, Real.rpow_one,
        sub_eq_add_neg (-1 : ℝ) d, Real.rpow_add hy (-1) (-d), Real.rpow_neg_one,
        Real.rpow_neg hy.le, div_eq_mul_inv]
      ring
    _ ≤ BR * ε * B * x^(1 + d) * (K * x^(a + 2))^(-1 - d) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hx.le]
      have hexponent : 1 + d + (a + 2) * (-1 - d) =
          -(a^2 + 5 * a / 2 + 3 / 2 + 4 * (a + 1) * θ) := by dsimp only [d]; ring
      have hconstant : -1 - d = -(a + 3 / 2 + 4 * θ) := by dsimp only [d]; ring
      rw [← hexponent, Real.rpow_add hx (1 + d) ((a + 2) * (-1 - d)), ← hconstant]
      ring

/-- The target's curve hypothesis supplies the matching second-scalar
trace needed for transport, with a constant uniform up to the strip seam. -/
theorem firstStrip_bondi_second_scalar_on_matching_curve (n : ℕ) (hn : 4 ≤ n)
    {Λ η B BR : ℝ} (hΛ : Λ < 0) (hη : 0 < η) (hB : 0 < B) (hBR : 0 < BR) :
    let c := b0c n
    let θ := η / (40 * (n : ℝ))
    ∃ C > 0, ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
      ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let S := firstStrip c Λ uIn ε
      let curve := fun u => (u, vCurve (cEps c ε) Λ u)
      ∀ (r Δ : ℝ × ℝ → ℝ),
        (∀ p ∈ S, r p ≤ B * |p.1|) →
        (∀ u ∈ Icc uIn (uEps ε), |Δ (curve u)| ≤
          BR * ε * r (curve u) * |(curve u).2|⁻¹ * |u / (curve u).2|^(c^2 + 1 / 2 + 4 * θ)) →
        ∀ u ∈ Icc uIn (uEps ε),
          |Δ (curve u)| ≤ C * ε * |u|^(-(c^4 + 5 * c^2 / 2 + 3 / 2 + 4 * (c^2 + 1) * θ)) := by
  intro c θ
  obtain ⟨U, hU, _, _, _, _, _, _, _, eBase, _, hselect⟩ := rrP_source hn hΛ hη
  let E := min eBase 1
  obtain ⟨hE, hE₁, hEcut, _, _, _, _, hrows, _⟩ := hselect 1 zero_lt_one
  let K₀ := curveCoeffEps c Λ 0
  have hK₀ : 0 < K₀ := by
    unfold K₀ curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  let K := (2 : ℝ)^(-(1 / 2 : ℝ)) * K₀
  have hK : 0 < K := by dsimp [K]; positivity
  let C := BR * B * K^(-(c^2 + 3 / 2 + 4 * θ))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, U, hU, E, hE, hEcut, ?_⟩
  intro uIn huIn ε hε S curve r Δ hsize htrace u hu
  have hu₀ := hu.2.trans_lt (uEps_neg hε.1)
  have hεE : ε ≤ E := hε.2.le.trans (min_le_left _ _)
  have hε₁ : ε < 1 := (hε.2.trans_le (min_le_left _ _)).trans_le hE₁
  have hc : 0 < c := b0Par_c_pos n hn
  have hce : cEps c ε ≠ 0 := (mul_pos (sub_pos.mpr hε₁) hc).ne'
  have hv := vCurveEps_neg c Λ ε u hΛ hce hu₀
  have hvEq : vCurveEps c Λ ε u = (curve u).2 := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) u
  have hp : curve u ∈ S := by
    refine ⟨⟨hu.1, hu.2, hvEq.le, (hvEq ▸ hv).le⟩, ?_⟩
    change (curve u).2 ≤ vCurveEps c Λ ε (uEps ε)
    rw [← hvEq]
    exact (rr64bW_curveStrictMono hΛ hce).monotoneOn hu₀.le (uEps_neg hε.1).le hu.2
  have hcs : c^2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [show c^2 = 1 - 1 / (2 * (n : ℝ)) from b0Par_c_sq n hn]
    field_simp
  have hratio := ((hrows c ε hcs hε.1 hεE).2.2.2.2.2.2.2.2 uIn huIn).1 u hu
  have hbase : |vCurveEps c Λ 0 u| = K₀ * |u|^(c^2 + 2) := by
    have hc₀ : cEps c 0 = c := by simp [cEps]
    rw [rrP_curveFormula (by rw [hc₀]; exact hc.ne') u, hc₀, abs_neg,
      abs_of_nonneg (mul_nonneg hK₀.le (by positivity))]
  have hwidth : K * |u|^(c^2 + 2) ≤ |(curve u).2| := by
    have hbasePos : 0 < |vCurveEps c Λ 0 u| := by
      rw [hbase]
      exact mul_pos hK₀ (Real.rpow_pos_of_pos (abs_pos.mpr hu₀.ne) _)
    have h := (le_div_iff₀ hbasePos).1 hratio.2.1
    rw [hbase, ← mul_assoc, hvEq] at h
    exact h
  have h := firstStrip_bondi_second_scalar_trace_weight (sq_nonneg c)
    (show 0 ≤ θ by dsimp [θ]; positivity) (abs_pos.mpr hu₀.ne) (abs_pos.mpr (hvEq ▸ hv).ne)
    hK hB.le hBR.le hε.1.le (hsize (curve u) hp) hwidth
    (by simpa only [abs_div] using htrace u hu)
  simpa only [C, show (c^2)^2 = c^4 from by ring] using h

/-- The matching endpoint has the lower incoming scale required for
the retained transport moments, expressed in the target outgoing chart. -/
theorem firstStrip_bondi_matching_lower_scale (n : ℕ) (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ K > 0, ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      ∀ u ∈ Icc uIn (uEps ε),
        K * |b0Vchart n (vCurve (cEps c ε) Λ u)|^(2*(n:ℝ)/(c^2+2)) ≤ |u| := by
  intro c
  obtain ⟨U,hU,_,_,_,_,_,_,_,eBase,_,hselect⟩ :=
    rrP_source hn hΛ (show (0 : ℝ) < 1 by norm_num)
  let E := min eBase 1
  obtain ⟨hE,_,hEcut,_,_,_,_,hrows,_⟩ := hselect 1 zero_lt_one
  let K₀ := curveCoeffEps c Λ 0
  have hK₀ : 0 < K₀ := rrP_curveCoefficient_pos hΛ
  let B := ((2:ℝ)^(1/2:ℝ)*(4:ℝ)^(c^2))*K₀
  have hB : 0 < B := by dsimp only [B]; positivity
  let H := 1 / (c^2+2)
  have hH : 0 < H := by dsimp only [H]; positivity
  let K := B^(-H)
  have hK : 0 < K := Real.rpow_pos_of_pos hB _
  refine ⟨K,hK,U,hU,E,hE,hEcut,?_⟩
  intro uIn huIn ε hε u hu
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : 0 < c := b0Par_c_pos n hn
  have hc₀ : cEps c 0 = c := by simp [cEps]
  have hcs : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := by
    rw [show c^2 = 1-1/(2*(n:ℝ)) from b0Par_c_sq n hn]
    field_simp
  let v := vCurve (cEps c ε) Λ u
  have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt (uEps_neg hε.1)).ne
  have hv : vCurveEps c Λ ε u = v :=
    congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) u
  have hbase : |vCurveEps c Λ 0 u| = K₀ * |u|^(c^2+2) := by
    rw [rrP_curveFormula (hc₀.symm ▸ hc.ne') u, hc₀, abs_neg,
      abs_of_nonneg (mul_nonneg hK₀.le (by positivity))]
  have hr := ((hrows c ε hcs hε.1 (hε.2.le.trans (min_le_left _ _))).2.2.2.2.2.2.2.2 uIn huIn).1 u hu
  have hupper : |v| ≤ B * |u|^(c^2+2) := by
    have h := (div_le_iff₀ (show 0 < |vCurveEps c Λ 0 u| by rw [hbase]; positivity)).1 hr.2.2
    rw [hv,hbase,← mul_assoc] at h
    exact h
  have heq : |b0Vchart n v|^(2*(n:ℝ)/(c^2+2)) = |v|^H := by
    rw [b0Vchart,abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp only [H]
    field_simp
  rw [heq]
  calc
    _ ≤ K*(B*|u|^(c^2+2))^H :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hupper hH.le) hK.le
    _ = _ := by
      rw [Real.mul_rpow hB.le (by positivity),← Real.rpow_mul hx.le,
        show (c^2+2)*H = 1 by dsimp [H]; field_simp [show 0 < c^2 + 2 by positivity],
        Real.rpow_one,← mul_assoc]
      change B^(-H)*B^H*|u| = |u|
      rw [← Real.rpow_add hB,neg_add_cancel,Real.rpow_zero,one_mul]

end CriticalCollapse.Cond
