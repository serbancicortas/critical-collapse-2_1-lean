module

public import CriticalCollapse.Proofs.NonColl.RealXi
public import CriticalCollapse.Proofs.Rii283.JBootstrap
public import CriticalCollapse.Proofs.Riixi300.BulkGammaDvr

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull Riixi300

private theorem realBulk_add {c Λ uIn uTilde vTilde : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0) (hTilde : vTilde < 0)
    {p : ℝ × ℝ} (hp : p ∈ regionIIBootXi c Λ uIn uTilde vTilde)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (regionIIBootXi c Λ uIn uTilde vTilde))
    (hg : ContinuousOn g (regionIIBootXi c Λ uIn uTilde vTilde)) :
    (∫ t in p.1..uCurve c Λ p.2, ∫ v in vCurve c Λ t..p.2, (f (t,v) + g (t,v))) =
    (∫ t in p.1..uCurve c Λ p.2, ∫ v in vCurve c Λ t..p.2, f (t,v)) +
    (∫ t in p.1..uCurve c Λ p.2, ∫ v in vCurve c Λ t..p.2, g (t,v)) := by
  have hv := hp.1.2.2.2
  have hb := xi_uCurve_neg_of_neg hc hΛ hv
  have hub := (xi_vCurve_le_iff_le_uCurve hc hΛ hp.1.2.1 hv).1 hp.1.2.2.1
  have hfi := (continuousOn_vertical_integral_boot hc hΛ hTilde hp hf).intervalIntegrable_of_Icc
    (μ := volume) hub
  have hgi := (continuousOn_vertical_integral_boot hc hΛ hTilde hp hg).intervalIntegrable_of_Icc
    (μ := volume) hub
  rw [← intervalIntegral.integral_add hfi hgi]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hub] at ht
  have hvc := (xi_vCurve_le_iff_le_uCurve hc hΛ (ht.2.trans_lt hb) hv).2 ht.2
  have hs : MapsTo (fun v => (t,v)) (Icc (vCurve c Λ t) p.2)
      (regionIIBootXi c Λ uIn uTilde vTilde) :=
    fun v hv' => mem_regionIIBootXi_of_segment hc hΛ hTilde hp ht hv'
  exact intervalIntegral.integral_add
    ((hf.comp (continuousOn_const.prodMk continuousOn_id) hs).intervalIntegrable_of_Icc hvc)
    ((hg.comp (continuousOn_const.prodMk continuousOn_id) hs).intervalIntegrable_of_Icc hvc)

/-- Graph node L94-AUDIT (L1294-CLOSE §3.2, arXiv v1 L.1654–1660):
a pointwise power majorant on the actual curved negative-v domain integrates
to its real output power. The geometric and approximate-scalar terms of
Lemma J use this same estimate, including on degenerate slices. -/
theorem l94Audit_realBulkPower {c Λ uIn uTilde vTilde a b H : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0) (hTilde : vTilde < 0)
    (hb : b < 1) (he : 0 < a + (c ^ 2 + 2) * (1 - b) + 1) (hH : 0 ≤ H)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (regionIIBootXi c Λ uIn uTilde vTilde))
    (hbound : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
      f p ≤ H * (|p.1| ^ a * |p.2| ^ (-b)))
    {p : ℝ × ℝ} (hp : p ∈ regionIIBootXi c Λ uIn uTilde vTilde) :
    (∫ t in p.1..uCurve c Λ p.2, ∫ v in vCurve c Λ t..p.2, f (t,v)) ≤
      H * Riid288.curveK c Λ ^ (1 - b) / ((1 - b) * (a + (c ^ 2 + 2) * (1 - b) + 1)) *
        |p.1| ^ (a + (c ^ 2 + 2) * (1 - b) + 1) := by
  let e := a + (c ^ 2 + 2) * (1 - b)
  let K := Riid288.curveK c Λ
  let B := H * K ^ (1 - b) / (1 - b)
  have hK := Riid288.curveK_pos c hΛ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hv := hp.1.2.2.2
  have huc := xi_uCurve_neg_of_neg hc hΛ hv
  have hub := (xi_vCurve_le_iff_le_uCurve hc hΛ hp.1.2.1 hv).1 hp.1.2.2.1
  have houter := (continuousOn_vertical_integral_boot hc hΛ hTilde hp hf).intervalIntegrable_of_Icc
    (μ := volume) hub
  have hpower : ContinuousOn (fun t : ℝ => |t| ^ e) (Icc p.1 (uCurve c Λ p.2)) :=
    continuous_abs.continuousOn.rpow_const
      (fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt huc).ne))
  have hin (t : ℝ) (ht : t ∈ Icc p.1 (uCurve c Λ p.2)) :
      (∫ v in vCurve c Λ t..p.2, f (t,v)) ≤ B * |t| ^ e := by
    have htneg := ht.2.trans_lt huc
    have htpos := abs_pos.mpr htneg.ne
    have hvc := (xi_vCurve_le_iff_le_uCurve hc hΛ htneg hv).2 ht.2
    have hs : MapsTo (fun v => (t,v)) (Icc (vCurve c Λ t) p.2)
        (regionIIBootXi c Λ uIn uTilde vTilde) :=
      fun v hv' => mem_regionIIBootXi_of_segment hc hΛ hTilde hp ht hv'
    have hfi := (hf.comp (continuousOn_const.prodMk continuousOn_id) hs)
      |>.intervalIntegrable_of_Icc (μ := volume) hvc
    have hpow : ContinuousOn (fun v : ℝ => |v| ^ (-b)) (Icc (vCurve c Λ t) p.2) :=
      continuous_abs.continuousOn.rpow_const
        (fun v hv' => Or.inl (abs_ne_zero.mpr (hv'.2.trans_lt hv).ne))
    have hmon := intervalIntegral.integral_mono_on hvc hfi
      ((hpow.intervalIntegrable_of_Icc hvc).const_mul (H * |t| ^ a))
      (fun v hv' => by simpa only [Function.comp_apply, id_eq, mul_assoc] using hbound (t,v) (hs hv'))
    rw [intervalIntegral.integral_const_mul] at hmon
    have hm := mul_le_mul_of_nonneg_left (Rii283.negative_power_integral_le hb hvc hv)
      (mul_nonneg hH (Real.rpow_nonneg htpos.le a))
    refine (hmon.trans hm).trans_eq ?_
    have hcv : |vCurve c Λ t| = K * |t| ^ (c ^ 2 + 2) := by
      rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc), abs_neg, abs_of_nonneg (by positivity)]
    rw [hcv, Real.mul_rpow hK.le (Real.rpow_nonneg htpos.le _), ← Real.rpow_mul htpos.le]
    dsimp only [B, e]
    rw [Real.rpow_add htpos]
    ring
  have hm := intervalIntegral.integral_mono_on hub houter
    ((hpower.intervalIntegrable_of_Icc hub).const_mul B) hin
  rw [intervalIntegral.integral_const_mul] at hm
  have hout := Rii283.negative_power_integral_le (q := -e) (by dsimp [e]; linarith) hub huc
  rw [neg_neg, show 1 - -e = e + 1 by ring] at hout
  exact (hm.trans (mul_le_mul_of_nonneg_left hout hB)).trans_eq (by
    change H * K ^ (1 - b) / (1 - b) * (|p.1| ^ (e + 1) / (e + 1)) =
      H * K ^ (1 - b) / ((1 - b) * (e + 1)) * |p.1| ^ (e + 1)
    rw [div_mul_eq_div_div]
    ring)

/-- Graph node L94-AUDIT (L1294-CLOSE §3.2, arXiv v1 L.1653–1664):
the exact lapse error on a real-parameter Region II bootstrap domain has
the Lemma J majorant with the geometric bulk contribution already integrated.
Only the integral of the actual scalar-derivative product remains on its
right-hand side. A is the standing curve-data constant. -/
theorem l94Audit_realJMajorant {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γ (q.1, vCurve c Λ q.1)
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      ∀ p ∈ E,
        |∫ t in uCurve c Λ p.2..p.1, -I (t,p.2)| ≤
          C * (|p.1| ^ (2 - α) + ∫ t in p.1..uCurve c Λ p.2,
            ∫ v in vCurve c Λ t..p.2, |partialU D φ (t,v) * partialV D φ (t,v)|) := by
  obtain ⟨UX, hUX, CI, hCI, hXi⟩ := l94Audit_realXi hc hc1 hΛ A hA
  have hq : 0 < c ^ 2 := by linarith
  have hcn : c ≠ 0 := by intro h0; simp [h0] at hq
  obtain ⟨UP, hUP, gl, hgl, gh, hgh, dl, hdl, dh, hdh, hP⟩ :=
    l94Audit_realPreliminaryComparisons hq hc1 hΛ
  let q := c ^ 2
  let β := 2 - alphaC c
  have hβ : 0 < β := by
    dsimp [β, alphaC]
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < c ^ 2 + 2 by positivity)]
  have hβ₂ : β ≤ 2 := by dsimp [β, alphaC]; linarith [mul_nonneg hq.le (by positivity : 0 ≤ c ^ 2 + 1)]
  have he : 2 ≤ q + (q + 2) * (1 - q) + 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < 1 + q by positivity)]
  let B := gh * dh * Riid288.curveK c Λ ^ (1 - q) /
    ((1 - q) * (q + (q + 2) * (1 - q) + 1))
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact div_nonneg (mul_nonneg (mul_pos hgh hdh).le
      (Real.rpow_nonneg (Riid288.curveK_pos c hΛ).le _)) (mul_nonneg (sub_nonneg.mpr hc1.le)
      (le_trans (by norm_num) he))
  let U := min UX (min UP 1)
  let C := CI * max (β⁻¹ + B) 1
  refine ⟨U, lt_min hUX (lt_min hUP one_pos), C, by dsimp [C]; positivity, ?_⟩
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde E D hSol hData hBoot α γ ξ I p hp
  have huX : uIn ∈ Ico (-UX) 0 := ⟨by linarith [huIn.1, min_le_left UX (min UP 1)], huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by
    linarith [huIn.1, (min_le_right UX (min UP 1)).trans (min_le_left UP 1)], huIn.2⟩
  have hX := hXi uIn huX Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
  have hcomp (z : ℝ × ℝ) (hz : z ∈ E) := hP uIn huP D Ω2 r z hz.1
    (by simpa only [Real.rpow_two] using (hBoot z hz).1) (hBoot z hz).2
  let F : ℝ × ℝ → ℝ := fun z => |partialU D φ z * partialV D φ z|
  have hF : ContinuousOn F E :=
    (((contDiffOn_partialU (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mul
      (contDiffOn_partialV (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn).abs).mono subset_union_right
  have hΩ : ContinuousOn Ω2 E := hSol.2.2.1.continuousOn.mono subset_union_right
  have hfactor (z : ℝ × ℝ) (hz : z ∈ E) : Ω2 z = γ z * partialV D r z := (hcomp z hz).2.2.1
  have hbound (z : ℝ × ℝ) (hz : z ∈ E) :
      |I z| ≤ CI * (|z.1| ^ (1 - α) + ∫ v in vCurve c Λ z.1..z.2, (Ω2 (z.1,v) + F (z.1,v))) := by
    have ht := (hX.1 z hz).2.2.2.2.2
    have heq : (∫ v in vCurve c Λ z.1..z.2,
        (Ω2 (z.1,v) + F (z.1,v))) = ∫ v in vCurve c Λ z.1..z.2,
          (γ (z.1,v) * partialV D r (z.1,v) + F (z.1,v)) := by
      apply intervalIntegral.integral_congr
      intro v hv
      have hvc : vCurve c Λ z.1 ≤ z.2 := hz.1.2.2.1
      rw [uIcc_of_le hvc] at hv
      have hle := (xi_vCurve_le_iff_le_uCurve hcn hΛ hz.1.2.1 hz.1.2.2.2).1 hvc
      have hmem := mem_regionIIBootXi_of_segment hcn hΛ hTilde.2.2.2 hz
        (show z.1 ∈ Icc z.1 (uCurve c Λ z.2) from ⟨le_rfl, hle⟩) hv
      exact congrArg (· + F (z.1,v)) (hfactor (z.1,v) hmem)
    rw [heq]
    exact ht
  have hmain := Rii283.Xi.boundOnJ_bootstrap_majorant hcn hΛ hTilde (show α < 2 by linarith)
    hCI.le (I := I) hX.2.2.2 (hΩ.add hF) hbound hp
  change _ ≤ CI * (|p.1| ^ (2 - α) / (2 - α) +
    ∫ t in p.1..uCurve c Λ p.2, ∫ v in vCurve c Λ t..p.2, (Ω2 (t,v) + F (t,v))) at hmain
  rw [realBulk_add hcn hΛ hTilde.2.2.2 hp hΩ hF] at hmain
  have hg := l94Audit_realBulkPower hcn hΛ hTilde.2.2.2 hc1 (lt_of_lt_of_le (by norm_num) he)
    (mul_pos hgh hdh).le hΩ (fun z hz => (hcomp z hz).2.2.2.2) hp
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hx1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.1.2.1]
    linarith only [hp.1.1, huIn.1, (min_le_right UX (min UP 1)).trans (min_le_right UP 1)]
  have hG : (∫ t in p.1..uCurve c Λ p.2, ∫ v in vCurve c Λ t..p.2, Ω2 (t,v)) ≤
      B * |p.1| ^ β :=
    hg.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 (hβ₂.trans he)) hB)
  have hF0 : 0 ≤ ∫ t in p.1..uCurve c Λ p.2, ∫ v in vCurve c Λ t..p.2, F (t,v) := by
    have hv := hp.1.2.2.2
    apply intervalIntegral.integral_nonneg ((xi_vCurve_le_iff_le_uCurve hcn hΛ hp.1.2.1 hv).1 hp.1.2.2.1)
    intro t ht
    have htneg := ht.2.trans_lt (xi_uCurve_neg_of_neg hcn hΛ hv)
    exact intervalIntegral.integral_nonneg ((xi_vCurve_le_iff_le_uCurve hcn hΛ htneg hv).2 ht.2)
      (fun v _ => abs_nonneg _)
  calc
    _ ≤ CI * (|p.1| ^ β / β + (B * |p.1| ^ β +
        ∫ t in p.1..uCurve c Λ p.2, ∫ v in vCurve c Λ t..p.2, F (t,v))) :=
      hmain.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add hG le_rfl)) hCI.le)
    _ = CI * ((β⁻¹ + B) * |p.1| ^ β +
        ∫ t in p.1..uCurve c Λ p.2, ∫ v in vCurve c Λ t..p.2, F (t,v)) := by ring
    _ ≤ _ := by
      dsimp only [C]
      conv_rhs => rw [mul_assoc]
      change _ ≤ CI * (max (β⁻¹ + B) 1 * (|p.1| ^ β +
        ∫ t in p.1..uCurve c Λ p.2, ∫ v in vCurve c Λ t..p.2, F (t,v)))
      apply mul_le_mul_of_nonneg_left _ hCI.le
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.le _))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right (β⁻¹ + B) 1) hF0)

end CriticalCollapse.NonColl
