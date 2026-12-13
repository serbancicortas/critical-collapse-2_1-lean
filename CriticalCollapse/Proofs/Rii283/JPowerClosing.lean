module

public import CriticalCollapse.Proofs.Rii283.JBootstrap
public import CriticalCollapse.Proofs.Eiib299.Main

@[expose] public section

namespace CriticalCollapse.Rii283.Xi

open Set MeasureTheory

/-- Graph node P:bound-on-j-lemma (arXiv v1 L.1663–1664): each of the four source
bulk powers is bounded by |u|^(2-alpha), uniformly in the allowed bootstrap
exponents. -/
lemma boundOnJ_four_powers {n : ℕ} (hn : 4 ≤ n) {c x δ₁ δ₂ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hx : 0 < x) (hx1 : x ≤ 1)
    (hδ₁ : 2 - alphaC c < δ₁) (hδ₂ : 0 < δ₂) :
    x ^ (alphaC c / (2 * c ^ 2)) + x ^ (1 + δ₂ / 2) +
      x ^ ((δ₁ + 2 - alphaC c) / 2) +
      x ^ ((δ₁ + δ₂ + 1 - c ^ 2 + 2 - alphaC c) / 2) ≤ 4 * x ^ (2 - alphaC c) := by
  obtain ⟨hqlo, hqhi, hqpos, _⟩ := Eiib299.csq_bounds_of_eq hn hc
  have hβ1 : 2 - alphaC c < 1 := (SmallB151.two_sub_alphaC_mem n hn c hc).2
  have hfirst : 2 - alphaC c ≤ alphaC c / (2 * c ^ 2) := by
    have hid : alphaC c / (2 * c ^ 2) = (c ^ 2 + 1) / 2 := by
      have hc0 : c ≠ 0 := by intro hz; simp [hz] at hqpos
      unfold alphaC
      field_simp [hc0]
    rw [hid]
    unfold alphaC
    nlinarith [sq_nonneg (c ^ 2 - 3 / 4)]
  have h1 := Real.rpow_le_rpow_of_exponent_ge hx hx1 hfirst
  have h2 := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show 2 - alphaC c ≤ 1 + δ₂ / 2 by linarith)
  have h3 := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show 2 - alphaC c ≤ (δ₁ + 2 - alphaC c) / 2 by linarith)
  have h4 := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show 2 - alphaC c ≤ (δ₁ + δ₂ + 1 - c ^ 2 + 2 - alphaC c) / 2 by linarith)
  linarith

/-- Graph node P:bound-on-j-lemma (arXiv v1 L.1654–1664): the exact J estimate
conditional on the two predecessor bulk conclusions, retaining their displayed
four-power scalar bound. All coefficients are independent of delta_1, delta_2. -/
lemma boundOnJ_of_source_bulk_bounds {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn uTilde vTilde CI CΓ Cφ δ₁ δ₂ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    (hCI : 0 ≤ CI) (hCφ : 0 ≤ Cφ)
    (hδ₁ : 2 - alphaC c < δ₁) (hδ₂ : 0 < δ₂)
    {I fΓ fφ : ℝ × ℝ → ℝ}
    (hI : ContinuousOn I (Riixi300.regionIIBootXi c Λ uIn uTilde vTilde))
    (hΓ : ContinuousOn fΓ (Riixi300.regionIIBootXi c Λ uIn uTilde vTilde))
    (hφ : ContinuousOn fφ (Riixi300.regionIIBootXi c Λ uIn uTilde vTilde))
    (hbound : ∀ p ∈ Riixi300.regionIIBootXi c Λ uIn uTilde vTilde,
      |I p| ≤ CI * (|p.1| ^ (1 - alphaC c) +
        ∫ v' in vCurve c Λ p.1..p.2, (fΓ (p.1, v') + fφ (p.1, v'))))
    {p : ℝ × ℝ} (hp : p ∈ Riixi300.regionIIBootXi c Λ uIn uTilde vTilde)
    (hp1 : |p.1| ≤ 1)
    (hbulkΓ : (∫ t in p.1..uCurve c Λ p.2,
      ∫ v' in vCurve c Λ t..p.2, fΓ (t, v')) ≤ CΓ * |p.1| ^ 2)
    (hbulkφ : (∫ t in p.1..uCurve c Λ p.2,
      ∫ v' in vCurve c Λ t..p.2, fφ (t, v')) ≤
      Cφ * (|p.1| ^ (alphaC c / (2 * c ^ 2)) + |p.1| ^ (1 + δ₂ / 2) +
        |p.1| ^ ((δ₁ + 2 - alphaC c) / 2) +
        |p.1| ^ ((δ₁ + δ₂ + 1 - c ^ 2 + 2 - alphaC c) / 2)))
    (hCΓ : 0 ≤ CΓ) :
    |∫ t in uCurve c Λ p.2..p.1, -I (t, p.2)| ≤
      CI * ((2 - alphaC c)⁻¹ + CΓ + 4 * Cφ) * |p.1| ^ (2 - alphaC c) := by
  obtain ⟨_, _, hq0, _⟩ := Eiib299.csq_bounds_of_eq hn hc
  have hcn : c ≠ 0 := by intro h0; simp [h0] at hq0
  have hα : alphaC c < 2 := by linarith [(SmallB151.two_sub_alphaC_mem n hn c hc).1]
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hmain := boundOnJ_bootstrap_majorant hcn hΛ hTilde hα hCI hI (hΓ.add hφ) hbound hp
  have hsum : (∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2,
      (fΓ (t, v') + fφ (t, v'))) =
      (∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2, fΓ (t, v')) +
      (∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2, fφ (t, v')) := by
    have hv : p.2 < 0 := hp.1.2.2.2
    have hb := Riixi300.xi_uCurve_neg_of_neg hcn hΛ hv
    have hub := (Riixi300.xi_vCurve_le_iff_le_uCurve hcn hΛ hp.1.2.1 hv).1 hp.1.2.2.1
    have hsub : MapsTo (fun t => (t, p.2)) (Icc p.1 (uCurve c Λ p.2))
        (Riixi300.regionIIBootXi c Λ uIn uTilde vTilde) := by
      intro t ht
      exact Riixi300.mem_regionIIBootXi_of_segment hcn hΛ hTilde.2.2.2 hp ht
        ⟨(Riixi300.xi_vCurve_le_iff_le_uCurve hcn hΛ (ht.2.trans_lt hb) hv).2 ht.2, le_rfl⟩
    have hle := (Riixi300.xi_vCurve_le_iff_le_uCurve hcn hΛ hTilde.2.1 hTilde.2.2.2).1 hTilde.2.2.1
    have hΓint := (Riixi300.continuousOn_boot_vertical_integral hcn hΛ hTilde hle hΓ).comp
      (continuousOn_id.prodMk continuousOn_const) hsub
    have hφint := (Riixi300.continuousOn_boot_vertical_integral hcn hΛ hTilde hle hφ).comp
      (continuousOn_id.prodMk continuousOn_const) hsub
    change ContinuousOn (fun t => ∫ v' in vCurve c Λ t..p.2, fΓ (t, v'))
      (Icc p.1 (uCurve c Λ p.2)) at hΓint
    change ContinuousOn (fun t => ∫ v' in vCurve c Λ t..p.2, fφ (t, v'))
      (Icc p.1 (uCurve c Λ p.2)) at hφint
    rw [← intervalIntegral.integral_add (hΓint.intervalIntegrable_of_Icc (μ := volume) hub)
      (hφint.intervalIntegrable_of_Icc (μ := volume) hub)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hub] at ht
    have hvc := (Riixi300.xi_vCurve_le_iff_le_uCurve hcn hΛ (ht.2.trans_lt hb) hv).2 ht.2
    have hmap : MapsTo (fun v' => (t, v')) (Icc (vCurve c Λ t) p.2)
        (Riixi300.regionIIBootXi c Λ uIn uTilde vTilde) :=
      fun v' hv' => Riixi300.mem_regionIIBootXi_of_segment hcn hΛ hTilde.2.2.2 hp ht hv'
    exact intervalIntegral.integral_add
      ((hΓ.comp (continuousOn_const.prodMk continuousOn_id) hmap).intervalIntegrable_of_Icc hvc)
      ((hφ.comp (continuousOn_const.prodMk continuousOn_id) hmap).intervalIntegrable_of_Icc hvc)
  have hpowΓ : |p.1| ^ (2 : ℝ) ≤ |p.1| ^ (2 - alphaC c) :=
    Real.rpow_le_rpow_of_exponent_ge hx hp1 (by
      have hα0 : 0 ≤ alphaC c := by unfold alphaC; positivity
      linarith)
  have hpowφ := boundOnJ_four_powers hn hc hx hp1 hδ₁ hδ₂
  dsimp only [Pi.add_apply] at hmain
  rw [hsum] at hmain
  have hG := hbulkΓ.trans (mul_le_mul_of_nonneg_left (by simpa using hpowΓ) hCΓ)
  have hP := hbulkφ.trans (mul_le_mul_of_nonneg_left hpowφ hCφ)
  calc
    _ ≤ CI * (|p.1| ^ (2 - alphaC c) / (2 - alphaC c) +
      ((∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2, fΓ (t, v')) +
        ∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2, fφ (t, v'))) := hmain
    _ ≤ CI * (|p.1| ^ (2 - alphaC c) / (2 - alphaC c) +
        (CΓ * |p.1| ^ (2 - alphaC c) + Cφ * (4 * |p.1| ^ (2 - alphaC c)))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add hG hP)) hCI
    _ = _ := by ring

end CriticalCollapse.Rii283.Xi
