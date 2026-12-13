module

public import CriticalCollapse.Proofs.RrChainD.FirstStripIntegratedError

@[expose] public section

namespace CriticalCollapse.Prio12
open Set MeasureTheory Riixi300 Rii283.Xi

/-- RR-64-B1 (RR-64-B §3.3, L.1592–1605). Integrate the Xi error on
each horizontal segment of the same closed past, using the physical
lapse majorant and the already summed scalar-product bulk. -/
theorem rr64b1_closedIntegratedLapse {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn u₀ v₀ CI B Cφ Kmax : ℝ}
    (hq : (3/4 : ℝ) ≤ c^2) (hqMax : c^2 ≤ 1-1/(2*(n : ℝ))) (hΛ : Λ < 0)
    (hTilde : (u₀,v₀) ∈ regionII c Λ uIn)
    (hCI : 0 ≤ CI) (hB : 0 ≤ B)
    (hK : Riid288.curveK c Λ ≤ Kmax)
    {I fΓ fφ : ℝ × ℝ → ℝ} :
    let E := regionIIBootXi c Λ uIn u₀ v₀
    ContinuousOn I E → ContinuousOn fΓ E → ContinuousOn fφ E →
    (∀ p ∈ E, fΓ p ≤ B*|p.1|^(c^2)*|p.2|^(-c^2)) →
    (∀ p ∈ E, |I p| ≤ CI * (|p.1|^(1-alphaC c) +
      ∫ v' in vCurve c Λ p.1..p.2, (fΓ (p.1,v') + fφ (p.1,v')))) →
    ∀ p ∈ E, |p.1| ≤ 1 →
    (∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2, fφ (t,v')) ≤
      Cφ*|p.1|^(2-alphaC c) →
    |∫ t in uCurve c Λ p.2..p.1, -I (t,p.2)| ≤
      CI*((n:ℝ)+B*(2*(n:ℝ))*max 1 Kmax+Cφ)*|p.1|^(2-alphaC c) := by
  intro E hI hΓ hφ hΓBound hbound p hp hp1 hbulkφ
  let CΓ := B*(2*(n:ℝ))*max 1 Kmax
  have hCΓ : 0 ≤ CΓ := by dsimp [CΓ]; positivity
  have hsub : regionIIBootXi c Λ uIn p.1 p.2 ⊆ E := by
    intro q hqP
    have hv := hqP.2.2.2.trans hp.2.2.2
    have hc0 : 0 < c^2 := by linarith only [hq]
    have hu := (xi_vCurve_le_iff_le_uCurve (sq_pos_iff.mp hc0) hΛ
      hqP.1.2.1 hTilde.2.2.2).1 (hqP.1.2.2.1.trans hv)
    exact ⟨hqP.1,hp.2.1.trans hqP.2.1,hu,hv⟩
  have hbulkΓ := RrChainD.rr64b1_realIndexLapseBulk hn
    (by linarith only [hq] : 0 < c^2) hqMax hΛ hp.1 hp1 hB hK (hΓ.mono hsub)
    (fun q hq => hΓBound q (hsub hq))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq0 : 0 < c^2 := by linarith only [hq]
  have hcn := sq_pos_iff.mp hq0
  have hq1 : c^2 < 1 := hqMax.trans_lt (by linarith only [one_div_pos.mpr (show 0 < 2*(n:ℝ) by positivity)])
  have hβ : (n:ℝ)⁻¹ ≤ 2-alphaC c := by
    have hGap : (2*(n:ℝ))⁻¹ ≤ 1-c^2 := by simpa only [one_div] using
      (show 1/(2*(n:ℝ)) ≤ 1-c^2 by linarith only [hqMax])
    calc
      _ = 2*(2*(n:ℝ))⁻¹ := by field_simp
      _ ≤ 2*(1-c^2) := mul_le_mul_of_nonneg_left hGap (by norm_num)
      _ ≤ _ := by unfold alphaC; nlinarith only [mul_nonneg hq0.le (sub_nonneg.mpr hq1.le)]
  have hα : alphaC c < 2 := by linarith only [hβ,inv_pos.mpr hn']
  have hβInv : (2-alphaC c)⁻¹ ≤ n := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hn') hβ
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hPowerNonneg : 0 ≤ |p.1| ^ (2-alphaC c) := Real.rpow_nonneg hx.le _
  have hmain := boundOnJ_bootstrap_majorant hcn hΛ hTilde hα hCI hI (hΓ.add hφ) hbound hp
  have hsum : (∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2,
      (fΓ (t, v') + fφ (t, v'))) =
      (∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2, fΓ (t, v')) +
      (∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2, fφ (t, v')) := by
    have hv : p.2 < 0 := hp.1.2.2.2
    have hb := Riixi300.xi_uCurve_neg_of_neg hcn hΛ hv
    have hub := (Riixi300.xi_vCurve_le_iff_le_uCurve hcn hΛ hp.1.2.1 hv).1 hp.1.2.2.1
    have hsub : MapsTo (fun t => (t, p.2)) (Icc p.1 (uCurve c Λ p.2))
        (Riixi300.regionIIBootXi c Λ uIn u₀ v₀) := by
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
        (Riixi300.regionIIBootXi c Λ uIn u₀ v₀) :=
      fun v' hv' => Riixi300.mem_regionIIBootXi_of_segment hcn hΛ hTilde.2.2.2 hp ht hv'
    exact intervalIntegral.integral_add
      ((hΓ.comp (continuousOn_const.prodMk continuousOn_id) hmap).intervalIntegrable_of_Icc hvc)
      ((hφ.comp (continuousOn_const.prodMk continuousOn_id) hmap).intervalIntegrable_of_Icc hvc)
  have hpowΓ : |p.1| ^ (2 : ℝ) ≤ |p.1| ^ (2 - alphaC c) :=
    Real.rpow_le_rpow_of_exponent_ge hx hp1 (by
      have hα0 : 0 ≤ alphaC c := by unfold alphaC; positivity
      linarith)
  dsimp only [Pi.add_apply] at hmain
  rw [hsum] at hmain
  have hG := hbulkΓ.trans (mul_le_mul_of_nonneg_left (by simpa using hpowΓ) hCΓ)
  calc
    _ ≤ CI * (|p.1| ^ (2 - alphaC c) / (2 - alphaC c) +
      ((∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2, fΓ (t, v')) +
        ∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2, fφ (t, v'))) := hmain
    _ ≤ CI * (|p.1| ^ (2 - alphaC c) / (2 - alphaC c) +
        (CΓ * |p.1| ^ (2 - alphaC c) + Cφ * |p.1| ^ (2 - alphaC c))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add hG hbulkφ)) hCI
    _ ≤ CI * ((n : ℝ) + CΓ + Cφ) * |p.1| ^ (2 - alphaC c) := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ CI * (|p.1| ^ (2 - alphaC c) * (n : ℝ) +
            (CΓ * |p.1| ^ (2 - alphaC c) + Cφ * |p.1| ^ (2 - alphaC c))) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hβInv hPowerNonneg) le_rfl) hCI
        _ = _ := by ring

end CriticalCollapse.Prio12
