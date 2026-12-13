module

public import CriticalCollapse.Proofs.Rii283.JBootstrap
public import CriticalCollapse.Proofs.Riixi300.BulkGammaDvr
public import CriticalCollapse.Proofs.NonColl.RealBulkChart
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set MeasureTheory Rii283.Xi Riixi300 NCData RrChainC

private lemma rr64b1_bulkPowers {c x δ₁ δ₂ : ℝ}
    (hq : (3/4 : ℝ) ≤ c^2) (hq1 : c^2 < 1)
    (hx : 0 < x) (hx1 : x ≤ 1)
    (hδ₁ : 2-alphaC c < δ₁) (hδ₂ : 0 < δ₂) :
    x ^ (alphaC c / (2 * c ^ 2)) + x ^ (1 + δ₂ / 2) +
      x ^ ((δ₁ + 2 - alphaC c) / 2) +
      x ^ ((δ₁ + δ₂ + 1 - c ^ 2 + 2 - alphaC c) / 2) ≤ 4 * x ^ (2 - alphaC c) := by
  have hqpos : 0 < c^2 := by linarith only [hq]
  have hfirst : 2-alphaC c ≤ alphaC c/(2*c^2) := by
    have heq : alphaC c/(2*c^2) = (c^2+1)/2 := by
      unfold alphaC
      field_simp [sq_pos_iff.mp hqpos]
    rw [heq]
    unfold alphaC
    nlinarith only [hq,sq_nonneg (c^2-3/4)]
  have hAlpha : 1 ≤ alphaC c := by
    unfold alphaC
    nlinarith only [hq,sq_nonneg (c^2-3/4)]
  have h1 := Real.rpow_le_rpow_of_exponent_ge hx hx1 hfirst
  have h2 := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show 2 - alphaC c ≤ 1 + δ₂ / 2 by linarith only [hAlpha,hδ₂])
  have h3 := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show 2 - alphaC c ≤ (δ₁ + 2 - alphaC c) / 2 by linarith only [hδ₁])
  have h4 := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show 2 - alphaC c ≤ (δ₁ + δ₂ + 1 - c ^ 2 + 2 - alphaC c) / 2 by
      linarith only [hq1,hδ₁,hδ₂])
  linarith only [h1,h2,h3,h4]

/-- RR-64-B1 (RR-64-B §3.3 and arXiv v1 L.1641–1664): close the
integrated Xi error from the raw I bound and its two bulk integrals.
The squared scalar parameter can vary over the real interval of
the perturbed first strip, with one coefficient fixed by n. -/
theorem rr64b1_realIndexJ_fromBulkEstimates {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn uTilde vTilde CI CΓ Cφ δ₁ δ₂ : ℝ}
    (hq : (3/4 : ℝ) ≤ c^2) (hqMax : c^2 ≤ 1-1/(2*(n : ℝ))) (hΛ : Λ < 0)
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
      CI * ((n : ℝ) + CΓ + 4 * Cφ) * |p.1| ^ (2 - alphaC c) := by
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
  have hpowφ := rr64b1_bulkPowers hq hq1 hx hp1 hδ₁ hδ₂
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
    _ ≤ CI * ((n : ℝ) + CΓ + 4 * Cφ) * |p.1| ^ (2 - alphaC c) := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ CI * (|p.1| ^ (2 - alphaC c) * (n : ℝ) +
            (CΓ * |p.1| ^ (2 - alphaC c) + Cφ * (4 * |p.1| ^ (2 - alphaC c)))) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hβInv hPowerNonneg) le_rfl) hCI
        _ = _ := by ring


/-- RR-64-B1 (RR-64-B §3.3 and arXiv v1 L.1655–1656): the geometric
bulk integral is bounded by the square of the incoming width.
The proof uses the real first-strip power and a uniform upper bound
on the matching-curve coefficient. -/
theorem rr64b1_realIndexLapseBulk {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn u v B K : ℝ}
    (hq : 0 < c^2) (hqMax : c^2 ≤ 1-1/(2*(n : ℝ))) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) (hu1 : |u| ≤ 1)
    (hB : 0 ≤ B) (hK : Riid288.curveK c Λ ≤ K)
    {lapse : ℝ × ℝ → ℝ}
    (hContinuous : ContinuousOn lapse (regionIIBootXi c Λ uIn u v))
    (hLapse : ∀ p ∈ regionIIBootXi c Λ uIn u v,
      lapse p ≤ B*|p.1|^(c^2)*|p.2|^(-c^2)) :
    (∫ s in u..uCurve c Λ v, ∫ z in vCurve c Λ s..v, lapse (s,z)) ≤
      B*(2*(n : ℝ))*max 1 K*|u|^2 := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hce := sq_pos_iff.mp hq
  have hN : 0 < 2*(n:ℝ) := by positivity
  have hGap : (2*(n:ℝ))⁻¹ ≤ 1-c^2 := by
    rw [← one_div]
    linarith only [hqMax]
  have hq1 : c^2 < 1 := by linarith only [hGap,inv_pos.mpr hN]
  have hInv : (1-c^2)⁻¹ ≤ 2*(n:ℝ) := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hN) hGap
  have hK0 := Riid288.curveK_pos c hΛ
  have hKpow : (Riid288.curveK c Λ)^(1-c^2) ≤ max 1 K := by
    rcases le_or_gt (Riid288.curveK c Λ) 1 with hk | hk
    · exact (Real.rpow_le_one hK0.le hk (sub_nonneg.mpr hq1.le)).trans (le_max_left _ _)
    · have hr := Real.rpow_le_rpow_of_exponent_le hk.le (show 1-c^2 ≤ 1 by linarith only [hq])
      rw [Real.rpow_one] at hr
      exact hr.trans (hK.trans (le_max_right _ _))
  have hv : v < 0 := hp.2.2.2
  have hb : uCurve c Λ v < 0 := xi_uCurve_neg_of_neg hce hΛ hv
  have hab : u ≤ uCurve c Λ v :=
    (xi_vCurve_le_iff_le_uCurve hce hΛ hp.2.1 hv).mp hp.2.2.1
  have hSelf : (u,v) ∈ regionIIBootXi c Λ uIn u v := ⟨hp,le_rfl,hab,le_rfl⟩
  have hMap : MapsTo (fun s : ℝ => (s,v)) (Icc u (uCurve c Λ v))
      (regionIIBootXi c Λ uIn u v) := by
    intro s hs
    exact Riixi300.mem_regionIIBootXi_of_segment hce hΛ hv hSelf hs
      ⟨(xi_vCurve_le_iff_le_uCurve hce hΛ (hs.2.trans_lt hb) hv).2 hs.2,le_rfl⟩
  have hCont := (Riixi300.continuousOn_boot_vertical_integral hce hΛ hp hab hContinuous).comp
    (continuousOn_id.prodMk continuousOn_const) hMap
  change ContinuousOn (fun s => ∫ z in vCurve c Λ s..v, lapse (s,z)) (Icc u (uCurve c Λ v)) at hCont
  have hInner (s : ℝ) (hs : s ∈ Icc u (uCurve c Λ v)) :
      (∫ z in vCurve c Λ s..v, lapse (s,z)) ≤ B*(2*(n : ℝ))*max 1 K*|u| := by
    have hs0 : s < 0 := hs.2.trans_lt hb
    have hsp := abs_pos.mpr hs0.ne
    have hsu : |s| ≤ |u| := by
      rw [abs_of_neg hs0,abs_of_neg hp.2.1]
      linarith only [hs.1]
    have hcv := (xi_vCurve_le_iff_le_uCurve hce hΛ hs0 hv).2 hs.2
    have hSlice : MapsTo (fun z => (s,z)) (Icc (vCurve c Λ s) v)
        (regionIIBootXi c Λ uIn u v) := fun z hz =>
      Riixi300.mem_regionIIBootXi_of_segment hce hΛ hv hSelf hs hz
    have hModelCont : ContinuousOn (fun z : ℝ => B*|s|^(c^2)*|z|^(-c^2))
        (Icc (vCurve c Λ s) v) := by
      apply continuousOn_const.mul
      intro z hz
      exact (continuous_abs.continuousAt.rpow_const
        (Or.inl (abs_ne_zero.mpr (hz.2.trans_lt hv).ne))).continuousWithinAt
    have hCompare := intervalIntegral.integral_mono_on (μ := volume) hcv
      ((hContinuous.comp (continuousOn_const.prodMk continuousOn_id) hSlice).intervalIntegrable_of_Icc hcv)
      (hModelCont.intervalIntegrable_of_Icc hcv) (fun z hz => hLapse _ (hSlice hz))
    have hModel := (Riixi300.integral_abs_rpow_neg_le hq hq1 hcv hv).2
    have hAbs : |vCurve c Λ s| = Riid288.curveK c Λ*|s|^(c^2+2) := by
      rw [Riid288.vCurve_eq hq,abs_neg,abs_of_nonneg (by positivity)]
    have hExponent : c^2 + (c^2+2)*(1-c^2) = 2-(c^2)^2 := by ring
    have hPower : |s|^(2-(c^2)^2) ≤ |u| := by
      have hx : 1 ≤ 2-(c^2)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hq1.le) (by linarith only [hq] : 0 ≤ 1+c^2)]
      have hSmall : |s|^(2-(c^2)^2) ≤ |s| := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hsp (hsu.trans hu1) hx
      exact hSmall.trans hsu
    calc
      _ ≤ B*|s|^(c^2) * ∫ z in vCurve c Λ s..v, |z|^(-c^2) := by
        rw [← intervalIntegral.integral_const_mul]
        exact hCompare
      _ ≤ B*|s|^(c^2) * (|vCurve c Λ s|^(1-c^2)/(1-c^2)) :=
        mul_le_mul_of_nonneg_left hModel (by positivity)
      _ = B * (1-c^2)⁻¹ * (Riid288.curveK c Λ)^(1-c^2) * |s|^(2-(c^2)^2) := by
        rw [hAbs,Real.mul_rpow hK0.le (Real.rpow_nonneg hsp.le _),← Real.rpow_mul hsp.le,
          ← hExponent,Real.rpow_add hsp]
        ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hInv hB) hKpow
          (Real.rpow_nonneg hK0.le _) (by positivity)) hPower (by positivity) (by positivity)
  have hIntegral := intervalIntegral.integral_mono_on (μ := volume) hab (hCont.intervalIntegrable_of_Icc hab)
    intervalIntegrable_const hInner
  rw [intervalIntegral.integral_const,smul_eq_mul] at hIntegral
  refine hIntegral.trans ?_
  have hLength : uCurve c Λ v-u ≤ |u| := by
    rw [abs_of_neg hp.2.1]
    linarith only [hb]
  calc
    _ ≤ |u| * (B*(2*(n : ℝ))*max 1 K*|u|) := mul_le_mul_of_nonneg_right hLength (by positivity)
    _ = _ := by ring


/-- RR-64-B1 (RR-64-B §3.3 and arXiv v1 L.1657–1663): the scalar
bulk integral uses the actual real-index power chart on every closed
negative outgoing segment, with the exact positive Jacobian. -/
theorem rr64b1_realIndexBulkChart {c Λ eps uIn u v : ℝ} (hΛ : Λ < 0)
    (hq : 0 < (cEps c eps)^2) (hq1 : (cEps c eps)^2 < 1)
    (hp : (u,v) ∈ regionII (cEps c eps) Λ uIn)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (regionIIBootXi (cEps c eps) Λ uIn u v)) :
    let d := cEps c eps
    let m := firstStripIndex c eps
    let V := firstStripPowerV c eps
    (∫ s in u..uCurve d Λ v, ∫ z in vCurve d Λ s..v, f (s,z)) =
      ∫ s in u..uCurve d Λ v, ∫ W in V (vCurve d Λ s)..V v,
        (2*m*|W|^(2*m-1))*f (s,-|W|^(2*m)) := by
  intro d m V
  have hm : 0 < m := one_div_pos.mpr (by change 0 < 2*(1-(cEps c eps)^2); linarith only [hq1])
  have hChart := NonColl.l94Audit_realBulkChart hm (sq_pos_iff.mp hq) hΛ hp hf
  rw [(NonColl.l94Audit_realChartDiffeomorphism hm 1).leftInvOn hp.2.2.2] at hChart
  simpa only [V, m, NonColl.l94VChart, RiiX2.inverseVChart, firstStripPowerV] using hChart

end CriticalCollapse.RrChainD
