module

public import CriticalCollapse.Proofs.NonColl.RealScalarOutgoing
public import CriticalCollapse.Proofs.NonColl.RealScalarForcing
public import CriticalCollapse.Proofs.Rii283.DuLeadingAdapter

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Duphia302 Rii283.DuLeading

/-- Real-parameter approximate theta transport for both signs of the scalar parameter
(source L.1428–1430). -/
private theorem realThetaTransport {c Λ uIn : ℝ} (hc : c ≠ 0) (hc1 : c ^ 2 < 1)
    (hΛ : Λ < 0) (θC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0)) :
    let R := regionII c Λ uIn
    ContDiffOn ℝ 1 (thetaA c Λ θC) R ∧
    ∀ p ∈ R, partialU R (thetaA c Λ θC) p =
      -(Λ / 2) * (-p.1 / 2) * gammaA c Λ p * thetaA c Λ θC p := by
  have hV : vCurve |c| Λ = vCurve c Λ := Rii283.vCurve_abs_parameter c Λ
  have hR : regionII |c| Λ uIn = regionII c Λ uIn := Rii283.regionII_abs_parameter c Λ uIn
  have hA : thetaA |c| Λ θC = thetaA c Λ θC :=
    (Phia285.approximation_square_parameter (Λ := Λ) (uIn := uIn) (sq_abs c) θC (fun _ => 0)).2.2.2.1
  have hG : gammaA |c| Λ = gammaA c Λ := by
    funext p
    simp only [gammaA, alphaC, uCurve, zC, sq_abs]
  obtain ⟨hsm, _, heq⟩ := Rii295.thetaA_contDiffOn_and_transport_arbitraryC
    (abs_pos.mpr hc) (by simpa only [sq_abs] using hc1) hΛ θC
    (uIn := uIn) (by rwa [hV])
  rw [hR, hA] at hsm
  rw [hR, hA, hG] at heq
  exact ⟨hsm, heq⟩

/-- Graph node L94-AUDIT (L1294-CLOSE §2, source L.1449 and L.1459–1468):
from actual Region I data derive both scalar leading terms and the mixed
derivative estimate throughout the negative-v part of Region II. -/
theorem l94Audit_realScalarLeading {c Λ : ℝ}
    (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        let RI := regionI c Λ uIn
        let R := regionII c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        let φa := phiA c Λ θC φC
        IsDoubleNullSolution 2 Λ RI Ω2 r φ →
        HasCurveCData c Λ uIn RI A Ω2 r φ →
        ∀ p ∈ R,
          |partialV R (partialU R φa) p| ≤
            C * (|p.1| ^ (-(3 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) ∧
          (∃ eV : ℝ, |eV| ≤ C * |p.1| ^ (2 - alphaC c) ∧
            partialV R φa p = c / Real.sqrt (p.1 * p.2) * (1 + eV)) ∧
          ∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
            partialU R φa p = c / |p.1| * (1 + e) := by
  have hc_ne : c ≠ 0 := by
    intro hz
    norm_num [hz] at hc1
  let K := Riid288.curveK c Λ
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  obtain ⟨U_v, hU_v, C_v, hC_v, H_v⟩ := l94Audit_realScalarOutgoing hc1 hc2 hΛ A hA
  obtain ⟨U_f, hU_f, C_f, hC_f, H_f⟩ := l94Audit_realScalarForcing hc_ne hc2 hΛ
  obtain ⟨U_sc, hU_sc, C_sc, hC_sc, H_sc⟩ := l94Audit_realScalarCurve hc1 hc2 hΛ A hA
  obtain ⟨U_ci, hU_ci, H_ci⟩ := l94Audit_realCurvePositive hc1 hc2 hΛ A hA
  let U_m := min U_v U_f
  have hU_m : 0 < U_m := lt_min hU_v hU_f
  let C_mix := (C_f + 1) * (1 + C_v) / 2
  have hC_mix : 0 < C_mix := by dsimp [C_mix]; positivity
  let C_bd := C_sc * (1 + A + Real.sqrt K) + (A + Real.sqrt K)
  have hC_bd : 0 < C_bd := by dsimp [C_bd]; positivity
  let C_du := 2 * (2 * C_mix * Real.sqrt K + C_bd)
  have hC_du : 0 < C_du := by dsimp [C_du]; positivity
  let U := min 1 (min U_m (min U_sc U_ci))
  let C := max C_v (max C_mix C_du)
  have hU : 0 < U := lt_min one_pos (lt_min hU_m (lt_min hU_sc hU_ci))
  have hC : 0 < C := lt_max_of_lt_left hC_v
  refine ⟨U, hU, C, hC, ?_⟩
  intro uIn huIn Ω2 r φ RI R θC φC φa hsol hdata p hp
  have hu_m : uIn ∈ Ico (-U_m) 0 :=
    ⟨by linarith [huIn.1, min_le_right 1 (min U_m (min U_sc U_ci)),
      min_le_left U_m (min U_sc U_ci)], huIn.2⟩
  have hu_sc : uIn ∈ Ico (-U_sc) 0 :=
    ⟨by linarith [huIn.1, min_le_right 1 (min U_m (min U_sc U_ci)),
      min_le_right U_m (min U_sc U_ci), min_le_left U_sc U_ci], huIn.2⟩
  have hu_ci : uIn ∈ Ico (-U_ci) 0 :=
    ⟨by linarith [huIn.1, min_le_right 1 (min U_m (min U_sc U_ci)),
      min_le_right U_m (min U_sc U_ci), min_le_right U_sc U_ci], huIn.2⟩
  have hcurve := H_ci uIn hu_ci Ω2 r φ hdata
  obtain ⟨hθ, _⟩ := Rii283.scalarApproxOnCurveC_trace_regularity hc_ne hΛ huIn.2 Ω2 r φ hsol hcurve
  have hmap : MapsTo (fun u : ℝ => (u, vCurve c Λ u)) (Ico uIn 0) RI := by
    intro u hu
    exact (hcurve _ (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩)).1
  have hφ2 : ContDiffOn ℝ 2 φC (Ico uIn 0) :=
    phiC_contDiffOn_two hc_ne RI φ hsol.2.2.2.2.1 hmap
  have htraces := Phia285.sourceTraces_of_curveData hc_ne hΛ huIn.2 Ω2 r φ θC hdata
    (fun _ _ => rfl)
  have hu_v : uIn ∈ Ico (-U_v) 0 := ⟨by linarith [hu_m.1, min_le_left U_v U_f], hu_m.2⟩
  have hu_f : uIn ∈ Ico (-U_f) 0 := ⟨by linarith [hu_m.1, min_le_right U_v U_f], hu_m.2⟩
  have hφ1 : ContDiffOn ℝ 1 φC (Ico uIn 0) := hφ2.of_le (by norm_num)
  have hV := H_v uIn hu_v θC φC hθ hφ1
    (fun v => r (uCurve c Λ v, v)) (fun v => partialV RI r (uCurve c Λ v, v))
    (fun v => partialV RI φ (uCurve c Λ v, v)) htraces
  have hVeq := (l94Audit_realScalarRegularity hc_ne hc2 hΛ huIn.2 θC φC hθ hφ1).2
  obtain ⟨hθsm, hθtransport⟩ := realThetaTransport hc_ne hc2 hΛ θC (uIn := uIn) hθ
  have hF := H_f uIn hu_f θC φa hθsm hθtransport hVeq
  have hmix_all (x : ℝ × ℝ) (hx : x ∈ R) :
      |partialV R (partialU R φa) x| ≤
        C_mix * (|x.1| ^ (-(3 / 2 : ℝ)) * |x.2| ^ (-(1 / 2 : ℝ))) := by
    have hx1 : |x.1| ≤ 1 := by
      rw [abs_of_neg hx.2.1]
      linarith [hx.1, huIn.1, min_le_left 1 (min U_m (min U_sc U_ci))]
    have hcomm := phiA_mixed_partial_comm hc_ne hc2 hΛ huIn.2 θC φC hθ hφ2 hx
    exact mixed_partial_bound_of_fa_and_dv hc2 hC_f.le hC_v.le hx.2.1 hx.2.2.2 hx1
      hcomm (hF x hx).2.2 (hV x hx)
  have hM₁ : C_mix ≤ C := (le_max_left C_mix C_du).trans (le_max_right C_v _)
  have hM₂ : C_du ≤ C := (le_max_right C_mix C_du).trans (le_max_right C_v _)
  obtain ⟨eV, heV, hVlead⟩ := hV p hp
  refine ⟨(hmix_all p hp).trans (mul_le_mul_of_nonneg_right hM₁ (by positivity)),
    ⟨eV, heV.trans (mul_le_mul_of_nonneg_right (le_max_left C_v _) (by positivity)), hVlead⟩, ?_⟩
  rcases p with ⟨u, v⟩
  have hu : u ∈ Ico uIn 0 := ⟨hp.1, hp.2.1⟩
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    linarith [hp.1, huIn.1, min_le_left 1 (min U_m (min U_sc U_ci))]
  have hftc := phiA_partialU_ftc hc_ne hc2 hΛ huIn.2 θC φC hθ hφ2 hp
  have hmix_seg : ∀ v' ∈ Icc (vCurve c Λ u) v,
      |partialV R (partialU R φa) (u, v')| ≤
        C_mix * (|u| ^ (-(3 / 2 : ℝ)) * |v'| ^ (-(1 / 2 : ℝ))) := by
    intro v' hv'
    exact hmix_all (u, v') ⟨hp.1, hp.2.1, hv'.1, hv'.2.trans_lt hp.2.2.2⟩
  have hsc := H_sc uIn hu_sc Ω2 r φ hsol hdata
  have hpt_C : (u, vCurve c Λ u) ∈ curveC c Λ uIn :=
    Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩
  have hsc_u := (hsc.2 (u, vCurve c Λ u) hpt_C).2
  obtain ⟨hdu_err, hdu_bd⟩ := du_phi_curveC_error hc_ne hc1 hc2 hΛ hA.le hdata hu hu1
  have hbd_u : |partialU R φa (u, vCurve c Λ u) - (c / |u|)| ≤ C_bd * |u| ^ (1 - alphaC c) := by
    have hsplit : partialU R φa (u, vCurve c Λ u) - c / |u| =
        (partialU R φa (u, vCurve c Λ u) - partialU RI φ (u, vCurve c Λ u)) +
          (partialU RI φ (u, vCurve c Λ u) - c / |u|) := by ring
    have hpow_m1 : |u|⁻¹ * |u| ^ (2 - alphaC c) = |u| ^ (1 - alphaC c) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (abs_pos.mpr hp.2.1.ne)]
      congr 1; ring
    have hsc_scaled : C_sc * |partialU RI φ (u, vCurve c Λ u)| * |u| ^ (2 - alphaC c) ≤
        C_sc * (1 + A + Real.sqrt K) * |u| ^ (1 - alphaC c) := by
      calc C_sc * |partialU RI φ (u, vCurve c Λ u)| * |u| ^ (2 - alphaC c)
          ≤ C_sc * ((1 + A + Real.sqrt (Riid288.curveK c Λ)) * |u|⁻¹) * |u| ^ (2 - alphaC c) := by
              gcongr
        _ = C_sc * (1 + A + Real.sqrt K) * (|u|⁻¹ * |u| ^ (2 - alphaC c)) := by
              ring
        _ = C_sc * (1 + A + Real.sqrt K) * |u| ^ (1 - alphaC c) := by rw [hpow_m1]
    rw [hsplit]
    calc |partialU R φa (u, vCurve c Λ u) - partialU RI φ (u, vCurve c Λ u) +
            (partialU RI φ (u, vCurve c Λ u) - (c / |u|))|
        ≤ |partialU R φa (u, vCurve c Λ u) - partialU RI φ (u, vCurve c Λ u)| +
            |partialU RI φ (u, vCurve c Λ u) - (c / |u|)| := abs_add_le _ _
      _ ≤ C_sc * |partialU RI φ (u, vCurve c Λ u)| * |u| ^ (2 - alphaC c) +
            (A + Real.sqrt (Riid288.curveK c Λ)) * |u| ^ (1 - alphaC c) :=
            add_le_add hsc_u hdu_err
      _ ≤ C_sc * (1 + A + Real.sqrt K) * |u| ^ (1 - alphaC c) +
            (A + Real.sqrt K) * |u| ^ (1 - alphaC c) := by
            exact add_le_add hsc_scaled le_rfl
      _ = C_bd * |u| ^ (1 - alphaC c) := by dsimp [C_bd]; ring
  obtain ⟨e, he, hdu_eq⟩ := duPhiA_asymptotic_of_mixed_bound_and_boundary hc1 hc2 hΛ
    hC_mix.le hC_bd.le hp hu1 hftc hmix_seg hbd_u
  exact ⟨e, he.trans (mul_le_mul_of_nonneg_right hM₂ (by positivity)), hdu_eq⟩

end CriticalCollapse.NonColl
