module

public import CriticalCollapse.Proofs.Rii283.BulkAssemble
public import CriticalCollapse.Proofs.Rii283.BulkLeading
public import CriticalCollapse.Proofs.Rii283.BulkPointwise
public import CriticalCollapse.Proofs.Rii283.BulkSourceGeometry

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

open Set MeasureTheory DoubleNull

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
the literal (u,v) bulk bound for arbitrary caller fields on the source bootstrap
extension, using the actual integrated approximate scalar and the literal A1/A2
energies of psi in (u,V). This fixed-c interface is uniform in every bootstrap
corner, error exponent, initial time and field after c and the source datum A
are fixed. The two-sign uniform interface is provided separately. -/
theorem bulkPhiProduct_fixedC (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ)
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      IsDoubleNullSolution 2 Λ RI Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      ∀ uTilde vTilde : ℝ, (uTilde, vTilde) ∈ R →
      let E := Riixi300.regionIIBoot c Λ uIn uTilde vTilde
      let S := RI ∪ E
      IsDoubleNullSolution 2 Λ S Ω2 r φ →
      ∀ p ∈ E, ∀ δ₁ δ₂ : ℝ,
      let V := coordV n p.2
      let D := regionIIRect n c Λ uIn p.1 V
      let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
      ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV D ψ (p.1, W) ^ 2) +
        (∫ t in p.1..uCurve c Λ (-|V| ^ (2 * n)),
          ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * partialV D ψ (t, W) ^ 2) ≤ |p.1| ^ δ₁) →
      (∀ W ∈ Icc (coordV n (vCurve c Λ p.1)) V,
        (∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU D ψ (t, W) ^ 2) ≤ |p.1| ^ δ₂) →
      (∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2,
        |partialU S φ (t, v') * partialV S φ (t, v')|) ≤
        C * (|p.1| ^ (alphaC c / (2 * c ^ 2)) + |p.1| ^ (1 + δ₂ / 2) +
          |p.1| ^ ((δ₁ + 2 - alphaC c) / 2) +
          |p.1| ^ ((δ₁ + δ₂ + 1 - c ^ 2 + 2 - alphaC c) / 2)) := by
  obtain ⟨_, hqhi, hq0, _⟩ := Eiib299.csq_bounds_of_eq hn hc
  have hcn : c ≠ 0 := by intro hz; simp [hz] at hq0
  have hn1 : 1 ≤ n := by omega
  obtain ⟨UL, hUL, L, hL, HL⟩ := scalar_leading_bounds_fixedC n hn c Λ hc hΛ A hA
  obtain ⟨UC, hUC, HC⟩ := scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  obtain ⟨K, hK, hVC⟩ := SmallB151.VC_eq_neg n hn1 c hc Λ hΛ
  obtain ⟨C, hC, HB⟩ := bulkPhiProduct_chart_of_bounds hn hc hΛ hK
    (sq_pos_of_pos (by linarith : 0 < L + 1)) hVC
  refine ⟨min UL UC, lt_min hUL hUC, C, hC, ?_⟩
  intro uIn huIn Ω2 r φ RI R θC φC φa hRI hdata uTilde vTilde hTilde E S hSol
    p hp δ₁ δ₂ V D ψ hA1 hA2
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith [huIn.1, min_le_left UL UC], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1, min_le_right UL UC], huIn.2⟩
  have hpP : (p.1, V) ∈ regionIIV n c Λ uIn := ⟨p, hp.1, rfl⟩
  have hp' := (SmallB151.regionIIV_iff hn1 c Λ uIn (p.1, V)).1 hpP
  rcases lt_or_eq_of_le hp'.2.2.1 with hnd | heq
  · have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hpP hnd
    have hD := hgeom.1
    have hnegV (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 :=
      ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq.1).2.2.2
    have hmapE : MapsTo (Eiib299.chartW n) D E := chart_rect_mapsTo_boot hn hc hΛ hTilde hp
    have hmapS : MapsTo (Eiib299.chartW n) D S := fun q hq => Or.inr (hmapE hq)
    have hmapR : MapsTo (Eiib299.chartW n) D R := fun q hq => (hmapE hq).1
    have hcurve := HC c hc uIn huC Ω2 r φ hdata
    obtain ⟨hθ, _⟩ := scalarApproxOnCurveC_trace_regularity hcn hΛ huIn.2 Ω2 r φ hRI hcurve
    have hφC2 : ContDiffOn ℝ 2 φC (Ico uIn 0) :=
      Duphia302.phiC_contDiffOn_two hcn RI φ hRI.2.2.2.2.1 (fun u hu =>
        (hcurve (u, vCurve c Λ u) (Riid288.mem_curveC_iff_vCurve.2 ⟨hu, rfl⟩)).1)
    have hφa2 : ContDiffOn ℝ 2 φa R :=
      Duphia302.phiA_contDiffOn_two hcn hqhi hΛ huIn.2 θC φC hθ hφC2
    have hR : UniqueDiffOn ℝ R := Phias301.regionII_uniqueDiffOn hcn hΛ
    have hw : Continuous (Eiib299.chartW n) := by unfold Eiib299.chartW; fun_prop
    have hj : Continuous (fun q : ℝ × ℝ => 2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) := by fun_prop
    let fU : ℝ × ℝ → ℝ := fun q => partialU S φ (Eiib299.chartW n q)
    let fV : ℝ × ℝ → ℝ := fun q =>
      (2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) * partialV S φ (Eiib299.chartW n q)
    have hfU : ContinuousOn fU D :=
      (contDiffOn_partialU (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.comp hw.continuousOn hmapS
    have hvφ : ContinuousOn (fun q => partialV S φ (Eiib299.chartW n q)) D :=
      (contDiffOn_partialV (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.comp hw.continuousOn hmapS
    have hfV : ContinuousOn fV D := hj.continuousOn.mul hvφ
    have hUa : ContinuousOn (fun q => partialU R φa (Eiib299.chartW n q)) D :=
      (contDiffOn_partialU (n := 1) hφa2 hR).continuousOn.comp hw.continuousOn hmapR
    have hVa : ContinuousOn (fun q => partialV R φa (Eiib299.chartW n q)) D :=
      (contDiffOn_partialV (n := 1) hφa2 hR).continuousOn.comp hw.continuousOn hmapR
    have hchain (q : ℝ × ℝ) (hq : q ∈ D) := Eiib299.partials_pullback_sub (hD q hq)
      (hnegV q hq) hmapS hmapR
      (hSol.2.2.2.2.1.differentiableOn (by norm_num) _ (hmapS hq))
      (hφa2.differentiableOn (by norm_num) _ (hmapR hq))
    have heU : ContinuousOn (partialU D ψ) D := (hfU.sub hUa).congr (fun q hq => (hchain q hq).1)
    have heV : ContinuousOn (partialV D ψ) D :=
      (hj.continuousOn.mul (hvφ.sub hVa)).congr (fun q hq => (hchain q hq).2)
    have hleading := HL uIn huL Ω2 r φ hRI hdata
    have hpoint (q : ℝ × ℝ) (hq : q ∈ D) :
        |fU q * fV q| ≤ (L + 1) ^ 2 *
          (|q.1| ^ (-(3 / 2 : ℝ)) * |q.2| ^ ((n : ℝ) - 1) +
            |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ ((n : ℝ) - 1) * |partialU D ψ q| +
            |q.1| ^ (-(1 : ℝ)) * |partialV D ψ q| + |partialU D ψ q * partialV D ψ q|) := by
      obtain ⟨hdu, hdv⟩ := hleading _ (hmapR hq)
      have hback : coordV n (Eiib299.chartW n q).2 = q.2 :=
        SmallB151.coordV_negPow hn1 (hnegV q hq).le
      have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
        push_cast
        rfl
      have hdu' : |fU q - partialU D ψ q| ≤ L * |q.1| ^ (-(1 : ℝ)) := by
        rw [(hchain q hq).1]
        dsimp [fU]
        simpa only [sub_sub_cancel, Eiib299.chartW] using hdu
      have hdv' : |fV q - partialV D ψ q| ≤
          L * (|q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ ((n : ℝ) - 1)) := by
        rw [(hchain q hq).2]
        dsimp [fV]
        have hid (j x y : ℝ) : j * x - j * (x - y) = j * y := by ring
        rw [hid]
        simpa only [Eiib299.chartW, SmallB151.coordV_negPow hn1 (hnegV q hq).le,
          ← hcast, Real.rpow_natCast] using hdv
      exact source_product_majorant (hgeom.2.2.1 q hq) hL.le hdu' hdv'
    have hA1bulk : (∫ t in p.1..uCurve c Λ (-|V| ^ (2 * n)),
        ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * partialV D ψ (t, W) ^ 2) ≤ |p.1| ^ δ₁ := by
      have hflux : 0 ≤ ∫ W in coordV n (vCurve c Λ p.1)..V, partialV D ψ (p.1, W) ^ 2 :=
        intervalIntegral.integral_nonneg hnd.le (fun _ _ => sq_nonneg _)
      linarith only [hA1, hflux]
    have HBp := HB uIn p.1 V δ₁ δ₂ hpP fU fV (partialU D ψ) (partialV D ψ)
      hfU hfV heU heV hpoint hA1bulk hA2
    have hφcont : ContinuousOn (fun q => |partialU S φ q * partialV S φ q|) E :=
      (((contDiffOn_partialU (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mul
        (contDiffOn_partialV (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn).abs).mono subset_union_right
    rw [bulk_integral_chart hn hc hΛ hp.1
      (hφcont.mono (sourceBoot_subset hcn hΛ hTilde hp))]
    convert HBp using 1
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro W hW
    have hj0 : 0 ≤ 2 * (n : ℝ) * |W| ^ (2 * n - 1) := by positivity
    dsimp [fU, fV, Eiib299.chartW]
    rw [show partialU S φ (t, -|W| ^ (2 * n)) *
      (2 * (n : ℝ) * |W| ^ (2 * n - 1) * partialV S φ (t, -|W| ^ (2 * n))) =
      (2 * (n : ℝ) * |W| ^ (2 * n - 1)) *
        (partialU S φ (t, -|W| ^ (2 * n)) * partialV S φ (t, -|W| ^ (2 * n))) by ring,
      abs_mul (2 * (n : ℝ) * |W| ^ (2 * n - 1)) _, abs_of_nonneg hj0]
  · have hback := SmallB151.VC_uC n hn1 hq0.ne' hΛ.ne hp'.2.2.2.le
    have hz0 : uCurve c Λ (-|V| ^ (2 * n)) ≤ 0 := SmallB151.uCurve_nonpos _ _ _
    have hz : uCurve c Λ (-|V| ^ (2 * n)) = p.1 :=
      (SmallB151.VC_strictMonoOn hn hc hΛ).injOn hz0 hp'.2.1.le (hback.trans heq.symm)
    have hz' : uCurve c Λ p.2 = p.1 := by
      simpa only [V, SmallB151.negPow_coordV hn1 hp.1.2.2.2.le] using hz
    rw [hz', intervalIntegral.integral_same]
    positivity

end CriticalCollapse.Rii283.Bulk
