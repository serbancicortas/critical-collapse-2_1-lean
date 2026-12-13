module

public import CriticalCollapse.Proofs.NonColl.RealJEstimate
public import CriticalCollapse.Proofs.NonColl.RealEnergyIdentity

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull Rii283 Riixi300 RiiX2 Duphia302

/-- Graph node L94-AUDIT (L1294-CLOSE §3.3, source L.1480–1491).
The unweighted difference equation and both signed energy balances hold on
the real bootstrap triangle. Its error uses derivatives of the true and
approximate fields on their respective source domains. -/
theorem l94Audit_realBootstrapWave {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let RI := regionI c Λ uIn
      let E := regionIIBoot c Λ uIn uTilde vTilde
      let D := RI ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ p ∈ E, vCurve c Λ p.1 < p.2 →
        let R := regionII c Λ uIn
        let B := regionIIUVRect c Λ uIn p.1 p.2
        let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' B
        let θC := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
          partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
        let φC := fun u => φ (u,vCurve c Λ u)
        let φa := phiA c Λ θC φC
        let w := fun q : ℝ × ℝ => (q.1,inverseVChart m q.2)
        let ψ := fun q => φ (w q) - φa (w q)
        let κ := m * (4 : ℝ) ^ (-2 * c ^ 2) * |Λ| / (c ^ 2 + 2)
        let Fa := fun q : ℝ × ℝ =>
          2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
            (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
        let Err := fun q : ℝ × ℝ =>
          -Fa q - ((r q)⁻¹ * partialU D r q - (-q.1 / 2)⁻¹ * (-(1 / 2))) * partialV D φ q -
            ((r q)⁻¹ * partialV D r q - (-q.1 / 2)⁻¹ * dvRA c Λ q) * partialU D φ q
        let a := fun t => l94VChart m (vCurve c Λ t)
        let b := fun W => uCurve c Λ (inverseVChart m W)
        let V := l94VChart m p.2
        UniqueDiffOn ℝ S ∧ S ⊆ closure (interior S) ∧ ContDiffOn ℝ 2 ψ S ∧
          (∀ q ∈ S,
            2 * partialU S (partialV S ψ) q - |q.1|⁻¹ * partialV S ψ q +
              (2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) + κ * |q.1| ^ (c ^ 2 + 1)) * partialU S ψ q =
            (2 * m * |q.2| ^ (2 * m - 1)) * Err (w q)) ∧
          (∫ W in a p.1..V, (partialV S ψ (p.1,W) ^ 2 - partialV S ψ (b W,W) ^ 2)) =
            (∫ W in a p.1..V, ∫ t in p.1..b W,
              -|t|⁻¹ * partialV S ψ (t,W) ^ 2 +
                κ * |t| ^ (c ^ 2 + 1) * partialU S ψ (t,W) * partialV S ψ (t,W) +
                2 * m * |t|⁻¹ * |W| ^ (2 * m - 1) * partialU S ψ (t,W) * partialV S ψ (t,W) -
                2 * m * |W| ^ (2 * m - 1) * Err (w (t,W)) * partialV S ψ (t,W)) ∧
          (∫ t in p.1..b V, (|t| ^ (c ^ 2) * partialU S ψ (t,V) ^ 2 -
              |t| ^ (c ^ 2) * partialU S ψ (t,a t) ^ 2)) =
            (∫ t in p.1..b V, ∫ W in a t..V,
              -(κ * |t| ^ (2 * c ^ 2 + 1) + 2 * m * |t| ^ (c ^ 2 - 1) * |W| ^ (2 * m - 1)) *
                  partialU S ψ (t,W) ^ 2 +
                |t| ^ (c ^ 2 - 1) * partialU S ψ (t,W) * partialV S ψ (t,W) +
                2 * m * |t| ^ (c ^ 2) * |W| ^ (2 * m - 1) * Err (w (t,W)) * partialU S ψ (t,W)) := by
  intro m
  obtain ⟨_, hm, _, hcn⟩ := l94Audit_sourceParameters hc hc1
  obtain ⟨UP, hUP, gl, _, gh, _, dl, _, dh, _, Cr, _, Cu, _, HP⟩ :=
    l94Audit_realPreliminary hc hc1 hΛ A hA
  obtain ⟨UC, hUC, HC⟩ := l94Audit_realCurvePositive hc hc1 hΛ A hA
  let UR := Riabc272.bootstrapThreshold Λ (c ^ 2) (Riid288.curveK c Λ)
  have hUR : 0 < UR := Riabc272.riaBc_threshold_positive hΛ hc hc1 (Riid288.curveK_pos c hΛ)
  let U := min UR (min UP UC)
  refine ⟨U, lt_min hUR (lt_min hUP hUC), ?_⟩
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde RI E D hSol hData hBoot p hp hwidth R B S θC φC φa w ψ κ Fa Err a b V
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith only [huIn.1, min_le_left UR (min UP UC)], huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by
    linarith only [huIn.1, (min_le_right UR (min UP UC)).trans (min_le_left UP UC)], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by
    linarith only [huIn.1, (min_le_right UR (min UP UC)).trans (min_le_right UP UC)], huIn.2⟩
  have hcut : |uIn| ≤ UR := by rw [abs_of_neg huIn.2]; linarith only [huR.1]
  have hRId : UniqueDiffOn ℝ RI := R1fu287.regionI_uniqueDiffOn hΛ hc hc1 huIn.2 hcut
  have hsolRI := Model2.isDoubleNullSolution_mono hSol subset_union_left hRId
  have hcurve := HC uIn huC Ω2 r φ hData
  have hd := Xi.hasCurveCData_extension hSol hRId subset_union_left (fun q hq => (hcurve q hq).1) hData
  have hBR : B ⊆ R := fun _ hq => hq.1
  have hBE : B ⊆ E := by
    dsimp only [B]
    rw [regionIIUVRect_eq_sourceSet]
    exact Bulk.sourceBoot_subset hcn hΛ hTilde hp
  have hBD : B ⊆ D := fun _ hq => Or.inr (hBE hq)
  have hr : ∀ q ∈ B, 0 < r q := by
    intro q hq
    have hcq : (q.1,vCurve c Λ q.1) ∈ curveC c Λ uIn :=
      Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hq.1.1,hq.1.2.1⟩,rfl⟩
    have hqv := (Riid288.curveC_mem_regionI hΛ hc hc1 huR hcq).2.2.2.2.1
    have hlo := (HP uIn huP p.1 p.2 hp.1 D Ω2 r φ hBD hSol hd
      (fun z hz => by simpa only [Real.rpow_two] using (hBoot z (hBE hz)).1)
      (fun z hz => (hBoot z (hBE hz)).2) q hq).2.2.2.2.2.2
    exact (div_pos (sub_pos.mpr (hqv.trans_le hq.1.2.2.1)) (by norm_num)).trans_le hlo
  let χ := l94Audit_realChartDiffeomorphism hm 1
  have hpR : p ∈ R := hp.1
  obtain ⟨hu, hV, hneg, hvert, hhor, hS⟩ := l94Audit_realTriangle hc hc1 hΛ hpR
  have hS' := hS (χ.strictMonoOn (vCurve_neg_of_neg hcn hΛ hpR.2.1) hpR.2.2.2 hwidth)
  have hι : IsIncrDiffeoOn 1 id id (univ : Set ℝ) univ := by
    refine ⟨ordConnected_univ, ordConnected_univ,
      ⟨0,mem_univ _,1,mem_univ _,by norm_num⟩,
      fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => rfl,
      fun _ _ => rfl,contDiffOn_id,contDiffOn_id,?_⟩
    intro x _ y _ hxy
    exact hxy
  have hChart : IsNullReparam 1 id id (l94VChart m) (inverseVChart m) univ univ
      (Iio 0) (Iio 0) B S := ⟨hι,χ,fun _ hq => ⟨mem_univ _,hq.1.2.2.2⟩,rfl⟩
  have hB := hChart.symm.uniqueDiffOn_image (by norm_num) hS'
  have hwB : MapsTo w S B := fun q hq => (hChart.mem hq).1
  have hwD : MapsTo w S D := fun _ hq => hBD (hwB hq)
  have hwR : MapsTo w S R := fun _ hq => hBR (hwB hq)
  have hsolB := Model2.isDoubleNullSolution_mono hSol hBD hB
  obtain ⟨hθ,_⟩ := scalarApproxOnCurveC_trace_regularity hcn hΛ huIn.2 Ω2 r φ hsolRI hcurve
  have hφC := phiC_contDiffOn_two hcn RI φ hsolRI.2.2.2.2.1
    (fun u hu => (hcurve _ (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu,rfl⟩)).1)
  have ha := phiA_contDiffOn_two hcn hc1 hΛ huIn.2 θC φC hθ hφC
  have hRa := Phias301.regionII_uniqueDiffOn (uIn := uIn) hcn hΛ
  have hBa : ContDiffOn ℝ 2 φa B := ha.mono hBR
  have hBaV := contDiffOn_partialV (n := 1) hBa hB
  have hw : ContDiffOn ℝ 2 w S := contDiffOn_fst.prodMk
    (((l94Audit_inverseSmooth m).of_le (by simp)).comp contDiffOn_snd (fun q hq => (hneg q hq).2))
  have hψ : ContDiffOn ℝ 2 ψ S := (hSol.2.2.2.2.1.comp hw hwD).sub (ha.comp hw hwR)
  have hAeqV : EqOn (partialV B φa) (partialV R φa) B := fun q hq =>
    Model2.partialV_subset hBR hB hq (ha.differentiableOn (by norm_num) q (hBR hq))
  have hwave (z : ℝ × ℝ) (hz : z ∈ S) :
      2 * partialU S (partialV S ψ) z - |z.1|⁻¹ * partialV S ψ z +
        (2 * m * |z.1|⁻¹ * |z.2| ^ (2 * m - 1) + κ * |z.1| ^ (c ^ 2 + 1)) * partialU S ψ z =
        (2 * m * |z.2| ^ (2 * m - 1)) * Err (w z) := by
    have hzB := hwB hz
    have hzD := hwD hz
    have hzR := hwR hz
    have hAeqU := Model2.partialU_subset hBR hB hzB (ha.differentiableOn (by norm_num) _ hzR)
    have hAeqUV : partialU B (partialV B φa) (w z) = partialU R (partialV R φa) (w z) := by
      rw [partialU_congr hAeqV hzB]
      exact Model2.partialU_subset hBR hB hzB (differentiableWithinAt_partialV ha hRa hzR)
    have hφd := hSol.2.2.2.2.1.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0) _ hzD
    have hrd := hSol.2.2.2.1.differentiableOn (by norm_num : ((2 + 1 : ℕ) : WithTop ℕ∞) ≠ 0) _ hzD
    have eU := Model2.partialU_subset hBD hB hzB hφd
    have eV := Model2.partialV_subset hBD hB hzB hφd
    have erU := Model2.partialU_subset hBD hB hzB hrd
    have erV := Model2.partialV_subset hBD hB hzB hrd
    have heq := l94Audit_realWeightedWave hc hc1 hsolB (hBa.of_le (by norm_num)) hBaV hS'
      (fun q hq => (hneg q hq).1) (fun q hq => (hneg q hq).2) hwB z hz
    apply mul_left_cancel₀ (hr _ hzB).ne'
    dsimp only [] at heq
    rw [hAeqUV, hAeqV hzB, hAeqU, eU, eV, erU, erV] at heq
    exact heq
  have hint := l94Audit_realTriangleInterior hc hc1 hΛ hpR hwidth
  refine ⟨hS',hint,hψ,hwave,?_,?_⟩
  · exact (l94Audit_realEnergyDV m c κ ψ (Err ∘ w) hS' hψ hwave).2 p.1 V b a (by
      intro W hW t ht
      rw [uIcc_of_le hV] at hW
      rw [uIcc_of_le (hhor W hW).1] at ht
      exact (hhor W hW).2.2 t ht)
  · exact (l94Audit_realEnergyDu m c κ ψ (Err ∘ w) hS' hint (fun q hq => (hneg q hq).1) hψ hwave).2
      p.1 V b a (by
        intro t ht W hW
        rw [uIcc_of_le hu] at ht
        rw [uIcc_of_le (hvert t ht).2.1] at hW
        exact (hvert t ht).2.2 W hW)

end CriticalCollapse.NonColl
