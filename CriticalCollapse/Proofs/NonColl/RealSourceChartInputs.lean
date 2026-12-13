module

public import CriticalCollapse.Proofs.NonColl.RealRadiusCoefficients
public import CriticalCollapse.Proofs.NonColl.RealScalarBounds
public import CriticalCollapse.Proofs.NonColl.RealFaEstimate
public import CriticalCollapse.Proofs.NonColl.RealBootstrapWave

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull Rii283 Riixi300 Duphia302

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4; source L.1638–1675):
all five weighted physical error ingredients and their continuity on each
actual real bootstrap triangle, derived from source data and bootstrap bounds.
The standing constant A precedes every cutoff and comparison constant. -/
theorem l94Audit_realSourceChartInputs {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ U > 0, ∃ L > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let RI := regionI c Λ uIn
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := RI ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let w := fun p : ℝ × ℝ => (p.1,RiiX2.inverseVChart m p.2)
      let ψ := fun q : ℝ × ℝ => φ (w q) - φa (w q)
      let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
      let b : ℝ → ℝ := fun W => uCurve c Λ (RiiX2.inverseVChart m W)
      ∀ δ₁ δ₂ : ℝ, 2 - alphaC c < δ₁ → 0 < δ₂ →
      (∀ p ∈ E,
        let V := l94VChart m p.2
        let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' Rii283.regionIIUVRect c Λ uIn p.1 p.2
        ((∫ W in a p.1..V, partialV S ψ (p.1,W) ^ 2) +
          (∫ t in p.1..b V, ∫ W in a t..V, |t|⁻¹ * partialV S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (a p.1) V, (∫ t in p.1..b W, |t| ^ (c ^ 2) * partialU S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₂)) →
      ∀ p ∈ E,
      let P := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' regionIIUVRect c Λ uIn p.1 p.2
      let R := regionII c Λ uIn
      let Fa := fun q : ℝ × ℝ =>
        2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
          (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
      let ρ := fun q : ℝ × ℝ => |q.2| ^ (2 * m - 1)
      let F := fun q => ρ q * Fa (w q)
      let aR := fun q => (r (w q))⁻¹ * partialU D r (w q) - (-(w q).1 / 2)⁻¹ * (-(1 / 2))
      let bR := fun q => ρ q * ((r (w q))⁻¹ * partialV D r (w q) - (-(w q).1 / 2)⁻¹ * dvRA c Λ (w q))
      let θ := fun q => 2 * m * ρ q * partialV R φa (w q)
      let η := fun q => partialU R φa (w q)
      ContinuousOn F P ∧ ContinuousOn aR P ∧ ContinuousOn bR P ∧
      ContinuousOn θ P ∧ ContinuousOn η P ∧
      (∀ q ∈ P,
        |F q| ≤ L * (|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ (m - 1) + |q.1| ^ (c ^ 2)) ∧
        |aR q| ≤ L * |q.1| ^ (c ^ 2) ∧
        |bR q| ≤ L * |q.1| ^ (1 - alphaC c) * (|q.2| ^ (2 * m - 1) + |q.1| ^ (c ^ 2 + 2)) ∧
        |θ q| ≤ L * |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (m - 1) ∧
        |η q| ≤ L * |q.1| ^ (-1 : ℝ)) := by
  intro m
  obtain ⟨_,hm,hrel,hcn⟩ := l94Audit_sourceParameters hc hc1
  obtain ⟨UK,hUK,CK,hCK,HK⟩ := l94Audit_realRadiusCoefficients hc hc1 hΛ A hA
  obtain ⟨US,hUS,CS,hCS,HS⟩ := l94Audit_realScalarBounds hc hc1 hΛ A hA
  obtain ⟨UF,hUF,CF,hCF,HF⟩ := l94Audit_realFaEstimate hc hc1 hΛ A hA
  obtain ⟨UC,hUC,HC⟩ := l94Audit_realCurvePositive hc hc1 hΛ A hA
  obtain ⟨UP,hUP,gl,_,gh,_,dl,_,dh,_,Cr,hCr,Cu,_,HP⟩ := l94Audit_realPreliminary hc hc1 hΛ A hA
  obtain ⟨UL,hUL,HL⟩ := Riia291.radius_lower_uniform (c ^ 2) Cr (by nlinarith [sq_nonneg c]) hCr
  let UR := Riabc272.bootstrapThreshold Λ (c ^ 2) (Riid288.curveK c Λ)
  have hUR : 0 < UR := Riabc272.riaBc_threshold_positive hΛ hc hc1 (Riid288.curveK_pos c hΛ)
  let L := CF + CK + CS + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hFK : CF ≤ L ∧ CK ≤ L ∧ CS ≤ L := by dsimp [L]; constructor; linarith; constructor <;> linarith
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [UK,US,UF,UC,UP,UL,UR] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,L,hL,?_⟩
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde RI E D hSol hDataRI hBoot θC φC φa w ψ a b δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have huK : uIn ∈ Ico (-UK) 0 := ⟨by linarith [huIn.1,HU UK (by simp)],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,HU US (by simp)],huIn.2⟩
  have huF : uIn ∈ Ico (-UF) 0 := ⟨by linarith [huIn.1,HU UF (by simp)],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,HU UP (by simp)],huIn.2⟩
  have hcut : |uIn| ≤ UR := by rw [abs_of_neg huIn.2]; linarith [huIn.1,HU UR (by simp)]
  have hRI : UniqueDiffOn ℝ RI := R1fu287.regionI_uniqueDiffOn hΛ hc hc1 huIn.2 hcut
  have hsolRI := Model2.isDoubleNullSolution_mono hSol subset_union_left hRI
  have hcurve := HC uIn huC Ω2 r φ hDataRI
  have hData := Rii283.Xi.hasCurveCData_extension hSol hRI subset_union_left
    (fun q hq => (hcurve q hq).1) hDataRI
  have hsub : regionIIUVRect c Λ uIn uTilde vTilde ⊆ D := by
    rw [regionIIUVRect_eq_sourceSet]; exact subset_union_right
  have hPre := HP uIn huP uTilde vTilde hTilde D Ω2 r φ hsub hSol hData
    (fun q hq => by rw [regionIIUVRect_eq_sourceSet] at hq; simpa only [Real.rpow_two] using (hBoot q hq).1)
    (fun q hq => by rw [regionIIUVRect_eq_sourceSet] at hq; exact (hBoot q hq).2)
  have hK := HK uIn huK Ω2 r φ uTilde vTilde hTilde hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have hSc := HS uIn huS Ω2 r φ hsolRI hDataRI
  have hFa := HF uIn huF Ω2 r φ hsolRI hDataRI
  obtain ⟨hθC,_⟩ := scalarApproxOnCurveC_trace_regularity hcn hΛ huIn.2 Ω2 r φ hsolRI hcurve
  have hφC := phiC_contDiffOn_two hcn RI φ hsolRI.2.2.2.2.1
    (fun t ht => (hcurve _ (Riid288.mem_curveC_iff_vCurve.mpr ⟨ht,rfl⟩)).1)
  have hApprox := phiA_contDiffOn_two hcn hc1 hΛ huIn.2 θC φC hθC hφC
  intro p hp P R Fa ρ F aR bR θ η
  have hneg := (l94Audit_realTriangle hc hc1 hΛ hp.1).2.2.1
  have hw : ContinuousOn w P := continuousOn_fst.prodMk
    ((l94Audit_inverseSmooth m).continuousOn.comp continuousOn_snd (fun q hq => (hneg q hq).2))
  have hwB : MapsTo w P (regionIIUVRect c Λ uIn p.1 p.2) := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := hq
    have hinv : RiiX2.inverseVChart m (l94VChart m z.2) = z.2 :=
      (l94Audit_chartInverse hm).2.2.1 z.2 hz.1.2.2.2
    change (z.1,RiiX2.inverseVChart m (l94VChart m z.2)) ∈ _
    rw [hinv]
    exact hz
  have hwE : MapsTo w P E := by
    intro q hq
    have H : regionIIUVRect c Λ uIn p.1 p.2 ⊆ E := by
      rw [regionIIUVRect_eq_sourceSet]
      exact Rii283.Bulk.sourceBoot_subset hcn hΛ hTilde hp
    exact H (hwB hq)
  have hwD : MapsTo w P D := fun _ hq => Or.inr (hwE hq)
  have hwR : MapsTo w P R := fun _ hq => (hwE hq).1
  have hrne : ∀ q ∈ P, r (w q) ≠ 0 := by
    intro q hq
    have hqE := hwE hq
    have hx : 0 < |(w q).1| := abs_pos.mpr hqE.1.2.1.ne
    have hxU : |(w q).1| ≤ U := by rw [abs_of_neg hqE.1.2.1]; linarith [hqE.1.1,huIn.1]
    have hqB : w q ∈ regionIIUVRect c Λ uIn uTilde vTilde := by rw [regionIIUVRect_eq_sourceSet]; exact hqE
    have hr : |r (w q) - |(w q).1| / 2| ≤ Cr * |(w q).1| ^ (c ^ 2 + 2) := by
      simpa only [abs_of_neg hqE.1.2.1,neg_div,sub_neg_eq_add] using (hPre _ hqB).2.2.2.1
    exact ((by positivity : 0 < |(w q).1| / 4).trans_le
      (HL _ _ hx (hxU.trans (HU UL (by simp))) hr)).ne'
  have hR : UniqueDiffOn ℝ R := Phias301.regionII_uniqueDiffOn hcn hΛ
  have hUa := (contDiffOn_partialU (n := 1) hApprox hR).continuousOn
  have hVa := (contDiffOn_partialV (n := 1) hApprox hR).continuousOn
  have hUVa := (contDiffOn_partialU (n := 0) (contDiffOn_partialV (n := 1) hApprox hR) hR).continuousOn
  have hInv : ContinuousOn (fun q : ℝ × ℝ => (-q.1 / 2)⁻¹) R := by
    apply (continuousOn_fst.neg.div_const 2).inv₀
    intro q hq
    exact div_ne_zero (neg_ne_zero.mpr hq.2.1.ne) (by norm_num)
  have hDa : ContinuousOn (dvRA c Λ) R := Rii283.dvRA_contDiffOn.continuousOn
  have hFcont : ContinuousOn Fa R :=
    ((continuousOn_const.mul hUVa).add ((hInv.mul continuousOn_const).mul hVa)).add ((hInv.mul hDa).mul hUa)
  have hρ : ContinuousOn ρ P := Rii283.Bulk.power_snd_continuous (fun q hq => (hneg q hq).2) _
  have hrc := hSol.2.2.2.1.continuousOn.comp hw hwD
  have hrU := (contDiffOn_partialU (n := 2) hSol.2.2.2.1 hSol.2.1).continuousOn.comp hw hwD
  have hrV := (contDiffOn_partialV (n := 2) hSol.2.2.2.1 hSol.2.1).continuousOn.comp hw hwD
  have hI := hInv.comp hw hwR
  have hD := hDa.comp hw hwR
  refine ⟨hρ.mul (hFcont.comp hw hwR),((hrc.inv₀ hrne).mul hrU).sub (hI.mul continuousOn_const),
    hρ.mul (((hrc.inv₀ hrne).mul hrV).sub (hI.mul hD)),
    (continuousOn_const.mul hρ).mul (hVa.comp hw hwR),hUa.comp hw hwR,?_⟩
  intro q hq
  have hqR := hwR hq
  have hqE := hwE hq
  have hW : l94VChart m (w q).2 = q.2 := (l94Audit_chartInverse hm).2.2.2 q.2 (hneg q hq).2
  have hFq := (hFa (w q) hqR).2
  have hSq := hSc (w q) hqR
  rw [hW] at hFq hSq
  have hKq := hK (w q) hqE
  have hρ0 : 0 < ρ q := Real.rpow_pos_of_pos (abs_pos.mpr (hneg q hq).2.ne) _
  have hcancel : ρ q * |(w q).2| ^ (-c ^ 2) = 1 := by
    have hpw : |(w q).2| = |q.2| ^ (2 * m) := by
      simp only [w,RiiX2.inverseVChart,abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg q.2) _)]
    dsimp only [ρ]
    rw [hpw,← Real.rpow_mul (abs_nonneg q.2),← Real.rpow_add (abs_pos.mpr (hneg q hq).2.ne)]
    rw [show 2 * m - 1 + 2 * m * (-c ^ 2) = 0 by nlinarith only [hrel],Real.rpow_zero]
  refine ⟨hFq.trans (mul_le_mul_of_nonneg_right hFK.1 (by positivity)),
    hKq.1.trans (mul_le_mul_of_nonneg_right hFK.2.1 (by positivity)),?_,?_,
    hSq.1.trans (mul_le_mul_of_nonneg_right hFK.2.2 (by positivity))⟩
  · change |ρ q * _| ≤ _
    rw [abs_mul,abs_of_pos hρ0]
    have H := mul_le_mul_of_nonneg_left hKq.2 hρ0.le
    have heq : ρ q * (CK * |q.1| ^ (1 - alphaC c) *
        (1 + |q.1| ^ (c ^ 2 + 2) * |(w q).2| ^ (-c ^ 2))) =
        CK * |q.1| ^ (1 - alphaC c) * (ρ q + |q.1| ^ (c ^ 2 + 2)) := by
      calc
        _ = CK * |q.1| ^ (1 - alphaC c) * (ρ q + |q.1| ^ (c ^ 2 + 2) *
          (ρ q * |(w q).2| ^ (-c ^ 2))) := by ring
        _ = _ := by rw [hcancel,mul_one]
    exact (H.trans_eq heq).trans (by gcongr; exact hFK.2.1)
  · simpa only [θ,ρ,w,mul_assoc] using hSq.2.trans (mul_le_mul_of_nonneg_right hFK.2.2 (by positivity))

end CriticalCollapse.NonColl
