module

public import CriticalCollapse.Proofs.NonColl.RealJBulk
public import CriticalCollapse.Proofs.NonColl.RealScalarLeading
public import CriticalCollapse.Proofs.NonColl.RealWeightedBulk
public import CriticalCollapse.Proofs.NonColl.RealWave
public import CriticalCollapse.Proofs.Rii283.BulkSourceGeometry
public import CriticalCollapse.Proofs.Rii283.SourceRestriction
public import CriticalCollapse.Proofs.Rii283.BulkCalculus
public import CriticalCollapse.Proofs.Rii283.XiData

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull Rii283 Riixi300 RiiX2 Duphia302

private theorem realJApproxBounds {c m u v V f g eU eV H : ℝ}
    (hc : c ^ 2 < 1) (hm : 0 < m)
    (hu : u < 0) (hv : v < 0) (hVv : v = inverseVChart m V)
    (heU : |eU| ≤ H) (heV : |eV| ≤ H)
    (hf : f = c / |u| * (1 + eU))
    (hg : g = c / Real.sqrt (u * v) * (1 + eV)) :
    |f| ≤ (1 + H) * |u| ^ (-(1 : ℝ)) ∧
    |2 * m * |V| ^ (2 * m - 1) * g| ≤
      (2 * m * (1 + H)) * (|u| ^ (-(1 / 2 : ℝ)) * |V| ^ (m - 1)) := by
  have hca : |c| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hc.le
  have hU : |1 + eU| ≤ 1 + H := (abs_add_le 1 eU).trans (by simpa using add_le_add_left heU 1)
  have hV : |1 + eV| ≤ 1 + H := (abs_add_le 1 eV).trans (by simpa using add_le_add_left heV 1)
  have hx := abs_pos.mpr hu.ne
  have hy := abs_pos.mpr hv.ne
  have hV0 : V ≠ 0 := by intro hz; simp [hz, inverseVChart, Real.zero_rpow (show 2 * m ≠ 0 by positivity)] at hVv; linarith
  have hz := abs_pos.mpr hV0
  have hh : Real.sqrt (u * v) = |u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ) := by
    rw [show u * v = |u| * |v| by rw [abs_of_neg hu,abs_of_neg hv]; ring, Real.sqrt_mul (abs_nonneg _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  constructor
  · rw [hf, abs_mul, abs_div, abs_abs, div_eq_mul_inv, Real.rpow_neg_one]
    calc
      _ ≤ (1 * |u|⁻¹) * (1 + H) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hca (inv_nonneg.mpr hx.le)) hU (abs_nonneg _)
          (by positivity)
      _ = _ := by ring
  · rw [hg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * m * |V| ^ (2 * m - 1)),
      abs_mul, abs_div, hh, abs_of_pos (by positivity : 0 < |u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ))]
    have hlead :
        |c| / (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ)) ≤
          |u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, ← mul_inv, div_eq_mul_inv]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hca
        (inv_nonneg.mpr (by positivity : 0 ≤ |u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ)))
    calc
      _ ≤ (2 * m * |V| ^ (2 * m - 1)) *
          ((|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) * (1 + H)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hlead hV (abs_nonneg _) (by positivity)) (by positivity)
      _ = _ := by
        have hp : |v| ^ (-(1 / 2 : ℝ)) = |V| ^ (-m) := by
          rw [hVv, inverseVChart, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg V) _),
            ← Real.rpow_mul (abs_nonneg V)]
          congr 1
          ring
        rw [hp]
        calc
          _ = (2 * m * (1 + H)) * (|u| ^ (-(1 / 2 : ℝ)) *
              (|V| ^ (2 * m - 1) * |V| ^ (-m))) := by ring
          _ = _ := by rw [← Real.rpow_add hz, show 2 * m - 1 + -m = m - 1 by ring]

/-- Graph node L94-AUDIT (L1294-CLOSE §3.2, source L.1592–1605):
Lemma J on each compact negative-v bootstrap region holds for the full
real parameter range, with the literal A1 and A2 energies of the true
minus approximate scalar in the real outgoing chart. The curve-data
constant A is fixed before every cutoff and estimate constant. -/
theorem l94Audit_realBoundOnJ {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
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
      let w := fun p : ℝ × ℝ => (p.1,inverseVChart m p.2)
      let ψ := fun q : ℝ × ℝ => φ (w q) - φa (w q)
      let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
      let b : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
      ∀ δ₁ δ₂ : ℝ, 2 - alphaC c < δ₁ → 0 < δ₂ →
      (∀ p ∈ E,
        let V := l94VChart m p.2
        let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' regionIIUVRect c Λ uIn p.1 p.2
        ((∫ W in a p.1..V, partialV S ψ (p.1,W) ^ 2) +
          (∫ t in p.1..b V, ∫ W in a t..V, |t|⁻¹ * partialV S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (a p.1) V, (∫ t in p.1..b W, |t| ^ (c ^ 2) * partialU S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₂)) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γ (q.1,vCurve c Λ q.1)
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      ∀ p ∈ E, |∫ t in uCurve c Λ p.2..p.1, -I (t,p.2)| ≤ C * |p.1| ^ (2 - α) := by
  intro m
  have hm : 2 ≤ m := by dsimp [m]; rw [le_div_iff₀ (by linarith)]; linarith
  have hm' : 0 < m := by linarith
  have hK := Riid288.curveK_pos c hΛ
  have hq : 0 < c ^ 2 := by linarith
  have hcn : c ≠ 0 := by intro hz; norm_num [hz] at hc
  let α := alphaC c
  let β := 2 - α
  have hα : 0 < α := by dsimp [α,alphaC]; positivity
  have hβeq : β = (1 - c ^ 2) * (c ^ 2 + 2) := by dsimp [β,α,alphaC]; ring
  have hβ : 0 < β := by rw [hβeq]; positivity
  let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
  have hK' : 0 < K := Real.rpow_pos_of_pos hK _
  obtain ⟨UJ, hUJ, CJ, hCJ, HJ⟩ := l94Audit_realJMajorant hc hc1 hΛ A hA
  obtain ⟨UL, hUL, CL, hCL, HL⟩ := l94Audit_realScalarLeading hc hc1 hΛ A hA
  obtain ⟨UC, hUC, HC⟩ := l94Audit_realCurvePositive hc hc1 hΛ A hA
  let UR := Riabc272.bootstrapThreshold Λ (c ^ 2) (R1fu287.r1fK c |Λ|)
  have hUR : 0 < UR := Riabc272.riaBc_threshold_positive hΛ hc hc1 (by
    simpa only [R1fu287.r1fK, Riid288.curveK] using hK)
  let U := min 1 (min UR (min UJ (min UL UC)))
  let L := max (1 + CL) (2 * m * (1 + CL))
  have hL : 0 ≤ L := (by positivity : 0 ≤ 1 + CL).trans (le_max_left _ _)
  let CK := (L + 1) ^ 2 *
    (K ^ m / (m * ((c ^ 2 + 1) / 2)) + (K + K ^ (2 * m - 1) / ((2 * m - 1) * α)) / 2 +
      (1 + K / β) / 2 + (1 + K) / 2)
  have hCK : 0 ≤ CK := by
    have hpos : 0 < 2 * m - 1 := by linarith
    dsimp only [CK]
    positivity
  refine ⟨U, lt_min one_pos (lt_min hUR (lt_min hUJ (lt_min hUL hUC))),
    CJ * (1 + 4 * CK), by positivity, ?_⟩
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde RI E D hSol hData hBoot θC φC φa w ψ a b δ₁ δ₂ hδ₁ hδ₂ hEnergy α' γ ξ I p hp
  have hURle := (min_le_right (1 : ℝ) (min UR (min UJ (min UL UC)))).trans (min_le_left UR _)
  have hUJle := (min_le_right (1 : ℝ) (min UR (min UJ (min UL UC)))).trans
    ((min_le_right UR _).trans (min_le_left UJ _))
  have hULle := (min_le_right (1 : ℝ) (min UR (min UJ (min UL UC)))).trans
    ((min_le_right UR _).trans ((min_le_right UJ _).trans (min_le_left UL UC)))
  have hUCle := (min_le_right (1 : ℝ) (min UR (min UJ (min UL UC)))).trans
    ((min_le_right UR _).trans ((min_le_right UJ _).trans (min_le_right UL UC)))
  have hcut : |uIn| ≤ UR := by rw [abs_of_neg huIn.2]; linarith only [huIn.1,hURle]
  have hRI : UniqueDiffOn ℝ RI := R1fu287.regionI_uniqueDiffOn hΛ hc hc1 huIn.2 hcut
  have hsolRI := Model2.isDoubleNullSolution_mono hSol subset_union_left hRI
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith only [huIn.1,hUCle],huIn.2⟩
  have hcurve := HC uIn huC Ω2 r φ hData
  have hd := Xi.hasCurveCData_extension hSol hRI subset_union_left (fun q hq => (hcurve q hq).1) hData
  have huJ : uIn ∈ Ico (-UJ) 0 := ⟨by linarith only [huIn.1,hUJle],huIn.2⟩
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith only [huIn.1,hULle],huIn.2⟩
  have hmain := HJ uIn huJ Ω2 r φ uTilde vTilde hTilde hSol hd hBoot p hp
  have hmax : ∀ t ∈ Ico uIn 0, |t| ≤ 1 := by
    intro t ht
    rw [abs_of_neg ht.2]
    linarith only [ht.1,huIn.1,min_le_left (1 : ℝ) (min UR (min UJ (min UL UC)))]
  have hscalar :
      (∫ t in p.1..uCurve c Λ p.2, ∫ v in vCurve c Λ t..p.2,
        |partialU D φ (t,v) * partialV D φ (t,v)|) ≤ CK * (|p.1| ^ ((c ^ 2 + 1) / 2) +
          |p.1| ^ (1 + δ₂ / 2) + |p.1| ^ ((δ₁ + β) / 2) +
          |p.1| ^ ((δ₁ + δ₂ + 1 - c ^ 2 + β) / 2)) := by
    let χ := l94Audit_realChartDiffeomorphism hm' 1
    let V := l94VChart m p.2
    let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' regionIIUVRect c Λ uIn p.1 p.2
    let R := regionII c Λ uIn
    let j := fun V : ℝ => 2 * m * |V| ^ (2 * m - 1)
    have hpR : p ∈ R := hp.1
    obtain ⟨_, haV, hneg, _, _, hDiff⟩ := l94Audit_realTriangle hc hc1 hΛ hpR
    by_cases hlt : a p.1 < V
    · have hUD := hDiff hlt
      have hsub : regionIIBoot c Λ uIn p.1 p.2 ⊆ E :=
        Bulk.sourceBoot_subset hcn hΛ hTilde hp
      have hmapB : MapsTo w S (regionIIBoot c Λ uIn p.1 p.2) := by
        rintro q ⟨z,hz,rfl⟩
        have hvz : z.2 < 0 := hz.1.2.2.2
        change (z.1,inverseVChart m (l94VChart m z.2)) ∈ _
        rw [χ.leftInvOn hvz]
        rw [regionIIUVRect_eq_sourceSet] at hz
        exact hz
      have hmapD : MapsTo w S D := fun q hq => Or.inr (hsub (hmapB hq))
      have hmapR : MapsTo w S R := fun q hq => (hmapB hq).1
      obtain ⟨hθ,_⟩ := scalarApproxOnCurveC_trace_regularity hcn hΛ huIn.2 Ω2 r φ hsolRI hcurve
      have hφC := phiC_contDiffOn_two hcn RI φ hsolRI.2.2.2.2.1
        (fun u hu => (hcurve _ (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu,rfl⟩)).1)
      have hφa := phiA_contDiffOn_two hcn hc1 hΛ huIn.2 θC φC hθ hφC
      have hRdiff := Phias301.regionII_uniqueDiffOn (uIn := uIn) hcn hΛ
      have hdφ := hSol.2.2.2.2.1
      have hφv := contDiffOn_partialV (n := 1) hdφ hSol.2.1
      have hφav := contDiffOn_partialV (n := 1) hφa hRdiff
      have hpφ := (l94Audit_realWavePartials hm' hUD (fun q hq => (hneg q hq).2) hmapD
        (hdφ.differentiableOn (by norm_num)) (hφv.differentiableOn (by norm_num)))
      have hpφa := (l94Audit_realWavePartials hm' hUD (fun q hq => (hneg q hq).2) hmapR
        (hφa.differentiableOn (by norm_num)) (hφav.differentiableOn (by norm_num)))
      have hw : ContDiffOn ℝ 2 w S := contDiffOn_fst.prodMk
        (((l94Audit_inverseSmooth m).of_le (by simp)).comp contDiffOn_snd (fun q hq => (hneg q hq).2))
      let fU : ℝ × ℝ → ℝ := fun q => partialU D φ (w q)
      let fV : ℝ × ℝ → ℝ := fun q => j q.2 * partialV D φ (w q)
      have hj : ContinuousOn (fun q : ℝ × ℝ => j q.2) S :=
        continuousOn_const.mul (Bulk.power_snd_continuous (fun q hq => (hneg q hq).2) _)
      have hfU : ContinuousOn fU S :=
        (contDiffOn_partialU (n := 1) hdφ hSol.2.1).continuousOn.comp hw.continuousOn hmapD
      have hfV : ContinuousOn fV S := hj.mul (hφv.continuousOn.comp hw.continuousOn hmapD)
      have hUa : ContinuousOn (fun q => partialU R φa (w q)) S :=
        (contDiffOn_partialU (n := 1) hφa hRdiff).continuousOn.comp hw.continuousOn hmapR
      have hVa : ContinuousOn (fun q => j q.2 * partialV R φa (w q)) S :=
        hj.mul (hφav.continuousOn.comp hw.continuousOn hmapR)
      have hφS := ((hdφ.comp hw hmapD).differentiableOn (by norm_num))
      have hφaS := ((hφa.comp hw hmapR).differentiableOn (by norm_num))
      have hψ (q : ℝ × ℝ) (hq : q ∈ S) :
          partialU S ψ q = fU q - partialU R φa (w q) ∧
          partialV S ψ q = fV q - j q.2 * partialV R φa (w q) := by
        have hU := partialU_sub (hUD q hq) (hφS q hq) (hφaS q hq)
        have hV := partialV_sub (hUD q hq) (hφS q hq) (hφaS q hq)
        simp only [Function.comp_apply] at hU hV
        dsimp only [ψ]
        rw [hU,hV]
        exact ⟨congrArg₂ (· - ·) (hpφ q hq).1 (hpφa q hq).1,
          congrArg₂ (· - ·) (hpφ q hq).2.1 (hpφa q hq).2.1⟩
      have heU : ContinuousOn (partialU S ψ) S := (hfU.sub hUa).congr (fun q hq => (hψ q hq).1)
      have heV : ContinuousOn (partialV S ψ) S := (hfV.sub hVa).congr (fun q hq => (hψ q hq).2)
      have hlead (q : ℝ × ℝ) (hq : q ∈ S) :
          |fU q - partialU S ψ q| ≤ L * |q.1| ^ (-(1 : ℝ)) ∧
          |fV q - partialV S ψ q| ≤ L * (|q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (m - 1)) := by
        obtain ⟨_, ⟨ev, hev, hVlead⟩, eu, heu, hUlead⟩ :=
          HL uIn huL Ω2 r φ hsolRI hData (w q) (hmapR hq)
        have hx1 := hmax (w q).1 ⟨(hmapR hq).1,(hmapR hq).2.1⟩
        have hpow := Real.rpow_le_one (abs_nonneg (w q).1) hx1 hβ.le
        have hSmall := (mul_le_mul_of_nonneg_left hpow hCL.le).trans_eq (mul_one CL)
        have h := realJApproxBounds hc1 hm' (hneg q hq).1 (hmapR hq).2.2.2 rfl
          (heu.trans hSmall) (hev.trans hSmall) hUlead hVlead
        rw [(hψ q hq).1, (hψ q hq).2, sub_sub_cancel, sub_sub_cancel]
        exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
          h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
      have hbulk := l94Audit_realJChartProduct hc hc1 hΛ hpR hL
        hfU hfV heU heV hlead (hEnergy p hp).1 (hEnergy p hp).2
      have hfc : ContinuousOn (fun q => |partialU D φ q * partialV D φ q|)
          (regionIIBoot c Λ uIn p.1 p.2) :=
        (((contDiffOn_partialU (n := 1) hdφ hSol.2.1).continuousOn.mul hφv.continuousOn).abs).mono
          (fun q hq => Or.inr (hsub hq))
      rw [l94Audit_realBulkChart hm' hcn hΛ hpR hfc]
      convert hbulk using 1
      apply intervalIntegral.integral_congr
      intro t ht
      apply intervalIntegral.integral_congr
      intro W hW
      have hj0 : 0 ≤ j W := by dsimp [j]; positivity
      change j W * |partialU D φ (w (t,W)) * partialV D φ (w (t,W))| =
        |partialU D φ (w (t,W)) * (j W * partialV D φ (w (t,W)))|
      rw [show ∀ x y : ℝ, x * (j W * y) = j W * (x * y) by intros; ring, abs_mul (j W), abs_of_nonneg hj0]
    · have he : a p.1 = V := le_antisymm haV (le_of_not_gt hlt)
      have hv : p.2 < 0 := hp.1.2.2.2
      have hvcneg := xi_vCurve_neg_of_neg hcn hΛ hp.1.2.1
      have hvc : vCurve c Λ p.1 = p.2 := χ.strictMonoOn.injOn hvcneg hv he
      rw [← hvc, Riid288.uCurve_vCurve hq hΛ hp.1.2.1, intervalIntegral.integral_same]
      positivity
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hx1 := hmax p.1 ⟨hp.1.1,hp.1.2.1⟩
  have hβ₁ : β ≤ 1 := by dsimp [β,α,alphaC]; nlinarith [sq_nonneg (c ^ 2 - 3 / 4)]
  have h1 : β ≤ (c ^ 2 + 1) / 2 := by
    dsimp [β,α,alphaC]; nlinarith [sq_nonneg (c ^ 2 - 3 / 4)]
  have h2 : β ≤ 1 + δ₂ / 2 := by linarith
  have h3 : β ≤ (δ₁ + β) / 2 := by change β < δ₁ at hδ₁; linarith
  have h4 : β ≤ (δ₁ + δ₂ + 1 - c ^ 2 + β) / 2 := by change β < δ₁ at hδ₁; linarith
  have hsum := add_le_add
    (add_le_add (add_le_add (Real.rpow_le_rpow_of_exponent_ge hx hx1 h1)
      (Real.rpow_le_rpow_of_exponent_ge hx hx1 h2)) (Real.rpow_le_rpow_of_exponent_ge hx hx1 h3))
    (Real.rpow_le_rpow_of_exponent_ge hx hx1 h4)
  have hbound := hscalar.trans (mul_le_mul_of_nonneg_left hsum hCK)
  refine hmain.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hbound) hCJ.le).trans_eq ?_)
  change CJ * (|p.1| ^ β + CK * (|p.1| ^ β + |p.1| ^ β + |p.1| ^ β + |p.1| ^ β)) = _
  ring

end CriticalCollapse.NonColl
