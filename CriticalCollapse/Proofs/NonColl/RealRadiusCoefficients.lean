module

public import CriticalCollapse.Proofs.NonColl.RealA4Final
public import CriticalCollapse.Proofs.Riia291.CoefficientBounds
public import CriticalCollapse.Proofs.RiiOwnerA.RelativeAlgebra

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull Rii283 Riixi300

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4; source L.1645–1648):
the two literal normalized radius errors on the real bootstrap region.
Both coefficient bounds follow from the actual preliminary remainders and
proved A4 improvement, at standing A and real 3/4 ≤ c² < 1. -/
theorem l94Audit_realRadiusCoefficients {c Λ : ℝ}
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
        |(r p)⁻¹ * partialU D r p - (-p.1 / 2)⁻¹ * (-(1 / 2))| ≤ C * |p.1| ^ (c ^ 2) ∧
        |(r p)⁻¹ * partialV D r p - (-p.1 / 2)⁻¹ * dvRA c Λ p| ≤
          C * |p.1| ^ (1 - alphaC c) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
  intro m
  obtain ⟨UP,hUP,gl,hgl,gh,hgh,dl,hdl,dh,hdh,Cr,hCr,Cu,hCu,HP⟩ :=
    l94Audit_realPreliminary hc hc1 hΛ A hA
  obtain ⟨UD,hUD,Cd,hCd,HD⟩ := l94Audit_realImproveA4Final hc hc1 hΛ A hA
  obtain ⟨UC,hUC,HC⟩ := l94Audit_realCurvePositive hc hc1 hΛ A hA
  have hcn : c ≠ 0 := by intro hz; norm_num [hz] at hc
  let UR := Riabc272.bootstrapThreshold Λ (c ^ 2) (Riid288.curveK c Λ)
  have hUR : 0 < UR := Riabc272.riaBc_threshold_positive hΛ hc hc1 (Riid288.curveK_pos c hΛ)
  obtain ⟨UL,hUL,HL⟩ := Riia291.radius_lower_uniform (c ^ 2) Cr (by nlinarith [sq_nonneg c]) hCr
  let k : ℝ := 1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2))
  let Ca := 1 / 2 + k
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hCa : 0 < Ca := by dsimp [Ca]; positivity
  let C := (4 * Cu + 4 * Cr) + (4 * Cd + 8 * Cr) * Ca
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UP,UD,UC,UR,UL] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde RI E D hSol hDataRI hBoot θC φC φa w ψ a b δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,HU UP (by simp)],huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1,HU UD (by simp)],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have hcut : |uIn| ≤ UR := by rw [abs_of_neg huIn.2]; linarith [huIn.1,HU UR (by simp)]
  have hRI : UniqueDiffOn ℝ RI := R1fu287.regionI_uniqueDiffOn hΛ hc hc1 huIn.2 hcut
  have hcurve := HC uIn huC Ω2 r φ hDataRI
  have hData := Rii283.Xi.hasCurveCData_extension hSol hRI subset_union_left
    (fun q hq => (hcurve q hq).1) hDataRI
  have hsub : regionIIUVRect c Λ uIn uTilde vTilde ⊆ D := by
    rw [regionIIUVRect_eq_sourceSet]
    exact subset_union_right
  have hPre := HP uIn huP uTilde vTilde hTilde D Ω2 r φ hsub hSol hData
    (fun q hq => by rw [regionIIUVRect_eq_sourceSet] at hq; simpa only [Real.rpow_two] using (hBoot q hq).1)
    (fun q hq => by rw [regionIIUVRect_eq_sourceSet] at hq; exact (hBoot q hq).2)
  have hDvr := HD uIn huD Ω2 r φ uTilde vTilde hTilde hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  intro p hp
  have hpB : p ∈ regionIIUVRect c Λ uIn uTilde vTilde := by
    rw [regionIIUVRect_eq_sourceSet]; exact hp
  have hPr := hPre p hpB
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hxU : |p.1| ≤ U := by rw [abs_of_neg hp.1.2.1]; linarith [hp.1.1,huIn.1]
  have hx1 : |p.1| ≤ 1 := hxU.trans (HU 1 (by simp))
  have hr : |r p - |p.1| / 2| ≤ Cr * |p.1| ^ (c ^ 2 + 2) := by
    simpa only [abs_of_neg hp.1.2.1,neg_div,sub_neg_eq_add] using hPr.2.2.2.1
  have hrlo : |p.1| / 4 ≤ r p := HL |p.1| (r p) hx (hxU.trans (HU UL (by simp))) hr
  have hru : |partialU D r p + 1 / 2| ≤ Cu * |p.1| ^ (2 : ℕ) :=
    hPr.2.2.2.2.1.trans hPr.2.2.2.2.2.1
  have hα : 1 - alphaC c ≤ c ^ 2 := by unfold alphaC; nlinarith [sq_nonneg (c ^ 2)]
  have hInc := Riia291.incoming_coefficient_bound hx hx1 hc1.le hCr.le hCu.le hrlo hr hru
  obtain ⟨e,he,hrv⟩ := (hDvr p hp).1
  have hda : 0 ≤ dvRA c Λ p := Phias301.dvRA_pos.le
  have hrv' : |partialV D r p - dvRA c Λ p| ≤ Cd * dvRA c Λ p * |p.1| ^ (2 - alphaC c) := by
    rw [hrv,show dvRA c Λ p * (1 + e) - dvRA c Λ p = dvRA c Λ p * e by ring,
      abs_mul,abs_of_pos Phias301.dvRA_pos]
    nlinarith only [mul_le_mul_of_nonneg_left he hda]
  have hOut := Riia291.outgoing_coefficient_bound hx hx1 hα hCr.le hCd.le hda hrlo hr hrv'
  let Q := |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hmodel : dvRA c Λ p ≤ Ca * (1 + Q) := by
    have heq : dvRA c Λ p = 1 / 2 + k * Q := by dsimp [dvRA,k,Q]; ring
    rw [heq]; dsimp [Ca]; nlinarith
  have hCI : 4 * Cu + 4 * Cr ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  have hCO : (4 * Cd + 8 * Cr) * Ca ≤ C := by dsimp [C]; linarith
  have hra : -p.1 / 2 = |p.1| / 2 := by rw [abs_of_neg hp.1.2.1]
  constructor
  · rw [hra]
    exact hInc.trans (mul_le_mul_of_nonneg_right hCI (by positivity))
  · rw [hra]
    calc
      _ ≤ (4 * Cd + 8 * Cr) * dvRA c Λ p * |p.1| ^ (1 - alphaC c) := hOut
      _ ≤ (4 * Cd + 8 * Cr) * (Ca * (1 + Q)) * |p.1| ^ (1 - alphaC c) := by gcongr
      _ = ((4 * Cd + 8 * Cr) * Ca) * |p.1| ^ (1 - alphaC c) * (1 + Q) := by ring
      _ ≤ _ := by gcongr

end CriticalCollapse.NonColl
