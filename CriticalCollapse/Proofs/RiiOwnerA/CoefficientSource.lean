module

public import CriticalCollapse.Proofs.RiiOwnerA.A4Final
public import CriticalCollapse.Proofs.Riia291.CoefficientBounds
public import CriticalCollapse.Proofs.RiiOwnerA.RelativeAlgebra

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1704–1707): the literal normalized radius
coefficients satisfy both source bounds, uniformly before signs, fields,
bootstrap corners and exponents, at the standing curve-data parameter A. -/
theorem normalized_radius_coefficients (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ δ₁ δ₂ : ℝ, 2 - alphaC c < δ₁ → 0 < δ₂ →
      (∀ p ∈ E,
        let V := coordV n p.2
        let R := regionIIRect n c Λ uIn p.1 V
        let RI := regionI c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        let φa := phiA c Λ θC φC
        let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
        ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV R ψ (p.1, W) ^ 2) +
          (∫ t in p.1..uCurve c Λ (-|V| ^ (2 * n)),
            ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * partialV R ψ (t, W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (coordV n (vCurve c Λ p.1)) V,
          (∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU R ψ (t, W) ^ 2) ≤ |p.1| ^ δ₂)) →
      ∀ p ∈ E,
        |(r p)⁻¹ * partialU D r p - (-p.1 / 2)⁻¹ * (-(1 / 2))| ≤ C * |p.1| ^ (c ^ 2) ∧
        |(r p)⁻¹ * partialV D r p - (-p.1 / 2)⁻¹ * dvRA c Λ p| ≤
          C * |p.1| ^ (1 - alphaC c) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
  obtain ⟨UP, hUP, Cr, hCr, HP⟩ := Rii283.Universal.preliminaryBoundsII_bootstrapInput n hn Λ hΛ A hA
  obtain ⟨UR, hUR, HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UC, hUC, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  obtain ⟨UD, hUD, Cd, hCd, HD⟩ := improveA4Dvr_finalEstimates n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : -1 < q := by dsimp [q]; have H : 0 < (2 * (n : ℝ) - 1) / (2 * n) := div_pos (by linarith) (by positivity); linarith
  obtain ⟨UL, hUL, HL⟩ := Riia291.radius_lower_uniform q Cr hq hCr
  let k : ℝ := 1 / 2 * (4 : ℝ) ^ (-2 * q - 1 / 2) * (|Λ| / (q + 2))
  let Ca : ℝ := 1 / 2 + k
  have hk : 0 ≤ k := by
    have hq2 : 0 ≤ q + 2 := by linarith
    dsimp [k]; positivity
  have hCa : 0 < Ca := by dsimp [Ca]; positivity
  let C : ℝ := 8 * Cr + (4 * Cd + 8 * Cr) * Ca
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨U, hU, HU⟩ := common_positive_cutoff [1, UP, UR, UC, UL, UD] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E D hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1, HU UP (by simp)], huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1, HU UR (by simp)], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1, HU UC (by simp)], huIn.2⟩
  have hRI := HR c hc uIn huR D Ω2 r φ subset_union_left hSol
  have hcurve := HC c hc uIn huC Ω2 r φ hDataRI
  have hData : HasCurveCData c Λ uIn D A Ω2 r φ :=
    Rii283.Xi.hasCurveCData_extension hSol hRI.2.1 subset_union_left (fun p hp => (hcurve p hp).1) hDataRI
  have hBootRect : ∀ p ∈ Rii283.regionIIUVRect c Λ uIn uTilde vTilde,
      |Ω2 p / partialV D r p - gammaA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ))⁻¹ ∧
      |partialV D r p - dvRA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
    rw [Rii283.regionIIUVRect_eq_sourceSet]
    intro p hp
    simpa only [Real.rpow_two] using hBoot p hp
  have HPre := HP c hc uIn huP D Ω2 r φ uTilde vTilde hTilde
    (by rw [Rii283.regionIIUVRect_eq_sourceSet]; exact subset_union_right) hSol hData hBootRect
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1, HU UD (by simp)], huIn.2⟩
  have HD' := HD c hc uIn huD Ω2 r φ uTilde vTilde hTilde hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  intro p hp
  have hp' : p ∈ Rii283.regionIIUVRect c Λ uIn uTilde vTilde := by
    rw [Rii283.regionIIUVRect_eq_sourceSet]; exact hp
  have hPr := HPre p hp'
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hxU : |p.1| ≤ U := by rw [abs_of_neg hp.1.2.1]; linarith [hp.1.1, huIn.1]
  have hx1 : |p.1| ≤ 1 := hxU.trans (HU 1 (by simp))
  have hr : |r p - |p.1| / 2| ≤ Cr * |p.1| ^ (c ^ 2 + 2) := by
    simpa only [abs_of_neg hp.1.2.1] using hPr.2.2.2.2.2.2.1
  have hrlo : |p.1| / 4 ≤ r p := by
    apply HL |p.1| (r p) hx (hxU.trans (HU UL (by simp)))
    simpa only [hc] using hr
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hα : 1 - alphaC c ≤ c ^ 2 := by unfold alphaC; nlinarith [hcB.1]
  have hru := Riia291.incoming_coefficient_bound hx hx1 hcB.2.1.le hCr.le hCr.le hrlo hr hPr.2.2.2.2.2.2.2
  obtain ⟨e, he, hrv⟩ := (HD' p hp).1
  have hda0 : 0 ≤ dvRA c Λ p := Phias301.dvRA_pos.le
  have hrv' : |partialV D r p - dvRA c Λ p| ≤ Cd * dvRA c Λ p * |p.1| ^ (2 - alphaC c) := by
    rw [hrv, show dvRA c Λ p * (1 + e) - dvRA c Λ p = dvRA c Λ p * e by ring,
      abs_mul, abs_of_pos Phias301.dvRA_pos]
    nlinarith only [mul_le_mul_of_nonneg_left he hda0]
  have hrvB := Riia291.outgoing_coefficient_bound hx hx1 hα hCr.le hCd.le
    hda0 hrlo hr hrv'
  let Q := |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hda : dvRA c Λ p ≤ Ca * (1 + Q) := by
    have hd : dvRA c Λ p = 1 / 2 + k * Q := by dsimp [dvRA, k, Q]; rw [hc]; ring
    rw [hd]; dsimp [Ca]; nlinarith
  have hC1 : 8 * Cr ≤ C := by dsimp [C]; linarith [mul_nonneg (by positivity : 0 ≤ 4 * Cd + 8 * Cr) hCa.le]
  have hC2 : (4 * Cd + 8 * Cr) * Ca ≤ C := by dsimp [C]; linarith
  have hra : -p.1 / 2 = |p.1| / 2 := by rw [abs_of_neg hp.1.2.1]
  refine ⟨?_, ?_⟩
  · rw [hra]
    exact hru.trans (mul_le_mul_of_nonneg_right (by linarith : 4 * Cr + 4 * Cr ≤ C) (by positivity))
  · rw [hra]
    calc
      _ ≤ (4 * Cd + 8 * Cr) * dvRA c Λ p * |p.1| ^ (1 - alphaC c) := hrvB
      _ ≤ (4 * Cd + 8 * Cr) * (Ca * (1 + Q)) * |p.1| ^ (1 - alphaC c) := by gcongr
      _ = ((4 * Cd + 8 * Cr) * Ca) * |p.1| ^ (1 - alphaC c) * (1 + Q) := by ring
      _ ≤ _ := by gcongr

end CriticalCollapse.RiiOwnerA
