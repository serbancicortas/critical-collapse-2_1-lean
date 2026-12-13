module

public import CriticalCollapse.Proofs.RiiOwnerA.JBounds
public import CriticalCollapse.Proofs.A3g306.Main
public import CriticalCollapse.Proofs.Eiib299.Main
public import CriticalCollapse.Proofs.Rii283.SourceRestriction
public import CriticalCollapse.Proofs.Xiode310.Main

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300

/-- Graph node P:main-proposition-region-ii#improve-A3-gamma (arXiv v1 L.1641–1670):
all five source clauses, including the exact integrated identity and the improved
A3 bound, using the full standing-A J export. All A1–A4 bootstrap hypotheses are retained,
with constants chosen before the exponents and corner.
This reuses the read-only A3g306 pointwise proofs and repairs its omitted energy premises. -/
theorem improveA3Gamma (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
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
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      let J : ℝ × ℝ → ℝ := fun q => ∫ t in uCurve c Λ q.2..q.1, -I (t, q.2)
      ∀ p ∈ E,
        (∃ eC : ℝ, |eC| ≤ C * |p.1| ^ (2 - α) ∧
          (1 + eC) / γ p = (ξ p * RiiX2.curveGamma |Λ| α p.1)⁻¹) ∧
        (ξ p * RiiX2.curveGamma |Λ| α p.1)⁻¹ =
          (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (|p.2| ^ (c ^ 2) / |p.1| ^ (c ^ 2)) *
            Real.exp ((|uCurve c Λ p.2| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) - J p) -
          |Λ| / 4 * ∫ t in uCurve c Λ p.2..p.1,
            (|t| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2)) *
              Real.exp ((|t| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) + J (t, p.2) - J p) ∧
        (∃ e₁ : ℝ, |e₁| ≤ C * |p.1| ^ (2 - α) ∧
          γ p = ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) +
            |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ * (1 + e₁)) ∧
        (∃ e₂ : ℝ, |e₂| ≤ C * |p.1| ^ (2 - α) ∧
          γ p = CriticalCollapse.gammaA c Λ p * (1 + e₂)) ∧
        |γ p - CriticalCollapse.gammaA c Λ p| ≤
          (1 / 2) * |p.1| ^ ((2 - α) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ := by
  obtain ⟨UJ₀, hUJ₀, CJ, hCJ, hBoundOnJ⟩ := boundOnJLemma n hn Λ hΛ A hA
  obtain ⟨UR, hUR, HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UC, hUC, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  let UJ : ℝ := min UJ₀ (min UR UC)
  have hUJ : 0 < UJ := lt_min hUJ₀ (lt_min hUR hUC)
  obtain ⟨UX, hUX, CI, hCI, hXi⟩ := Xiode310.xiOdeAndIBound_of_curveData n hn Λ hΛ A hA
  obtain ⟨UP, hUP, CP, hCP, hPrelim⟩ := Rii283.Universal.preliminaryBoundsII_bootstrapInput n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  let α₀ : ℝ := q * (q + 1)
  let β₀ : ℝ := 2 - α₀
  have hβ₀ : 0 < β₀ := by
    dsimp [β₀, α₀]; nlinarith [mul_pos (show 0 < 1 - q by linarith) (show 0 < q + 2 by positivity)]
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  let K₀ : ℝ := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  let M : ℝ := 2 * CJ + A
  let C₀ : ℝ := 2 / β₀ + 3 / (q + 2)
  let k_min : ℝ := min ((4 : ℝ) ^ (2 * q - 1 / 2)) (|Λ| / (4 * (q + 2)))
  have hM : 0 < M := by dsimp [M]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hk_min : 0 < k_min := lt_min (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)
  let U₂ : ℝ := (1 / (4 * A)) ^ (1 / β₀)
  let U₃ : ℝ := (1 / (2 * K₀)) ^ (1 / (q + 1))
  let U₄ : ℝ := β₀ ^ (1 / β₀)
  let U₅ : ℝ := (1 / M) ^ (1 / β₀)
  let U₆ : ℝ := (1 / C₀) ^ (1 / β₀)
  let U₇ : ℝ := (1 / (8 * k_min⁻¹ * M)) ^ (2 / β₀)
  have hU₂ : 0 < U₂ := Real.rpow_pos_of_pos (by positivity) _
  have hU₃ : 0 < U₃ := Real.rpow_pos_of_pos (by positivity) _
  have hU₄ : 0 < U₄ := Real.rpow_pos_of_pos hβ₀ _
  have hU₅ : 0 < U₅ := Real.rpow_pos_of_pos (by positivity) _
  have hU₆ : 0 < U₆ := Real.rpow_pos_of_pos (by positivity) _
  have hU₇ : 0 < U₇ := Real.rpow_pos_of_pos (by positivity) _
  let U : ℝ := min (min UX UJ) (min UP (min U₂ (min U₃ (min U₄ (min U₅ (min U₆ U₇))))))
  have hU : 0 < U := lt_min (lt_min hUX hUJ)
    (lt_min hUP (lt_min hU₂ (lt_min hU₃ (lt_min hU₄ (lt_min hU₅ (lt_min hU₆ hU₇))))))
  let C : ℝ := max (2 * A) (max (2 * M) (C₀ + 4 * M))
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E D hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have hc0 : 0 < c ^ 2 := hc ▸ hq0
  have hcn : c ≠ 0 := by intro h; simp [h] at hc0
  have hα_eq : alphaC c = α₀ := by dsimp [alphaC, α₀]; rw [hc]
  have hβ_eq : 2 - alphaC c = β₀ := by rw [hα_eq]
  have hK_eq : Riid288.curveK c Λ = K₀ := by unfold Riid288.curveK zC K₀; rw [hc]
  have hU_UX : U ≤ UX := (min_le_left (min UX UJ) _).trans (min_le_left UX UJ)
  have hU_UJ : U ≤ UJ := (min_le_left (min UX UJ) _).trans (min_le_right UX UJ)
  have hU_UP : U ≤ UP := (min_le_right (min UX UJ) _).trans (min_le_left UP _)
  have hU_U2 : U ≤ U₂ := (min_le_right (min UX UJ) _).trans
    ((min_le_right UP _).trans (min_le_left U₂ _))
  have hU_U3 : U ≤ U₃ := (min_le_right (min UX UJ) _).trans
    ((min_le_right UP _).trans ((min_le_right U₂ _).trans (min_le_left U₃ _)))
  have huX : uIn ∈ Ico (-UX) 0 := ⟨by linarith [huIn.1, hU_UX], huIn.2⟩
  have huJ : uIn ∈ Ico (-UJ) 0 := ⟨by linarith [huIn.1, hU_UJ], huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1, hU_UP], huIn.2⟩
  have hu2 : uIn ∈ Ico (-U₂) 0 := ⟨by linarith [huIn.1, hU_U2], huIn.2⟩
  have hu3 : uIn ∈ Ico (-U₃) 0 := ⟨by linarith [huIn.1, hU_U3], huIn.2⟩
  have huJ₀ : uIn ∈ Ico (-UJ₀) 0 :=
    ⟨by linarith [huJ.1, min_le_left UJ₀ (min UR UC)], huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 :=
    ⟨by linarith [huJ.1, (min_le_right UJ₀ (min UR UC)).trans (min_le_left UR UC)], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 :=
    ⟨by linarith [huJ.1, (min_le_right UJ₀ (min UR UC)).trans (min_le_right UR UC)], huIn.2⟩
  have hRI := HR c hc uIn huR D Ω2 r φ subset_union_left hSol
  have hcurve := HC c hc uIn huC Ω2 r φ hDataRI
  have hData : HasCurveCData c Λ uIn D A Ω2 r φ :=
    Rii283.Xi.hasCurveCData_extension hSol hRI.2.1 subset_union_left
      (fun p hp => (hcurve p hp).1) hDataRI
  obtain ⟨hXi_eqs, hXi_deriv, _, hXi_Icont⟩ :=
    hXi c hc uIn huX Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
  have hJ_bound := hBoundOnJ c hc uIn huJ₀ Ω2 r φ hDataRI uTilde vTilde hTilde hSol hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have hBootRect : ∀ p ∈ Rii283.regionIIUVRect c Λ uIn uTilde vTilde,
      |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ))⁻¹ ∧
      |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
    rw [Rii283.regionIIUVRect_eq_sourceSet]
    intro p hp
    simpa only [Real.rpow_two] using hBoot p hp
  have hPrelim_bounds := hPrelim c hc uIn huP D Ω2 r φ uTilde vTilde hTilde
    (by rw [Rii283.regionIIUVRect_eq_sourceSet]; exact subset_union_right) hSol hData hBootRect
  have hγ_pos : ∀ p ∈ E, 0 < Model2.renormLapse D Ω2 r p := by
    intro p hp
    have hp' : p ∈ Rii283.regionIIUVRect c Λ uIn uTilde vTilde := by
      rw [Rii283.regionIIUVRect_eq_sourceSet]; exact hp
    have hlo := (hPrelim_bounds p hp').1
    have hX : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
    have hY : 0 < |p.2| := abs_pos.mpr hp.1.2.2.2.ne
    have hpos : 0 < CP⁻¹ * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ))⁻¹ := by positivity
    exact hpos.trans_le hlo
  have hCurveSub : MapsTo (fun t => (t, vCurve c Λ t)) (Ico uIn 0) D := by
    intro t ht
    have hx : 0 < |t| := abs_pos.mpr ht.2.ne
    have htU : |t| ≤ U₃ := by
      rw [abs_of_neg ht.2]; linarith [ht.1, hu3.1]
    have he : U₃ ^ (q + 1) = 1 / (2 * K₀) := by
      dsimp [U₃]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : q + 1 ≠ 0), Real.rpow_one]
    have hb : K₀ * |t| ^ (q + 1) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hx.le htU (by positivity)).trans_eq he) hK₀.le).trans_eq
        (by field_simp [hK₀.ne'])
    have hb2 : K₀ * |t| ^ (q + 2) ≤ |t| / 2 := by
      rw [show q + 2 = (q + 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one, ← mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_right hb hx.le]
    have hvc : vCurve c Λ t = -(K₀ * |t| ^ (q + 2)) := by rw [Riid288.vCurve_eq hc0, hK_eq, hc]
    apply Or.inl
    refine ⟨ht.1, ht.2, ?_, le_rfl⟩
    change t ≤ vCurve c Λ t
    rw [hvc]
    rw [abs_of_neg ht.2] at hb2 ⊢
    linarith only [hb2, ht.2]
  have hdvr_C_pos : ∀ u ∈ Ico uIn 0, 0 < partialV D r (u, vCurve c Λ u) := by
    intro u hu
    have huU : |u| ≤ U₂ := by
      rw [abs_of_neg hu.2]; linarith [hu.1, hu2.1]
    have he : U₂ ^ β₀ = 1 / (4 * A) := by
      dsimp [U₂]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₀.ne', Real.rpow_one]
    have hb : A * |u| ^ β₀ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (abs_nonneg u) huU hβ₀.le).trans_eq he) hA.le).trans_eq
        (by field_simp [hA.ne'])
    have hd := (hData (u, vCurve c Λ u) (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩)).2.2.2.2.2.2.1
    rw [hβ_eq] at hd
    linarith [(abs_le.mp hd).1]
  have hInt := A3g306.improveA3Gamma_integration hn hΛ hA hc (by simpa [U₂, hβ_eq] using hu2) hTilde
    hSol hData hCurveSub hγ_pos hdvr_C_pos (fun p hp => (hXi_eqs p hp).2.2.2.1) hXi_deriv hXi_Icont
  intro α γ γC ξ I J p hp
  obtain ⟨_, _, _, heC, hForm⟩ := hInt p hp
  have hX_pos : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hpU_le : |p.1| ≤ U := by
    rw [abs_of_neg hp.1.2.1]; linarith [hp.1.1, huIn.1]
  have hpU₄ : |p.1| ≤ U₄ := hpU_le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hpU₅ : |p.1| ≤ U₅ := hpU_le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hpU₆ : |p.1| ≤ U₆ := hpU_le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
  have hpU₇ : |p.1| ≤ U₇ := hpU_le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
  have hsmall1 : |p.1| ^ (2 - alphaC c) ≤ 2 - alphaC c := by
    rw [hβ_eq]
    have he : U₄ ^ β₀ = β₀ := by
      dsimp [U₄]
      rw [← Real.rpow_mul hβ₀.le, one_div_mul_cancel hβ₀.ne', Real.rpow_one]
    exact (Real.rpow_le_rpow hX_pos.le hpU₄ hβ₀.le).trans_eq he
  have hsmallM : (2 * CJ + A) * |p.1| ^ (2 - alphaC c) ≤ 1 := by
    rw [hβ_eq]
    have he : U₅ ^ β₀ = 1 / M := by
      dsimp [U₅]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₀.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hX_pos.le hpU₅ hβ₀.le).trans_eq he)
      hM.le).trans_eq (by dsimp [M]; field_simp [hM.ne'])
  have hsmall0 : (2 / (2 - alphaC c) + 3 / (c ^ 2 + 2)) * |p.1| ^ (2 - alphaC c) ≤ 1 := by
    rw [hβ_eq, hc]
    have he : U₆ ^ β₀ = 1 / C₀ := by
      dsimp [U₆]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₀.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hX_pos.le hpU₆ hβ₀.le).trans_eq he)
      hC₀.le).trans_eq (by dsimp [C₀]; field_simp [hC₀.ne'])
  have hsmallA3 : 4 * (min ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2)) (|Λ| / (4 * (c ^ 2 + 2))))⁻¹ *
      (2 * CJ + A) * |p.1| ^ ((2 - alphaC c) / 2) ≤ 1 / 2 := by
    rw [hβ_eq, hc]
    have he : U₇ ^ (β₀ / 2) = 1 / (8 * k_min⁻¹ * M) := by
      dsimp [U₇]
      rw [← Real.rpow_mul (by positivity),
        show 2 / β₀ * (β₀ / 2) = 1 by field_simp [hβ₀.ne'], Real.rpow_one]
    have hb := (Real.rpow_le_rpow hX_pos.le hpU₇ (by positivity : 0 ≤ β₀ / 2)).trans_eq he
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4 * k_min⁻¹ * M)
    refine hmul.trans_eq ?_
    dsimp [k_min, M]
    field_simp [hk_min.ne', hM.ne']
    ring
  obtain ⟨⟨e₁, he1_b, he1_eq⟩, ⟨e₂, he2_b, he2_eq⟩, hA3_imp⟩ :=
    A3g306.improveA3Gamma_on_rect hn hΛ hA hCJ.le hc hTilde hγ_pos hXi_Icont
      (fun q hq => let ⟨a, b, c1, _, d⟩ := hInt q hq; ⟨a, b, c1, d⟩)
      hJ_bound hp hsmall1 hsmallM hsmall0 hsmallA3
  have hC1 : 2 * A ≤ C := le_max_left _ _
  have hC2 : 2 * M ≤ C := (le_max_left (2 * M) _).trans (le_max_right _ _)
  have hC3 : C₀ + 4 * M ≤ C := by
    have := (le_max_right (2 * M) (C₀ + 4 * M)).trans (le_max_right (2 * A) _)
    dsimp [C]; exact this
  obtain ⟨eC, heC_b, heC_eq⟩ := heC
  refine ⟨⟨eC, heC_b.trans (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hX_pos.le _)), heC_eq⟩,
    hForm,
    ⟨e₁, he1_b.trans (mul_le_mul_of_nonneg_right (by simpa only [hβ_eq, hc] using hC3)
      (Real.rpow_nonneg hX_pos.le _)), he1_eq⟩,
    ⟨e₂, he2_b.trans (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hX_pos.le _)), he2_eq⟩,
    hA3_imp⟩


end CriticalCollapse.RiiOwnerA
