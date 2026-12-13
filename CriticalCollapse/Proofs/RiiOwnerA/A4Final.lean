module

public import CriticalCollapse.Proofs.RiiOwnerA.A3Gamma
public import CriticalCollapse.Proofs.RiiOwnerA.OutgoingSlice
public import CriticalCollapse.Proofs.Riia291.Smallness

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1685–1688):
the final relative asymptotic and factor-1/2 A4 improvement for the actual source
fields. All predecessor bounds are instantiated; A is a standing curve-data
parameter and U,C precede signs, fields, corners and bootstrap exponents.
The earlier displayed xi/integrating-factor identities remain separate obligations. -/
theorem improveA4Dvr_finalEstimates (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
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
        (∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
          partialV D r p = dvRA c Λ p * (1 + e)) ∧
        |partialV D r p - dvRA c Λ p| ≤
          (1 / 2) * |p.1| ^ ((2 - alphaC c) / 2) *
            (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
  obtain ⟨UG, hUG, Cg, hCg, HG⟩ := improveA3Gamma n hn Λ hΛ A hA
  obtain ⟨UP, hUP, Cr, hCr, HP⟩ := Rii283.Universal.preliminaryBoundsII_bootstrapInput n hn Λ hΛ A hA
  obtain ⟨UR, hUR, HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UC, hUC, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let β : ℝ := 2 - q * (q + 1)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := div_pos (by linarith) (by positivity)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hβ : 0 < β := by dsimp [β]; nlinarith [mul_pos (show 0 < 1 - q by linarith) (show 0 < q + 2 by positivity)]
  let CL : ℝ := 4 * (A + 1 / (2 * (q + 2))) +
    2 * (q + 2) * (Cg * (1 / 2 + Cr) + Cr) / β
  have hCL : 0 < CL := by dsimp [CL]; positivity
  let C := 2 * CL
  have hC : 0 < C := by dsimp [C]; positivity
  let k : ℝ := 1 / 2 * (4 : ℝ) ^ (-2 * q - 1 / 2) * (|Λ| / (q + 2))
  let Cd := 1 / 2 + k
  have hk : 0 < k := by dsimp [k]; have hL := abs_pos.mpr hΛ.ne; positivity
  have hCd : 0 < Cd := by dsimp [Cd]; positivity
  obtain ⟨UA, hUA, HA⟩ := Riia291.power_absorb (a := 0) (b := β) hβ hA (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨UL, hUL, HL⟩ := Riia291.power_absorb (a := 0) (b := β) hβ hCL one_pos
  obtain ⟨UI, hUI, HI⟩ := Riia291.power_absorb (a := β / 2) (b := β) (by linarith) (mul_pos hC hCd)
    (by norm_num : (0 : ℝ) < 1 / 2)
  let U := min 1 (min UG (min UP (min UR (min UC (min UA (min UL UI))))))
  have hU : 0 < U := lt_min one_pos (lt_min hUG (lt_min hUP (lt_min hUR (lt_min hUC (lt_min hUA (lt_min hUL hUI))))))
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E D hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have hβeq : 2 - alphaC c = β := by dsimp [β, alphaC]; rw [hc]
  have hU1 : U ≤ 1 := min_le_left _ _
  have hUG' : U ≤ UG := (min_le_right _ _).trans (min_le_left _ _)
  have hUP' : U ≤ UP := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUR' : U ≤ UR := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hUC' : U ≤ UC := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hUA' : U ≤ UA := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hUL' : U ≤ UL := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hUI' : U ≤ UI := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1], huIn.2⟩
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
  have HPre' : ∀ p ∈ E,
      Cr⁻¹ * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ≤ partialV D r p ∧
      |r p + p.1 / 2| ≤ Cr * |p.1| ^ (c ^ 2 + 2) := by
    intro p hp
    have hp' : p ∈ Rii283.regionIIUVRect c Λ uIn uTilde vTilde := by
      rw [Rii283.regionIIUVRect_eq_sourceSet]; exact hp
    exact ⟨(HPre p hp').2.2.1, by simpa only [neg_div, sub_neg_eq_add] using (HPre p hp').2.2.2.2.2.2.1⟩
  have hpos : ∀ p ∈ E, 0 < partialV D r p := by
    intro p hp
    exact (by positivity : 0 < Cr⁻¹ * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))).trans_le (HPre' p hp).1
  have HG' := HG c hc uIn huG Ω2 r φ uTilde vTilde hTilde hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  intro p hp
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hxU : |p.1| ≤ U := by rw [abs_of_neg hp.1.2.1]; linarith [hp.1.1, huIn.1]
  have haSmall : A * |p.1| ^ (2 - alphaC c) ≤ 1 / 4 := by
    simpa only [Real.rpow_zero, mul_one, hβeq] using HA |p.1| hx (hxU.trans hUA')
  have hlSmall : CL * |p.1| ^ β ≤ 1 := by
    simpa only [Real.rpow_zero, mul_one] using HL |p.1| hx (hxU.trans hUL')
  have hcBounds := Phia285.canonicalParameter_bounds hn hc
  obtain ⟨e, he, hEq⟩ := outgoing_radius_relative_on_slice hcBounds.2.2 hcBounds.1 hcBounds.2.1 hΛ
    hA.le hCr.le hCg.le hTilde subset_union_right hSol hData hpos (fun p hp => (HPre' p hp).2)
    (fun p hp => (HG' p hp).2.2.1) hp (hxU.trans hU1) haSmall
    (by simpa only [hc, hβeq, CL] using hlSmall)
  have he' : |e| ≤ C * |p.1| ^ (2 - alphaC c) := by simpa only [C, CL, hc, hβeq] using he
  refine ⟨⟨e, he', hEq⟩, ?_⟩
  let Q := |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hda : dvRA c Λ p ≤ Cd * (1 + Q) := by
    have hd : dvRA c Λ p = 1 / 2 + k * Q := by dsimp [dvRA, k, Q]; rw [hc]; ring
    rw [hd]
    dsimp [Cd]
    nlinarith [mul_nonneg hk.le hQ]
  have hI := HI |p.1| hx (hxU.trans hUI')
  calc
    |partialV D r p - dvRA c Λ p| = dvRA c Λ p * |e| := by
      rw [hEq, show dvRA c Λ p * (1 + e) - dvRA c Λ p = dvRA c Λ p * e by ring,
        abs_mul, abs_of_pos Phias301.dvRA_pos]
    _ ≤ (Cd * (1 + Q)) * (C * |p.1| ^ (2 - alphaC c)) :=
      mul_le_mul hda he' (abs_nonneg _) (by positivity)
    _ = (1 + Q) * ((C * Cd) * |p.1| ^ β) := by rw [hβeq]; ring
    _ ≤ (1 + Q) * ((1 / 2) * |p.1| ^ (β / 2)) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by rw [hβeq]; ring

end CriticalCollapse.RiiOwnerA
