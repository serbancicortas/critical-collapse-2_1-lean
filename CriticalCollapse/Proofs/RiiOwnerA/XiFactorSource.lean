module

public import CriticalCollapse.Proofs.RiiOwnerA.XiFactor
public import CriticalCollapse.Proofs.RiiOwnerA.A3Gamma
public import CriticalCollapse.Proofs.Riia291.Smallness

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr
(arXiv v1 L.1672–1684): both exact source xi integrating-factor formulas for the
actual continuation solution, uniformly before both signs and all bootstrap
corners. The full xi predecessor is instantiated at the standing data constant. -/
theorem xiFactor_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      ∀ uTilde vTilde : ℝ, (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let S := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ S Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV S r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV S r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse S Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun z => γ z / γC z.1
      let I : ℝ × ℝ → ℝ := fun z =>
        (ξ z - 1) * |z.1| ^ (1 - α) - (c ^ 2 + α) / |z.1| - partialU S (fun q => Real.log (ξ q)) z
      let J : ℝ × ℝ → ℝ := fun z => ∫ t in uCurve c Λ z.2..z.1, -I (t, z.2)
      ∀ p ∈ E,
        HasDerivWithinAt (fun t => Real.log (RiiX2.sourceG |Λ| (c ^ 2) (fun z => I (z, p.2)) p.2 t))
          (-|p.1| ^ (1 - α) * ξ p) (Icc uTilde (uCurve c Λ p.2)) p.1 ∧
        (1 / 2) * Real.exp (∫ t in uCurve c Λ p.2..p.1, -|t| ^ (1 - α) * ξ (t, p.2)) =
          1 / 2 + (|Λ| / 2) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) *
            ∫ t in p.1..uCurve c Λ p.2, (|t| ^ (c ^ 2 + 1) / |p.2| ^ (c ^ 2)) *
              Real.exp ((|t| ^ (2 - α) - |uCurve c Λ p.2| ^ (2 - α)) / (2 - α) + J (t, p.2)) := by
  obtain ⟨UX, hUX, CI, _, HX⟩ := Xiode310.xiOdeAndIBound_of_curveData n hn Λ hΛ A hA
  obtain ⟨UR, hUR, HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UC, hUC, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let β := 2 - q * (q + 1)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith) (by positivity)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hβ : 0 < β := by dsimp [β]; nlinarith [mul_pos (show 0 < 1 - q by linarith) (show 0 < q + 2 by positivity)]
  obtain ⟨UA, hUA, HA⟩ := Riia291.power_absorb (a := 0) (b := β) hβ hA (by norm_num : (0 : ℝ) < 1 / 4)
  let U := min UX (min UR (min UC UA))
  refine ⟨U, lt_min hUX (lt_min hUR (lt_min hUC hUA)), ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E S hSol hDataRI hBoot
  have hU_X : U ≤ UX := min_le_left _ _
  have hU_R : U ≤ UR := (min_le_right _ _).trans (min_le_left _ _)
  have hU_C : U ≤ UC := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU_A : U ≤ UA := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have huX : uIn ∈ Ico (-UX) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  have hRI := HR c hc uIn huR S Ω2 r φ subset_union_left hSol
  have hcurve := HC c hc uIn huC Ω2 r φ hDataRI
  have hData : HasCurveCData c Λ uIn S A Ω2 r φ :=
    Rii283.Xi.hasCurveCData_extension hSol hRI.2.1 subset_union_left (fun p hp => (hcurve p hp).1) hDataRI
  obtain ⟨hEqs, hDeriv, _, hIcont⟩ := HX c hc uIn huX Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
  intro α γ γC ξ I J p hp
  have hβeq : 2 - α = β := by dsimp [α, alphaC, β]; rw [hc]
  have hcn := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hcq : 0 < c ^ 2 := hc ▸ hq
  have hcq1 : c ^ 2 < 1 := hc ▸ hq1
  let s := uCurve c Λ p.2
  have hsEq : RiiX2.curveU |Λ| (c ^ 2) p.2 = s := (A3g306.uCurve_eq_curveU hcq hΛ p.2).symm
  have has : p.1 ≤ s := (xi_vCurve_le_iff_le_uCurve hcn hΛ hp.1.2.1 hp.1.2.2.2).1 hp.1.2.2.1
  have hs : s < 0 := xi_uCurve_neg_of_neg hcn hΛ hp.1.2.2.2
  have hmap := A3g306.mem_regionIIBootXi_slice hcn hΛ hTilde hp
  have hsE := hmap ⟨hp.2.1.trans has, le_rfl⟩
  have hvc : vCurve c Λ s = p.2 := Riid288.vCurve_uCurve hcq hΛ hp.1.2.2.2
  have hsC : (s, p.2) ∈ curveC c Λ uIn :=
    Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hsE.1.1, hs⟩, hvc.symm⟩
  have hsU : |s| ≤ UA := by rw [abs_of_neg hs]; linarith [hsE.1.1, huIn.1]
  have hsA : A * |s| ^ (2 - α) ≤ 1 / 4 := by
    have H := HA |s| (abs_pos.mpr hs.ne) hsU
    simpa only [Real.rpow_zero, mul_one, hβeq] using H
  have hdvr := (hData (s, p.2) hsC).2.2.2.2.2.2.1
  have hdvrpos : 0 < partialV S r (s, p.2) := by linarith [(abs_le.mp hdvr).1]
  have hγs : 0 < γ (s, p.2) := div_pos (hSol.2.2.2.2.2.1 _ (Or.inr hsE)) hdvrpos
  have h1 : ξ (s, p.2) = 1 := by dsimp [ξ, γC]; rw [hvc, div_self hγs.ne']
  have hint : IntegrableOn (fun t => I (t, p.2)) (Icc uTilde s) :=
    (hIcont.comp (continuousOn_id.prodMk continuousOn_const) hmap).integrableOn_Icc
  have hGF : ∀ t ∈ Icc uTilde s, HasDerivWithinAt (fun z => ξ (z, p.2))
      (RiiX2.gfCoefficient (c ^ 2) α (fun z => I (z, p.2)) (fun z => ξ (z, p.2)) t * ξ (t, p.2))
      (Icc uTilde s) t := by
    intro t ht
    have hd := hDeriv (t, p.2) (hmap ht)
    rw [(hEqs (t, p.2) (hmap ht)).2.2.2.1] at hd
    convert hd using 1
    dsimp [RiiX2.gfCoefficient]
    ring
  have H := xiFactor_exp_integral hΛ hcq hcq1 hp.1.2.2.2
    (by simpa only [hsEq] using hint)
    (by simpa only [hsEq, α, alphaC, RiiX2.regionAlpha] using hGF)
    (by simpa only [hsEq] using h1) (u := p.1) (by rw [hsEq]; exact ⟨hp.2.1, has⟩)
  dsimp only [RiiX2.regionAlpha] at H
  have hJ (t : ℝ) : RiiX2.errorPrimitive (fun z => I (z, p.2)) s t = J (t, p.2) := by
    dsimp [RiiX2.errorPrimitive, J, s]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm t (uCurve c Λ p.2), neg_neg]
  refine ⟨by simpa only [hsEq, α, alphaC, Prod.eta] using H.1, ?_⟩
  have HK := xiFactor_kernel_formula (I := fun z => I (z, p.2)) (u := p.1) (q := c ^ 2)
    (abs_pos.mpr hΛ.ne) hp.1.2.2.2
  have Hexp : Real.exp (∫ t in s..p.1, -|t| ^ (1 - α) * ξ (t, p.2)) =
      RiiX2.sourceG |Λ| (c ^ 2) (fun t => I (t, p.2)) p.2 p.1 /
        RiiX2.sourceG |Λ| (c ^ 2) (fun t => I (t, p.2)) p.2 s := by
    simpa only [hsEq, α, alphaC] using H.2
  rw [Hexp]
  simpa only [hsEq, hJ, α, alphaC, RiiX2.regionAlpha] using HK

end CriticalCollapse.RiiOwnerA
