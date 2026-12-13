module

public import CriticalCollapse.Proofs.RiiOwnerA.DifferenceCurveData
public import CriticalCollapse.Proofs.RiiOwnerA.Difference
public import CriticalCollapse.Proofs.Rii283.XiData
public import CriticalCollapse.Proofs.Rii283.SourceRestriction
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Phias301.FaCancellation

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1539–1550), consumer bridge: both unweighted equations for actual RI
traces on a solution extension. The RI solution is restricted internally from
that extension; all eight data clauses are transported to RII before applying
the proved positive-radius theorem. No centre data or radius premise occurs. -/
theorem differenceEquationPsi_of_extension (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        let RI := regionI c Λ uIn
        let R := regionII c Λ uIn
        let S := RI ∪ R
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        IsDoubleNullSolution 2 Λ S Ω2 r φ →
        HasCurveCData c Λ uIn RI A Ω2 r φ →
        let P := regionIIV n c Λ uIn
        let w := Eiib299.chartW n
        let φa := CriticalCollapse.phiA c Λ θC φC
        let ψ : ℝ × ℝ → ℝ := fun q => φ q - φa q
        let ψV : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
        let Fa : ℝ × ℝ → ℝ := fun q =>
          2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
            (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
        let Err : ℝ × ℝ → ℝ := fun q =>
          -Fa q - ((r q)⁻¹ * partialU R r q - (-q.1 / 2)⁻¹ * (-(1 / 2))) * partialV R φ q -
            ((r q)⁻¹ * partialV R r q - (-q.1 / 2)⁻¹ * dvRA c Λ q) * partialU R φ q
        (∀ p ∈ R,
          2 * partialU R (partialV R ψ) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R ψ p +
            (-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R ψ p = Err p) ∧
        (∀ q ∈ P,
          2 * partialU P (partialV P ψV) q - |q.1|⁻¹ * partialV P ψV q +
            (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * n - 1) + kappaLN n c Λ * |q.1| ^ (c ^ 2 + 1)) *
              partialU P ψV q = 2 * (n : ℝ) * |q.2| ^ (2 * n - 1) * Err (w q)) := by
  obtain ⟨UR, hUR, HR⟩ := regionII_radius_positive_of_curveData n hn Λ hΛ A hA
  obtain ⟨UW, hUW, HW⟩ := differenceEquationPsi_weighted_sourceCharts n hn Λ hΛ A hA
  obtain ⟨UI, hUI, HI⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UC, hUC, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  obtain ⟨U, hU, HU⟩ := common_positive_cutoff [UR, UW, UI, UC] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U, hU, ?_⟩
  intro c hc uIn huIn Ω2 r φ RI R S θC φC hSol hData
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1, HU UR (by simp)], huIn.2⟩
  have huW : uIn ∈ Ico (-UW) 0 := ⟨by linarith [huIn.1, HU UW (by simp)], huIn.2⟩
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1, HU UI (by simp)], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1, HU UC (by simp)], huIn.2⟩
  have hcn := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hRI := HI c hc uIn huI S Ω2 r φ subset_union_left hSol
  have hR : UniqueDiffOn ℝ R := Phias301.regionII_uniqueDiffOn hcn hΛ
  have hII := Model2.isDoubleNullSolution_mono hSol (show R ⊆ S from subset_union_right) hR
  have hcurveI : curveC c Λ uIn ⊆ RI :=
    fun p hp => (HC c hc uIn huC Ω2 r φ hData p hp).1
  have hcurveR : curveC c Λ uIn ⊆ R := by
    intro p hp
    obtain ⟨hu, hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hp
    refine ⟨hu.1, hu.2, hv.ge, ?_⟩
    rw [hv]
    exact Riixi300.xi_vCurve_neg_of_neg hcn hΛ hu.2
  have hDataS := Rii283.Xi.hasCurveCData_extension hSol hRI.2.1
    (show RI ⊆ S from subset_union_left) hcurveI hData
  have hDataR : HasCurveCData c Λ uIn R A Ω2 r φ := by
    intro p hp
    have hpR := hcurveR hp
    have hpS : p ∈ S := Or.inr hpR
    have hφd := hSol.2.2.2.2.1.differentiableOn (by norm_num) p hpS
    have hrd := hSol.2.2.2.1.differentiableOn (by norm_num) p hpS
    have hφeq := XiOde.partials_restrict (show R ⊆ S from subset_union_right) (hR p hpR) hφd
    have hreq := XiOde.partials_restrict (show R ⊆ S from subset_union_right) (hR p hpR) hrd
    simpa only [hφeq.1, hφeq.2, hreq.1, hreq.2] using hDataS p hp
  have hr : ∀ p ∈ R, r p ≠ 0 :=
    fun p hp => (HR c hc uIn huR Ω2 r φ hII hDataR p hp).ne'
  have H := HW c hc uIn huW Ω2 r φ hRI hData hII
  constructor
  · intro p hp
    exact mul_left_cancel₀ (hr p hp) (H.1 p hp)
  · intro q hq
    have hp : Eiib299.chartW n q ∈ R := by
      obtain ⟨p, hp, rfl⟩ := hq
      simpa only [Eiib299.chartW, SmallB151.negPow_coordV (by omega : 1 ≤ n) hp.2.2.2.le]
        using hp
    exact mul_left_cancel₀ (hr _ hp) (H.2 q hq)

end CriticalCollapse.RiiOwnerA
