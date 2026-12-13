module

public import CriticalCollapse.Proofs.RiiOwnerA.RadiusFirstZero
public import CriticalCollapse.Proofs.RiiOwnerA.CurveDataOnDomain
public import CriticalCollapse.Proofs.RiiOwnerA.RelativeAlgebra
public import CriticalCollapse.Proofs.Rii283.DifferenceEquation

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.825, L.1305–1311, L.1481): the complete curve-data predecessor
implies positive radius throughout Region II, uniformly in both c signs.
No positivity or centre-data hypothesis is added. -/
theorem regionII_radius_positive_of_curveData (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionII c Λ uIn) Ω2 r φ →
      HasCurveCData c Λ uIn (regionII c Λ uIn) A Ω2 r φ →
      ∀ p ∈ regionII c Λ uIn, 0 < r p := by
  obtain ⟨UC, hUC, HC⟩ := curve_data_inputs_on_domain n hn Λ hΛ A hA
  obtain ⟨UG, hUG, HG⟩ := riiBc_domain n hn Λ hΛ
  refine ⟨min UC UG, lt_min hUC hUG, ?_⟩
  intro c hc uIn huIn Ω2 r φ hSol hData
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1, min_le_left UC UG], huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1, min_le_right UC UG], huIn.2⟩
  have hcn := (Phia285.canonicalParameter_bounds hn hc).2.2
  apply regionII_radius_positive_from_curve hcn hΛ hSol
  · intro p hp
    have hmem : p ∈ regionI c Λ uIn ∪ regionII c Λ uIn := Or.inr hp
    rw [HG c hc uIn huG] at hmem
    exact hmem.2.1
  · intro p hp
    exact (HC c hc uIn huC (regionII c Λ uIn) Ω2 r φ hData p hp).2

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.824, L.1481): the exact zero-radius compatibility condition
follows from the full curve-data conclusion, with no extra premise. -/
theorem differenceEquationPsi_zeroRadiusCompatibility (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionII c Λ uIn) Ω2 r φ →
      HasCurveCData c Λ uIn (regionII c Λ uIn) A Ω2 r φ →
      ∀ p ∈ regionII c Λ uIn, r p = 0 →
        partialU (regionII c Λ uIn) (partialV (regionII c Λ uIn) φ) p = 0 := by
  obtain ⟨U, hU, HR⟩ := regionII_radius_positive_of_curveData n hn Λ hΛ A hA
  refine ⟨U, hU, ?_⟩
  intro c hc uIn huIn Ω2 r φ hSol hData p hp hz
  exact False.elim ((HR c hc uIn huIn Ω2 r φ hSol hData p hp).ne' hz)

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1539–1550): both unweighted source equations with literal Fa, Err,
and kappa, proved from the full system and the FULL curve-data conclusion.
The traces are taken within Region II. The common cutoff precedes either
canonical sign, the initial time and all fields; no Region I solution or
centre-data binder occurs, and radius cancellation is discharged internally. -/
theorem differenceEquationPsi (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV R φ (uCurve c Λ v, v) / partialV R r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      IsDoubleNullSolution 2 Λ R Ω2 r φ →
      HasCurveCData c Λ uIn R A Ω2 r φ →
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
  obtain ⟨UC, hUC, HC⟩ := curve_data_inputs_on_domain n hn Λ hΛ A hA
  refine ⟨min UR UC, lt_min hUR hUC, ?_⟩
  intro c hc uIn huIn Ω2 r φ R θC φC hSol hData
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1, min_le_left UR UC], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1, min_le_right UR UC], huIn.2⟩
  have hcn := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hcurve : ∀ p ∈ curveC c Λ uIn, p ∈ R ∧ 0 < r p ∧ 0 < partialV R r p := by
    intro p hp
    obtain ⟨hu, hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hp
    have hv0 : p.2 < 0 := by rw [hv]; exact Riixi300.xi_vCurve_neg_of_neg hcn hΛ hu.2
    refine ⟨⟨hu.1, hu.2, hv.ge, hv0⟩, (HC c hc uIn huC R Ω2 r φ hData p hp).2⟩
  obtain ⟨hθ, hφC⟩ := curve_trace_regularity_on_domain hcn hΛ huIn.2 R Ω2 r φ hSol hcurve
  exact Rii283.differenceEquationPsi_of_inputs n hn c Λ uIn hc hΛ huIn.2 Ω2 r φ θC φC hθ hφC
    hSol (fun p hp => (HR c hc uIn huR Ω2 r φ hSol hData p hp).ne')

end CriticalCollapse.RiiOwnerA
