module

public import CriticalCollapse.Proofs.RiiOwnerA.CoefficientSource
public import CriticalCollapse.Proofs.RiiOwnerA.ScalarBounds
public import CriticalCollapse.Proofs.RiiOwnerA.ApproxRegularity
public import CriticalCollapse.Proofs.RiiOwnerA.ChartContinuity
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapWave
public import CriticalCollapse.Proofs.Faest305.FaEstimate

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1690–1734): all five pointwise and continuity
inputs for the actual frozen source chart, with a common constant before
fields, points, bootstrap corners, and energy exponents. -/
theorem actual_source_chart_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ L > 0,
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
      ∀ p ∈ E, coordV n (vCurve c Λ p.1) < coordV n p.2 →
      let P := regionIIRect n c Λ uIn p.1 (coordV n p.2)
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let R := regionII c Λ uIn
    let w := Eiib299.chartW n
    let Fa : ℝ × ℝ → ℝ := fun q =>
      2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
        (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
    let a : ℝ × ℝ → ℝ := fun q => (r q)⁻¹ * partialU D r q - (-q.1 / 2)⁻¹ * (-(1 / 2))
    let b : ℝ × ℝ → ℝ := fun q => (r q)⁻¹ * partialV D r q - (-q.1 / 2)⁻¹ * dvRA c Λ q
    let weight : ℝ × ℝ → ℝ := fun q => |q.2| ^ (2 * n - 1)
    let F : ℝ × ℝ → ℝ := fun q => weight q * Fa (w q)
    let A : ℝ × ℝ → ℝ := fun q => a (w q)
    let B : ℝ × ℝ → ℝ := fun q => weight q * b (w q)
    let theta : ℝ × ℝ → ℝ := fun q => 2 * (n : ℝ) * weight q * partialV R φa (w q)
    let eta : ℝ × ℝ → ℝ := fun q => partialU R φa (w q)
    ContinuousOn F P ∧ ContinuousOn A P ∧ ContinuousOn B P ∧
    ContinuousOn theta P ∧ ContinuousOn eta P ∧
    (∀ q ∈ P,
      |F q| ≤ L * (|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (c ^ 2)) ∧
      |A q| ≤ L * |q.1| ^ (c ^ 2) ∧
      |B q| ≤ L * |q.1| ^ (1 - alphaC c) * (|q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 2)) ∧
      |theta q| ≤ L * |q.1| ^ (-(1 / 2) : ℝ) * |q.2| ^ ((n : ℝ) - 1) ∧
      |eta q| ≤ L * |q.1| ^ (-1 : ℝ)) := by
  obtain ⟨UK, hUK, CK, hCK, HK⟩ := normalized_radius_coefficients n hn Λ hΛ A hA
  obtain ⟨US, hUS, CS, hCS, HS⟩ := scalar_leading_bounds n hn Λ hΛ A hA
  obtain ⟨UF, hUF, CF, hCF, HF⟩ := Faest305.dvPhiALeadingAsymptotic_faEstimate n hn Λ hΛ A hA
  obtain ⟨UA, hUA, HA⟩ := approximate_field_contDiff n hn Λ hΛ A hA
  obtain ⟨UL, hUL, HL⟩ := bootstrap_radius_lower n hn Λ hΛ A hA
  obtain ⟨UR, hUR, HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨L, hL, HInputs⟩ := Riia291.source_chart_inputs n hn CF CK CK CS hCF.le hCK.le hCK.le hCS.le
  obtain ⟨U, hU, HU⟩ := common_positive_cutoff [UK, US, UF, UA, UL, UR] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U, hU, L, hL, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E D hSol hData hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have huK : uIn ∈ Ico (-UK) 0 := ⟨by linarith [huIn.1, HU UK (by simp)], huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1, HU US (by simp)], huIn.2⟩
  have huF : uIn ∈ Ico (-UF) 0 := ⟨by linarith [huIn.1, HU UF (by simp)], huIn.2⟩
  have huA : uIn ∈ Ico (-UA) 0 := ⟨by linarith [huIn.1, HU UA (by simp)], huIn.2⟩
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith [huIn.1, HU UL (by simp)], huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1, HU UR (by simp)], huIn.2⟩
  have hRI := HR c hc uIn huR D Ω2 r φ subset_union_left hSol
  have hcoeff := HK c hc uIn huK Ω2 r φ uTilde vTilde hTilde hSol hData hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have hscalar := HS c hc uIn huS Ω2 r φ hRI hData
  have hfa := HF c hc uIn huF Ω2 r φ hRI hData
  have happrox := HA c hc uIn huA Ω2 r φ hRI hData
  have hrad := HL c hc uIn huL Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
  intro p hp hnd P RI θC φC φa R w Fa a b weight F A B theta eta
  have hmapE : MapsTo w P E := Rii283.Bulk.chart_rect_mapsTo_boot hn hc hΛ hTilde hp
  have hmapR : MapsTo w P R := fun _ hq => (hmapE hq).1
  have hmapD : MapsTo w P D := fun _ hq => Or.inr (hmapE hq)
  have hrne : ∀ q ∈ P, r (w q) ≠ 0 := by
    intro q hq
    have hx : 0 < |(w q).1| := abs_pos.mpr (hmapR hq).2.1.ne
    exact ((by positivity : 0 < |(w q).1| / 4).trans_le (hrad _ (hmapE hq))).ne'
  obtain ⟨hF, hA, hB, htheta, heta⟩ := actual_chart_coefficients_continuous
    (Phia285.canonicalParameter_bounds hn hc).2.2 hΛ hSol hmapD hmapR happrox hrne
  refine ⟨hF, hA, hB, htheta, heta, ?_⟩
  intro q hq
  have hq0 : q.2 < 0 := ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn q).1 hq.1).2.2.2
  have hV : coordV n (w q).2 = q.2 := by
    change coordV n (-|q.2| ^ (2 * n)) = q.2
    exact SmallB151.coordV_negPow (by omega : 1 ≤ n) hq0.le
  have hFa := (hfa (w q) (hmapR hq)).2.2
  have hsc := hscalar (w q) (hmapR hq)
  rw [hV] at hFa hsc
  have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; rfl
  apply HInputs c hc q hq0 Fa a b (partialU R φa) (partialV R φa) hFa
    (hcoeff (w q) (hmapE hq)).1 (hcoeff (w q) (hmapE hq)).2
    (by simpa only [← hcast, Real.rpow_natCast, mul_assoc, w, Eiib299.chartW] using hsc.2) hsc.1

end CriticalCollapse.RiiOwnerA
