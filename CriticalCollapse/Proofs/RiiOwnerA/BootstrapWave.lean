module

public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapRadius
public import CriticalCollapse.Proofs.RiiOwnerA.ChartWaveSource
public import CriticalCollapse.Proofs.Rii283.BulkSourceGeometry
public import CriticalCollapse.Proofs.Duphia302.Regularity

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300

/-- Graph nodes P:main-proposition-region-ii#difference-equation-psi and the
A1/A2 energy improvements (arXiv v1 L.1539–1550, L.1550, L.1645): the actual source
bootstrap hypotheses discharge radius positivity and all approximate/chart C²
regularity, giving the normalized chart equation without an added field premise.
The isolated difference node retains its separate weaker-contract obligation. -/
theorem differenceEquationPsi_bootstrap_chart (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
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
      ∀ p ∈ E, coordV n (vCurve c Λ p.1) < coordV n p.2 →
      let P := regionIIRect n c Λ uIn p.1 (coordV n p.2)
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let R := regionII c Λ uIn
    let w := Eiib299.chartW n
    let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
    let Fa : ℝ × ℝ → ℝ := fun q =>
      2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
        (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
    let a : ℝ × ℝ → ℝ := fun q => (r q)⁻¹ * partialU S r q - (-q.1 / 2)⁻¹ * (-(1 / 2))
    let b : ℝ × ℝ → ℝ := fun q => (r q)⁻¹ * partialV S r q - (-q.1 / 2)⁻¹ * dvRA c Λ q
    let weight : ℝ × ℝ → ℝ := fun q => |q.2| ^ (2 * n - 1)
    let F : ℝ × ℝ → ℝ := fun q => weight q * Fa (w q)
    let A : ℝ × ℝ → ℝ := fun q => a (w q)
    let B : ℝ × ℝ → ℝ := fun q => weight q * b (w q)
    let theta : ℝ × ℝ → ℝ := fun q => 2 * (n : ℝ) * weight q * partialV R φa (w q)
    let eta : ℝ × ℝ → ℝ := fun q => partialU R φa (w q)
    ContDiffOn ℝ 2 ψ P ∧ ∀ q ∈ P,
      2 * partialU P (partialV P ψ) q - |q.1|⁻¹ * partialV P ψ q +
        (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * n - 1) +
          kappaLN n c Λ * |q.1| ^ (c ^ 2 + 1)) * partialU P ψ q =
        2 * (n : ℝ) * Riia291.chartError n F A B theta eta (partialU P ψ) (partialV P ψ) q := by
  obtain ⟨UL, hUL, HL⟩ := bootstrap_radius_lower n hn Λ hΛ A hA
  obtain ⟨UR, hUR, HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UC, hUC, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  obtain ⟨U, hU, HU⟩ := common_positive_cutoff [UL, UR, UC] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  refine ⟨U, hU, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E S hSol hDataRI hBoot
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith [huIn.1, HU UL (by simp)], huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1, HU UR (by simp)], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1, HU UC (by simp)], huIn.2⟩
  have hRI := HR c hc uIn huR S Ω2 r φ subset_union_left hSol
  have hcurve := HC c hc uIn huC Ω2 r φ hDataRI
  have hrad := HL c hc uIn huL Ω2 r φ uTilde vTilde hTilde hSol hDataRI hBoot
  intro p hp hnd P RI θC φC φa
  have hcBounds := Phia285.canonicalParameter_bounds hn hc
  have hcn := hcBounds.2.2
  obtain ⟨hθ, _⟩ := Rii283.scalarApproxOnCurveC_trace_regularity hcn hΛ huIn.2 Ω2 r φ hRI hcurve
  have hφC2 : ContDiffOn ℝ 2 φC (Ico uIn 0) :=
    Duphia302.phiC_contDiffOn_two hcn RI φ hRI.2.2.2.2.1 (fun u hu =>
      (hcurve (u, vCurve c Λ u) (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩)).1)
  have hφa2 : ContDiffOn ℝ 2 φa (regionII c Λ uIn) :=
    Duphia302.phiA_contDiffOn_two hcn hcBounds.2.1 hΛ huIn.2 θC φC hθ hφC2
  have hpP : (p.1, coordV n p.2) ∈ regionIIV n c Λ uIn := ⟨p, hp.1, rfl⟩
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hpP hnd
  have hmapE : MapsTo (Eiib299.chartW n) P E := Rii283.Bulk.chart_rect_mapsTo_boot hn hc hΛ hTilde hp
  have hmapS : MapsTo (Eiib299.chartW n) P S := fun _ hq => Or.inr (hmapE hq)
  have hmapR : MapsTo (Eiib299.chartW n) P (regionII c Λ uIn) := fun _ hq => (hmapE hq).1
  have hneg (q : ℝ × ℝ) (hq : q ∈ P) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn q).1 hq.1).2.2.2
  have hrne : ∀ q ∈ P, r (Eiib299.chartW n q) ≠ 0 := by
    intro q hq
    have hx : 0 < |(Eiib299.chartW n q).1| := abs_pos.mpr (hmapR hq).2.1.ne
    exact ((by positivity : 0 < |(Eiib299.chartW n q).1| / 4).trans_le (hrad _ (hmapE hq))).ne'
  exact differenceEquationPsi_actual_chart hn hc hΛ hgeom.1 hSol hmapS hmapR hneg hφa2 hrne

end CriticalCollapse.RiiOwnerA
