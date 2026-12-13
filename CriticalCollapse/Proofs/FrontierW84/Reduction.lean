module

public import CriticalCollapse.Proofs.FrontierW81.Existence
public import CriticalCollapse.Proofs.Bp225.Dodp
public import CriticalCollapse.Proofs.Chi.Profile
public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.B0ChainC.Boundary
public import CriticalCollapse.Proofs.Bpx292.Reduction

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.FrontierW84

open Set B0 B0ChainB B0x287 Bpx292 Elem FrontierBP Geom

/-- Graph node BP-RED (BRANCH-POSITIVE L322–335), with the centre segment
written in the ambient model coordinates. The background fields are the
standing B0 solution in its model gauge. -/
theorem bpRed {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ uIn V0 : ℝ} (huIn : uIn < 0) {Ωb rb φb : ℝ × ℝ → ℝ}
    (hsol : IsB0Solution n Λ uIn V0 Ωb rb φb)
    (hext : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) rb p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
    let rIn := gaugeF uIn rb Vflat / 2
    let vStar := gaugeF uIn rb 0
    let φ₀ := initialScalar n uIn V0 rb φb
    let Ω₀ := gaugeLapse n uIn V0 Ωb rb
    let r₀ := gaugeRadius n uIn V0 rb
    let Φ₀ := gaugeScalar n uIn V0 rb φb
    let bΓ := (vStar, vStar)
    let Tρ := domainOfDependence (vStar / 2)
    ∀ (lam : ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω r φ →
      (D ∩ Tρ = Tρ \ {bΓ} ∧
        EqOn Ω Ω₀ (Tρ \ {bΓ}) ∧ EqOn r r₀ (Tρ \ {bΓ}) ∧ EqOn φ Φ₀ (Tρ \ {bΓ})) ∧
      (bΓ ∉ D ∧
        D ∩ centerLine = {p | 0 ≤ p.1 ∧ p.1 < vStar ∧ p.1 = p.2} ∧
        centerEndpoint D = {bΓ} ∧ IsFirstSingularPoint rIn D bΓ ∧
        vStar < 2 * rIn ∧ D ≠ domainOfDependence rIn) ∧
      (∀ p ∈ D, p.1 < vStar) ∧
      (∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D ∧
        Ω (u, vStar) = Ω₀ (u, vStar) ∧ r (u, vStar) = r₀ (u, vStar) ∧
        φ (u, vStar) = Φ₀ (u, vStar)) := by
  intro rIn vStar φ₀ Ω₀ r₀ Φ₀ bΓ Tρ lam D Ω r φ hD
  have hGauge := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hsol hext
  have hv : vStar ∈ Ioo 0 (2 * rIn) := ⟨hGauge.2.2.1.1, hGauge.2.2.1.2.1⟩
  let D₀ := gaugeD rIn vStar
  obtain ⟨_, hBoundary, hCenter, hCorner, hFirst, hProper, hOutgoing, hNonempty,
    hRight, _, hSingular, hEdge, _⟩ := B0ChainC.b0Bdry hv.1 hv.2
      (show D₀ = domainOfDependence rIn ∩ {p | p.1 < vStar} from rfl)
  obtain ⟨hTriangle, ⟨hVertex, hLine, hEndpoint, hPoint, hNotFull⟩, hU, hCone⟩ :=
    Bpx292.bpRed_of_inputs hΛ hv (show D₀ = _ from rfl)
      (FrontierW81.bpExistLam hn hΛ huIn hsol hext hVflat)
      (b0Allmax_fromSolution_of_inputs hn hΛ huIn hVflat hsol hext)
      ⟨hBoundary, hCenter, hFirst, hCorner, hProper, ⟨hOutgoing, hNonempty, hRight⟩,
        hSingular, hEdge⟩
      (b0c n) (Function.invFunOn (gaugef n uIn rb) (Ico uIn 0))
      (b0Blowup_fromSolution_of_inputs hn hΛ huIn hsol hext (hVflat.1.trans_le hVflat.2))
      lam hD
  exact ⟨hTriangle, ⟨hVertex, hLine, hEndpoint, hPoint, hv.2, hNotFull⟩, hU, hCone⟩

/-- Graph node BP-RED (BRANCH-POSITIVE L325), literal obstruction:
the full real diagonal below the endpoint contains a point outside every
model development triangle. -/
theorem bpRed_literal_center_obstruction {rIn vStar : ℝ} {D : Set (ℝ × ℝ)}
    (hD : D ⊆ domainOfDependence rIn) :
    D ∩ centerLine ≠ {p | p.1 < vStar ∧ p.1 = p.2} := by
  intro heq
  let s := min vStar 0 - 1
  have hs : s < vStar := sub_lt_self _ zero_lt_one |>.trans_le (min_le_left _ _)
  have hs₀ : s < 0 := sub_lt_self _ zero_lt_one |>.trans_le (min_le_right _ _)
  have hp : (s, s) ∈ D ∩ centerLine := heq.symm ▸
    (show (s, s) ∈ {p : ℝ × ℝ | p.1 < vStar ∧ p.1 = p.2} from ⟨hs, rfl⟩)
  exact (not_lt_of_ge (hD hp.1).1) hs₀

end CriticalCollapse.FrontierW84
