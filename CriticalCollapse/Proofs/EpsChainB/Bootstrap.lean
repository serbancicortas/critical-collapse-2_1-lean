module

public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Section4.CoordV

@[expose] public section
namespace CriticalCollapse.EpsChainB
open Set MeasureTheory

/-- Source L.2561–2572: the full first strip expressed in the background
`(u,V)` chart, with `u_epsilon=-2^(-1/epsilon)` and
`v_epsilon=v_C_epsilon(u_epsilon)`. No bootstrap subdomain is substituted. -/
noncomputable def firstStripV (n : ℕ) (c Λ uIn ε : ℝ) : Set (ℝ × ℝ) :=
  let a := Elem.uEps ε
  B0.toUV n '' (NCData.regionIIEps uIn a c Λ ε ∩
    {p | p.2 ≤ NCData.vCurveEps c Λ ε a})

/-- Source L.2575: the first difference energy, including both its
outgoing flux and spacetime integral. All derivatives are within the
first-strip domain and use the landed difference operator. -/
noncomputable def differenceEnergyV (n : ℕ) (c Λ uIn ε : ℝ)
    (φε φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let S := firstStripV n c Λ uIn ε
  let F := NCData.differenceV S n ε φε (fun q => (1-ε)*φ q)
  (∫ V in coordV n (NCData.vCurveEps c Λ ε p.1)..p.2, |F (p.1,V)|^2) +
    ∫ u in p.1..uCurve (NCData.cEps c ε) Λ (B0.b0vOfV n p.2),
      ∫ V in coordV n (NCData.vCurveEps c Λ ε u)..p.2, |u|⁻¹*|F (u,V)|^2

/-- Source L.2576: the incoming weighted difference energy, using the
within-domain `D_u` operator and the source matching-curve endpoint. -/
noncomputable def differenceEnergyU (n : ℕ) (c Λ uIn ε : ℝ)
    (φε φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let S := firstStripV n c Λ uIn ε
  ∫ u in p.1..uCurve (NCData.cEps c ε) Λ (B0.b0vOfV n p.2),
    |u|^(c^2)*|NCData.differenceU S φε (fun q => (1-ε)*φ q) (u,p.2)|^2

/-- Graph node P:region-ii-epsilon-part-1-proposition#difference-bootstrap-closure
(source L.2575–2578): conditional assembly from the complete conclusions of
`#improve-a1-a2-energy`, `#improve-a3-gamma`, and `#improve-a4-dvr`.
Each supplier is on the whole first strip and has its constant before
`uIn` and `epsilon`; both energy clauses are retained. This theorem does
not replace the supplier proofs or O2-BOOT's continuation argument. -/
theorem regionIIEpsilonPart1Proposition_differenceBootstrapClosure_of_inputs
    (n : ℕ) (c Λ η U E : ℝ) (ε₁ : ℝ → ℝ)
    (rε φε γε : ℝ → ℝ → ℝ × ℝ → ℝ) (r φ γ : ℝ × ℝ → ℝ)
    (hImproveA1A2Energy : ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ ε, 0 < ε → ε < min E (ε₁ uIn) →
      ∀ p ∈ firstStripV n c Λ uIn ε,
        differenceEnergyV n c Λ uIn ε (φε uIn ε) φ p ≤
          C*ε^2*|p.1|^(2-(8*(n : ℝ)-1)/(2*(n : ℝ)^2)-2*η) ∧
        differenceEnergyU n c Λ uIn ε (φε uIn ε) φ p ≤
          C*ε^2*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*η))
    (hImproveA3Gamma : ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ ε, 0 < ε → ε < min E (ε₁ uIn) →
      ∀ p ∈ firstStripV n c Λ uIn ε,
        |(γε uIn ε p)⁻¹-(γ p)⁻¹| ≤
          C*ε*(|B0.b0vOfV n p.2/p.1|^(c^2-η)+|p.1|^(2-η)))
    (hImproveA4Dvr : ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ ε, 0 < ε → ε < min E (ε₁ uIn) →
      ∀ p ∈ firstStripV n c Λ uIn ε,
        |NCData.differenceV (firstStripV n c Λ uIn ε) n ε (rε uIn ε) r p| ≤
          C*ε*(|p.2|^(2*(n : ℝ)-1-η)+|p.1|^(c^2+2-η))) :
    ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ ε, 0 < ε → ε < min E (ε₁ uIn) →
      ∀ p ∈ firstStripV n c Λ uIn ε,
        differenceEnergyV n c Λ uIn ε (φε uIn ε) φ p ≤
          C*ε^2*|p.1|^(2-(8*(n : ℝ)-1)/(2*(n : ℝ)^2)-2*η) ∧
        differenceEnergyU n c Λ uIn ε (φε uIn ε) φ p ≤
          C*ε^2*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*η) ∧
        |(γε uIn ε p)⁻¹-(γ p)⁻¹| ≤
          C*ε*(|B0.b0vOfV n p.2/p.1|^(c^2-η)+|p.1|^(2-η)) ∧
        |NCData.differenceV (firstStripV n c Λ uIn ε) n ε (rε uIn ε) r p| ≤
          C*ε*(|p.2|^(2*(n : ℝ)-1-η)+|p.1|^(c^2+2-η)) := by
  obtain ⟨C₁,hC₁,h₁⟩ := hImproveA1A2Energy
  obtain ⟨C₃,hC₃,h₃⟩ := hImproveA3Gamma
  obtain ⟨C₄,hC₄,h₄⟩ := hImproveA4Dvr
  refine ⟨C₁+C₃+C₄, by positivity, ?_⟩
  intro uIn huIn ε hε hsmall p hp
  obtain ⟨he₁,he₂⟩ := h₁ uIn huIn ε hε hsmall p hp
  have he₃ := h₃ uIn huIn ε hε hsmall p hp
  have he₄ := h₄ uIn huIn ε hε hsmall p hp
  refine ⟨he₁.trans ?_, he₂.trans ?_, he₃.trans ?_, he₄.trans ?_⟩
  all_goals (gcongr; linarith)

end CriticalCollapse.EpsChainB
