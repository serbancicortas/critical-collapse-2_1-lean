module

public import CriticalCollapse.Proofs.CextO2.Persistence
public import CriticalCollapse.Proofs.CextO2.Forward
public import CriticalCollapse.Proofs.CextO2.FarTop
public import CriticalCollapse.Proofs.CextO2.LocalGauge

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO
open scoped ENNReal

/-- Graph node GT-CT-CEXT-O, conditional handoff
: all extension outputs
follow once the three remaining analytic persistence outputs are proved.
J-closure, monotonicity, discrete iteration and the complete extension are
proved inside the imported chain. All source hypotheses are retained. -/
theorem gtCtCextO_of_iteration_inputs
    (Λ α R M K : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ)
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hR : 0 < R) (hM : 0 ≤ M)
    (hd : YClass.MemY α R d) (hdNorm : YClass.yNorm α R d ≤ M)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ho : topVertex R ∉ D) (hfill : puncturedTriangle R ⊆ D)
    (hK : ∀ p ∈ puncturedTriangle R,
      |partialU D φ p|+|partialV D φ p| ≤ K ∧
      K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
      K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
      K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K)
    {ε A B b : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hbase : ∀ τ ∈ Ioo 0 (2*R), τ ≤ 3*ε → truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal b)
    (hstep : ∀ τ ∈ Ioo 0 (2*R), 3*ε < τ → truncatedTopTwo α τ Ω r φ < ⊤ →
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal B+ENNReal.ofReal A*truncatedTopTwo α (τ-ε) Ω r φ)
    (hopen : ∀ τ ∈ Ioo 0 (2*R), truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ s ∈ Ioo τ (2*R), truncatedTopTwo α s Ω r φ < ⊤) :
    ∃ Ω' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω' Ω D ∧ EqOn r' r D ∧ EqOn φ' φ D ∧
      IsDevelopment 2 Λ R d (domainOfDependence R) Ω' r' φ' ∧
      domainOfDependence R = D ∪ {topVertex R} ∧
      r' (topVertex R) = 0 ∧ hawkingMass Λ (domainOfDependence R) Ω' r' (topVertex R) = 0 := by
  exact CextO.gtCtCextO_of_inputs Λ α R M K d D Ω r φ hΛ hα hR hM hd hdNorm hdev ho hfill hK
    (persistenceTopTwoBound_of_iteration_inputs hdev hfill hα.1 hε hA hB hb hbase hstep hopen)

/-- Graph node C3-FWD, conditional handoff through its source upgrade
(502,527): landed
results discharge the elementary data-class and outgoing-radius positivity
inputs of continuation. The three remaining real producers are C3-UPG(i),
actual C3-D1, and the full-triangle maximal C2 development. -/
theorem c3Fwd_of_upgrade_inputs (hUpgrade : ClosedTriangleUpgradeStatement)
    {n : ℕ} (hn : 4 ≤ n) {Λ εfam ε V0 : ℝ} (hΛ : Λ < 0) (hε : ε ∈ Ioo 0 εfam)
    {rbg φbg Ω r φ : ℝ × ℝ → ℝ}
    (hD1 : ContDiffOn ℝ 3 (fun v => forwardDatum n rbg φbg V0 ε (v/2))
        (Icc 0 (2*forwardRadius rbg V0 ε)) ∧
      ∃ C : ℝ, ∀ x ∈ Icc 0 (2*forwardRadius rbg V0 ε), ∀ y ∈ Icc 0 (2*forwardRadius rbg V0 ε),
        |iteratedDerivWithin 3 (fun v => forwardDatum n rbg φbg V0 ε (v/2))
            (Icc 0 (2*forwardRadius rbg V0 ε)) x -
          iteratedDerivWithin 3 (fun v => forwardDatum n rbg φbg V0 ε (v/2))
            (Icc 0 (2*forwardRadius rbg V0 ε)) y| ≤ C*|x-y|^forwardHolderExponent n)
    (hmax : IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε)
      (forwardDatum n rbg φbg V0 ε) (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ) :
    IsMaximalDevelopment 3 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ ∧
      ContDiffOn ℝ 3 Ω (domainOfDependence (forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 4 r (domainOfDependence (forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 3 φ (domainOfDependence (forwardRadius rbg V0 ε)) := by
  have hdev := c3Fwd_from_modelGauge_of_inputs (classicalContinuation_of_upgrade hUpgrade)
    hn hΛ hε hD1 hmax
  exact ⟨isMaximalDevelopment_of_fullTriangle hdev,c3Fwd_component_regularities hdev⟩

end CriticalCollapse.CextO2
