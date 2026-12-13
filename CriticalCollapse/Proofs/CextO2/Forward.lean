module

public import CriticalCollapse.Proofs.CextO.ForwardGauge
public import CriticalCollapse.Proofs.CextO2.DataClass
public import CriticalCollapse.Proofs.C3Gauge.Common

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO

/-- The regularity clause (i) consumed from graph node C3-UPG,
. This unfrozen interface retains its development,
Y3 data, closed-triangle and positive-radius-derivative hypotheses exactly;
it is a missing predecessor statement, not an extra source assumption. -/
def ClosedTriangleUpgradeStatement : Prop :=
  ∀ (Λ α R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
    Λ < 0 → 1/2 < α → α < 1 → 0 < R → YClass.MemY3 α R d →
    IsDevelopment 2 Λ R d D Ω r φ →
    ∀ a : ℝ, 0 < a → a ≤ 2*R → centreTriangle 0 a ⊆ D →
    (∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) →
    ContDiffOn ℝ 3 Ω (centreTriangle 0 a) ∧
    ContDiffOn ℝ 4 r (centreTriangle 0 a) ∧
    ContDiffOn ℝ 3 φ (centreTriangle 0 a)

/-- Graph node A:classicalContinuation#dvr-positive, used by C3-FWD
: the positive outgoing
radius derivative on the entire closed T follows from the C2 development
and Lambda <= 0. The top vertex and all boundary edges are included. -/
theorem classicalContinuation_outgoingPositive {Λ R : ℝ} {d : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ ≤ 0)
    (hdev : IsDevelopment 2 Λ R d (domainOfDependence R) Ω r φ) :
    ∀ p ∈ domainOfDependence R, 0 < partialV (domainOfDependence R) r p := by
  have hs := hdev.2.2.2.2.2.1
  have hc : DoubleNull.HasRegularCentreOn Λ (domainOfDependence R) centerLine Ω r := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      exact (hdev.2.2.2.2.2.2.1 p hp.1).2.mpr hp.2
    · intro p hp
      have hh := hdev.2.2.2.2.2.2.1 p hp.1
      exact lt_of_le_of_ne hh.1 (Ne.symm (fun hz => hp.2 (hh.2.mp hz)))
    · intro p hp
      exact hdev.2.2.2.2.2.2.2.1 p hp.1 hp.2
  exact C3Gauge.c3G_outgoingPositive hΛ (by linarith [hdev.1]) hs hc

/-- Graph node A:classicalContinuation#apply-c3-upg, consumed by C3-FWD
: all elementary/data/positivity inputs are discharged
from landed results. The only remaining premise is the regularity clause
of the real C3-UPG predecessor, on arbitrary closed centre triangles. -/
theorem classicalContinuation_of_upgrade
    (hUpgrade : ClosedTriangleUpgradeStatement) : ClassicalContinuationStatement := by
  intro Λ hΛ R d hd α hα K hHolder Ω r φ hdev
  let β := min α (3/4)
  obtain ⟨hβ0,hβ1,hdY,_⟩ := classicalContinuation_dataClass hdev.1 hα hd hHolder
  obtain ⟨hΩ,hr,hφ⟩ := hUpgrade Λ β R d (domainOfDependence R) Ω r φ
    hΛ hβ0 hβ1 hdev.1 hdY hdev (2*R) (by linarith [hdev.1]) le_rfl
    (Subset.refl _) (classicalContinuation_outgoingPositive hΛ.le hdev)
  have hs := hdev.2.2.2.2.2.1
  apply c3Fwd_isDevelopment_three_of_solution hdev
  exact ⟨by norm_num, hs.2.1, hΩ, hr, hφ, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩

end CriticalCollapse.CextO2
