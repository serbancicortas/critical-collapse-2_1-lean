module

public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian
public import CriticalCollapse.Proofs.EpsChainB.PowerChartRadialJets

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData Elem DoubleNull BdBondi

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
source L.2561 and RIIE1-CLOSE section 3: the literal first strip and its
actual source power image form a null reparametrisation at every finite
order. Negativity follows from the source endpoint, with no separate
chart-domain assumption. This is a chart construction, not PDE existence. -/
theorem firstStripPower_nullReparam {c Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (heps : 0 < eps) (hc : cEps c eps ≠ 0)
    (ha : (cEps c eps)^2 < 1) (k : ℕ) :
    let D := {q : ℝ × ℝ | q ∈ regionIIEps uIn (uEps eps) c Λ eps ∧
      q.2 ≤ vCurveEps c Λ eps (uEps eps)}
    let p := 1-(cEps c eps)^2
    IsNullReparam k id id (negativePowerChart p) (negativePowerChart p⁻¹)
      univ univ (Iio 0) (Iio 0) D
      ((fun q : ℝ × ℝ => (q.1,negativePowerChart p q.2)) '' D) := by
  intro D p
  exact negativePowerChart_nullReparam (sub_pos.mpr ha)
    (firstStrip_negativeOutgoing hΛ heps hc) k

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
qualitative E1 chart transfer (RIIE1-CLOSE section 3): the complete frozen
solution carrier on the literal first strip is equivalent to the carrier
on its source power image, with the exact lapse Jacobian. No weighted
estimate or existence of either carrier is asserted here. -/
theorem firstStripPower_solution_iff {c Λ uIn eps : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (heps : 0 < eps) (hc : cEps c eps ≠ 0)
    (ha : (cEps c eps)^2 < 1) (k : ℕ) :
    let D := {q : ℝ × ℝ | q ∈ regionIIEps uIn (uEps eps) c Λ eps ∧
      q.2 ≤ vCurveEps c Λ eps (uEps eps)}
    let p := 1-(cEps c eps)^2
    let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart p q.2)) '' D
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart p⁻¹ q.2)
    IsDoubleNullSolution k Λ E (fun q => Ω (w q)/(p*(-(w q).2)^(p-1)))
      (r ∘ w) (φ ∘ w) ↔ IsDoubleNullSolution k Λ D Ω r φ := by
  intro D p E w
  exact negativePowerChart_solution_iff (sub_pos.mpr ha)
    (firstStrip_negativeOutgoing hΛ heps hc) k

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
source L.2561/L.2585: on the actual first strip, the frozen outgoing
partial in V-epsilon is exactly 2*m*abs(v)^(c-epsilon squared) times
the physical outgoing partial. Both original derivative domains and
the unchanged incoming partial are explicit. -/
theorem firstStripPower_partials {c Λ uIn eps : ℝ}
    {Ω r φ f : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (heps : 0 < eps) (hc : cEps c eps ≠ 0)
    (ha : (cEps c eps)^2 < 1) :
    let D := {q : ℝ × ℝ | q ∈ regionIIEps uIn (uEps eps) c Λ eps ∧
      q.2 ≤ vCurveEps c Λ eps (uEps eps)}
    let p := 1-(cEps c eps)^2
    let m := 1/(2*(1-(cEps c eps)^2))
    let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart p q.2)) '' D
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart p⁻¹ q.2)
    IsDoubleNullSolution 3 Λ D Ω r φ → ∀ q ∈ D,
      DifferentiableWithinAt ℝ f D q →
      partialU E (f ∘ w) (q.1,negativePowerChart p q.2) = partialU D f q ∧
      partialV E (f ∘ w) (q.1,negativePowerChart p q.2) =
        (2*m*|q.2|^((cEps c eps)^2))*partialV D f q := by
  intro D p m E w hs q hq hf
  have hneg := firstStrip_negativeOutgoing hΛ heps hc q hq
  have H := negativePowerChart_partials (sub_pos.mpr ha)
    (firstStrip_negativeOutgoing hΛ heps hc) hs.2.1 hq hf
  refine ⟨H.1, ?_⟩
  rw [H.2]
  have hJ : (p*(-q.2)^(p-1))⁻¹ = 2*m*|q.2|^((cEps c eps)^2) := by
    have h := firstStripPower_reciprocalJacobian (v := q.2) ha
    change 2*m*|q.2|^((cEps c eps)^2) =
      ((1/(2*m))*|q.2|^(1/(2*m)-1))⁻¹ at h
    have hex : 1/(2*m) = p := firstStripPower_exponent ha
    rw [hex, abs_of_neg hneg] at h
    simpa only [abs_of_neg hneg] using h.symm
  rw [hJ]

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
qualitative E4 (source L.896, RIIE1-CLOSE section 3): every scalar radial
jet through order three agrees on the literal first strip and its actual
source power image. The complete primitive carrier supplies regularity. -/
theorem firstStripPower_scalarRadialJets {c Λ uIn eps : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (heps : 0 < eps) (hc : cEps c eps ≠ 0)
    (ha : (cEps c eps)^2 < 1) :
    let D := {q : ℝ × ℝ | q ∈ regionIIEps uIn (uEps eps) c Λ eps ∧
      q.2 ≤ vCurveEps c Λ eps (uEps eps)}
    let p := 1-(cEps c eps)^2
    let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart p q.2)) '' D
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart p⁻¹ q.2)
    IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ q ∈ D, 0 < partialV D r q) →
      ∀ j : ℕ, j ≤ 3 → ∀ q ∈ D,
        ((radial E (r ∘ w))^[j] (φ ∘ w)) (q.1,negativePowerChart p q.2) =
          ((radial D r)^[j] φ) q := by
  intro D p E w hs hv
  exact solution_scalarRadialJets_powerChart (sub_pos.mpr ha)
    (firstStrip_negativeOutgoing hΛ heps hc) hs hv

end CriticalCollapse.EpsChainB
