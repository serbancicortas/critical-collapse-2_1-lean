module

public import CriticalCollapse.Proofs.AxcGeo2.Calculus

@[expose] public section

namespace CriticalCollapse.AxcGeo2

open Set MeasureTheory AxcK3Verified

/-- The audited IF field class, CTMAIN-ORDER §B.1 L.227-L.232:
bounded on the full quadrant and continuous off the corner. This is the
predicate called `IsSourceTransportField` in AxcK3, retaining the exact
 conclusion rather than replacing continuity with measurability. -/
def IsTransportField (η : ℝ) (p : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn p (quadrant η \ {(0, 0)}) ∧
    ∃ S : ℝ, ∀ z ∈ quadrant η, |p z| ≤ S

/-- The quadrant scalar derivative P=-d_x phi, CTMAIN-ORDER §B.1 L.217.
The first-coordinate derivative is the frozen within-domain partialU. -/
noncomputable def scalarP (η : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun z => -partialU (quadrant η) φ z

/-- The quadrant scalar derivative Q=d_y phi, CTMAIN-ORDER §B.1 L.217. -/
noncomputable def scalarQ (η : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialV (quadrant η) φ

/-- Radius mixed source (W-r), CTMAIN-ORDER §B.1 L.220. -/
noncomputable def radiusSource (Λ : ℝ) (r ω : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  |Λ| / 2 * Real.exp (ω z) * r z

/-- Metric mixed source (W-omega), CTMAIN-ORDER §B.1 L.221. -/
noncomputable def omegaSource (η Λ : ℝ) (ω φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  scalarP η φ z * scalarQ η φ z + |Λ| / 2 * Real.exp (ω z)

/-- Scalar mixed source (W-phi), CTMAIN-ORDER §B.1 L.219.
The formula is used away from the corner, where r is positive. -/
noncomputable def scalarSource (η : ℝ) (r φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (radiusA η r z * scalarP η φ z - radiusB η r z * scalarQ η φ z) / (2 * r z)

/-- Minimal unfrozen C1-class carrier for Lemma U0, CTMAIN-ORDER §B.1
L.235 and review C-3. Edge data are the restrictions of the fields; only the
corner conditions used by U0 are retained. In particular no slope bounds
away from the corner, quantitative modulus, or regular comparison solution
are assumed. Each mixed equation allows either derivative order independently.
The radius equation is required on the entire quadrant as in L.235. -/
structure C1Class (η Λ : ℝ) where
  r : ℝ × ℝ → ℝ
  ω : ℝ × ℝ → ℝ
  φ : ℝ × ℝ → ℝ
  eta_pos : 0 < η
  lambda_neg : Λ < 0
  r_regular : ContDiffOn ℝ 1 r (quadrant η)
  omega_regular : ContDiffOn ℝ 1 ω (quadrant η)
  phi_regular : ContDiffOn ℝ 1 φ (quadrant η)
  corner : r (0, 0) = 0
  slope_y_pos : 0 < radiusA η r (0, 0)
  slope_x_pos : 0 < radiusB η r (0, 0)
  radius_pos : ∀ z ∈ quadrant η, z ≠ (0, 0) → 0 < r z
  radius_mixed : ∀ z ∈ quadrant η, HasDerivWithinAt
    (fun t => partialV (quadrant η) r (t, z.2))
    (radiusSource Λ r ω z) (Icc 0 η) z.1
  omega_mixed : MixedEquation η ω (omegaSource η Λ ω φ)
  scalar_mixed : MixedEquation η φ (scalarSource η r φ)

/-- The integral-form solution conclusion of Lemma U0, CTMAIN-ORDER §B.1
L.227-L.232 and §B.2 L.239. Initial data r_i, omega_i, P_1, Q_2 are written
as the edge restrictions (equivalently their prescribed H-E values).
The last two fields record absolute convergence of the transport integrals. -/
structure IsIFSolution (η Λ : ℝ) (r ω φ : ℝ × ℝ → ℝ) : Prop where
  p_field : IsTransportField η (scalarP η φ)
  q_field : IsTransportField η (scalarQ η φ)
  radius_source_field : IsTransportField η (radiusSource Λ r ω)
  omega_source_field : IsTransportField η (omegaSource η Λ ω φ)
  radius_pos : ∀ z ∈ quadrant η, z ≠ (0, 0) → 0 < r z
  radius_integral : ∀ x ∈ Icc 0 η, ∀ y ∈ Icc 0 η,
    r (x, y) = r (x, 0) + r (0, y) +
      ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, radiusSource Λ r ω (s, t)
  omega_integral : ∀ x ∈ Icc 0 η, ∀ y ∈ Icc 0 η,
    ω (x, y) = ω (x, 0) + ω (0, y) - ω (0, 0) +
      ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, omegaSource η Λ ω φ (s, t)
  transport_p : ∀ x ∈ Icc 0 η, ∀ y ∈ Icc 0 η, (x, y) ≠ (0, 0) →
    Real.sqrt (r (x, y)) * scalarP η φ (x, y) =
      Real.sqrt (r (x, 0)) * scalarP η φ (x, 0) +
      ∫ t in (0 : ℝ)..y, radiusB η r (x, t) * scalarQ η φ (x, t) /
        (2 * Real.sqrt (r (x, t)))
  transport_q : ∀ x ∈ Icc 0 η, ∀ y ∈ Icc 0 η, (x, y) ≠ (0, 0) →
    Real.sqrt (r (x, y)) * scalarQ η φ (x, y) =
      Real.sqrt (r (0, y)) * scalarQ η φ (0, y) +
      ∫ t in (0 : ℝ)..x, radiusA η r (t, y) * scalarP η φ (t, y) /
        (2 * Real.sqrt (r (t, y)))
  transport_p_integrable : ∀ x ∈ Icc 0 η, ∀ y ∈ Icc 0 η,
    IntervalIntegrable (fun t => radiusB η r (x, t) * scalarQ η φ (x, t) /
      (2 * Real.sqrt (r (x, t)))) volume 0 y
  transport_q_integrable : ∀ x ∈ Icc 0 η, ∀ y ∈ Icc 0 η,
    IntervalIntegrable (fun t => radiusA η r (t, y) * scalarP η φ (t, y) /
      (2 * Real.sqrt (r (t, y)))) volume 0 x

end CriticalCollapse.AxcGeo2
