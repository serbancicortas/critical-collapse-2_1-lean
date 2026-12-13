module

public import CriticalCollapse.Proofs.AxcK3.LemmaK
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory AxcK3Verified

/-- Bounded continuous functions on the punctured quadrant, the exact Banach
space in CTMAIN-ORDER §B.4 L.292 and L.330. The corner is not in this domain. -/
abbrev Field (η : ℝ) := BoundedContinuousFunction {z : ℝ × ℝ // z ∈ quadrant η ∧ z ≠ (0, 0)} ℝ

/-- The zero integration representative of a punctured field, as in
CTMAIN-ORDER §B.3 L.261-L.262 and §B.4 L.299. The corner value has no effect
on the interval integrals; it is not prescribed solution data. -/
noncomputable def representative {η : ℝ} (f : Field η) (z : ℝ × ℝ) : ℝ :=
  by
  classical
  exact if hz : z ∈ quadrant η ∧ z ≠ (0, 0) then f ⟨z, hz⟩ else 0

/-- The three inputs `(g_r,g_omega,P)` of the reduced map,
CTMAIN-ORDER §B.4 L.292 and L.299-L.301. -/
structure Input (η : ℝ) where
  gr : Field η
  gω : Field η
  p : Field η

/-- The closed ball B(Pi,G,eta), CTMAIN-ORDER §B.4 L.292: source bounds
on the two mixed sources and the scalar derivative. -/
def InBall {η : ℝ} (PiBound G : ℝ) (U : Input η) : Prop :=
  ‖U.gr‖ ≤ G ∧ ‖U.gω‖ ≤ G ∧ ‖U.p‖ ≤ PiBound

/-- The rectangular integral `I[g]`, CTMAIN-ORDER §B.1 L.225. -/
noncomputable def rectangleIntegral (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..z.1, ∫ t in (0 : ℝ)..z.2, g (s, t)

/-- Minimal edge-data functions needed to define the reduced map,
CTMAIN-ORDER §B.1 L.222-L.225. Analytic H-E conditions are stated separately
in theorems, rather than inserted in the map's definition. -/
structure Edges where
  r₁ : ℝ → ℝ
  r₂ : ℝ → ℝ
  ω₁ : ℝ → ℝ
  ω₂ : ℝ → ℝ
  p₁ : ℝ → ℝ
  q₂ : ℝ → ℝ

/-- The reconstructed radius r_U, CTMAIN-ORDER §B.4 L.299. -/
noncomputable def reconstructedR {η : ℝ} (e : Edges) (U : Input η)
    (z : ℝ × ℝ) : ℝ :=
  e.r₁ z.1 + e.r₂ z.2 + rectangleIntegral (representative U.gr) z

/-- The reconstructed omega_U, CTMAIN-ORDER §B.4 L.299. -/
noncomputable def reconstructedOmega {η : ℝ} (e : Edges) (U : Input η)
    (z : ℝ × ℝ) : ℝ :=
  e.ω₁ z.1 + e.ω₂ z.2 - e.ω₁ 0 + rectangleIntegral (representative U.gω) z

/-- The eliminated Q_U, CTMAIN-ORDER §B.4 L.300, using the landed
transport with the frozen within-quadrant derivatives of r_U. -/
noncomputable def reducedQ {η : ℝ} (e : Edges) (U : Input η)
    (z : Punctured η) : ℝ :=
  Real.sqrt (e.r₂ z.1.2 / reconstructedR e U z.1) * e.q₂ z.1.2 +
    transportQ η (reconstructedR e U) (representative U.p) z

/-- The zero integration representative of Q_U from CTMAIN-ORDER §B.4
L.300-L.301. This definition asserts no unproved continuity of Q_U. -/
noncomputable def reducedQRepresentative {η : ℝ} (e : Edges) (U : Input η)
    (z : ℝ × ℝ) : ℝ :=
  by
  classical
  exact if hz : z ∈ quadrant η ∧ z ≠ (0, 0) then reducedQ e U ⟨z, hz⟩ else 0

/-- The pointwise reduced map Phi, CTMAIN-ORDER §B.4 L.301. It is defined
before proving its outputs bounded and continuous. Coordinates are
`(g_r,g_omega,P)`, in the source order. -/
noncomputable def phi {η : ℝ} (e : Edges) (Λ : ℝ) (U : Input η)
    (z : Punctured η) : ℝ × ℝ × ℝ :=
  (|Λ| / 2 * Real.exp (reconstructedOmega e U z.1) * reconstructedR e U z.1,
    U.p z * reducedQ e U z + |Λ| / 2 * Real.exp (reconstructedOmega e U z.1),
    Real.sqrt (e.r₁ z.1.1 / reconstructedR e U z.1) * e.p₁ z.1.1 +
      transportP η (reconstructedR e U) (reducedQRepresentative e U) z)

/-- The weighted max norm N in CTMAIN-ORDER §B.4 L.325-L.329,
written for three component distances. -/
noncomputable def weightedMax (μ dP dr dω : ℝ) : ℝ :=
  max dP (max (μ * dr) (μ * dω))

/-- The weighted distance N(U-U'), CTMAIN-ORDER §B.4 L.325-L.329. -/
noncomputable def inputDistance {η : ℝ} (μ : ℝ) (U V : Input η) : ℝ :=
  weightedMax μ ‖U.p - V.p‖ ‖U.gr - V.gr‖ ‖U.gω - V.gω‖

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.309): the zero
representative is bounded by the genuine punctured sup norm everywhere. -/
theorem representative_abs_le_norm {η : ℝ} (f : Field η) (z : ℝ × ℝ) :
    |representative f z| ≤ ‖f‖ := by
  classical
  unfold representative
  split
  · exact (Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm _
  · simpa only [abs_zero] using norm_nonneg f

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.309): differences of
zero representatives obey the punctured sup-distance bound. -/
theorem representative_sub_abs_le_norm {η : ℝ} (f g : Field η) (z : ℝ × ℝ) :
    |representative f z - representative g z| ≤ ‖f - g‖ := by
  classical
  unfold representative
  split
  · simpa only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
      using (f - g).norm_coe_le_norm _
  · simp

end CriticalCollapse.AxcLip
