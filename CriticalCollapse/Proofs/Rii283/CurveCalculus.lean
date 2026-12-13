module

public import CriticalCollapse.Proofs.Rii295.ScalarApprox

@[expose] public section

namespace CriticalCollapse.Rii283

open Set

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500): chain rule along the matching curve, using only derivatives within
the solution domain and within the curve's parameter interval. -/
lemma hasDerivWithinAt_curve_trace {D : Set (ℝ × ℝ)} {S : Set ℝ}
    {f : ℝ × ℝ → ℝ} {v : ℝ → ℝ} {u k : ℝ}
    (hf : DifferentiableOn ℝ f D) (hm : MapsTo (fun t => (t, v t)) S D)
    (hu : u ∈ S) (hv : HasDerivWithinAt v k S u) :
    HasDerivWithinAt (fun t => f (t, v t))
      (partialU D f (u, v u) + k * partialV D f (u, v u)) S u := by
  have hp : (u, v u) ∈ D := hm hu
  have hc := (hf _ hp).hasFDerivWithinAt.comp_hasDerivWithinAt u
    ((hasDerivWithinAt_id u S).prodMk hv) hm
  have he : (1, k) = (1, 0) + k • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have hL : fderivWithin ℝ f D (u, v u) (1, k) =
      partialU D f (u, v u) + k * partialV D f (u, v u) := by
    rw [he, map_add, map_smul]
    rfl
  simpa only [Function.comp_def, id_eq, hL] using hc

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500): equality of scalar values along `𝒞` determines the discrepancy
of incoming derivatives by the outgoing discrepancy. No ambient smoothness is required. -/
theorem scalarApproxOnCurveC_incoming_identity {D E : Set (ℝ × ℝ)} {S : Set ℝ}
    {f g : ℝ × ℝ → ℝ} {v : ℝ → ℝ} {u k : ℝ}
    (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g E)
    (hmf : MapsTo (fun t => (t, v t)) S D)
    (hmg : MapsTo (fun t => (t, v t)) S E)
    (hu : u ∈ S) (hS : UniqueDiffWithinAt ℝ S u)
    (hv : HasDerivWithinAt v k S u)
    (he : EqOn (fun t => f (t, v t)) (fun t => g (t, v t)) S) :
    partialU E g (u, v u) = partialU D f (u, v u) +
      k * (partialV D f (u, v u) - partialV E g (u, v u)) := by
  have h1 := hasDerivWithinAt_curve_trace hf hmf hu hv
  have h2 := hasDerivWithinAt_curve_trace hg hmg hu hv
  have hh := derivWithin_congr he (he hu)
  rw [h1.derivWithin hS, h2.derivWithin hS] at hh
  linarith

end CriticalCollapse.Rii283
