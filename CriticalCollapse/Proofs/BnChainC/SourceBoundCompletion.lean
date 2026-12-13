module

public import CriticalCollapse.Proofs.BnChainC.SourceXiPatch
public import CriticalCollapse.Proofs.BnChainC.BoundCompletion

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set Bnc181 CentreExt GGGou2

/-- Graph node BN-05f: the full ten-pair sum, both reciprocal
lower bounds and chart/inverse C4 norm bound from the actual first
rows, the scalar/log-lapse rows only off the centre neighbourhood,
and the BNC09 near-centre scalar/log-lapse rows. Radius high rows,
squared-lapse high rows, both pure-u scalar transports and both
pure-u lapse transports are derived. The common constant precedes
epsilon and every point, including the centre and closed endpoints.
These analytic inputs still require full graph/source instantiation. -/
theorem bn05f_from_off_near_rows
    {Λ a δ m C A L μ K H : ℝ} {Htilde : ℝ → ℝ}
    {chart inverse : ℝ → ℝ → ℝ} {J : Set ℝ} {c X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hleft : ∀ ε ∈ J, a < c ε) (hright : ∀ ε ∈ J, c ε < X ε)
    (hspan : ∀ ε ∈ J, X ε-a ≤ L)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (bnc04Domain a (c ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hnorm : ∀ ε ∈ J, Model2.IsCenterNormalized (centreTriangle a (c ε)) (r ε))
    (hΩ : ∀ ε ∈ J, ∀ t ∈ Icc a (c ε), Ω ε (t,t)=1)
    (hrad : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), m*(p.2-p.1) ≤ r ε p)
    (hwidth : ∀ ε ∈ J, c ε+δ ≤ X ε)
    (hΩBound : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), |Ω ε p| ≤ C)
    (hfirst : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q))],
        |f p| ≤ C ∧ |partialU (bnc04Domain a (c ε) (X ε)) f p| ≤ C ∧
        |partialV (bnc04Domain a (c ε) (X ε)) f p| ≤ C)
    (haway : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), δ/2 ≤ p.2-p.1 →
      ∀ f ∈ [φ ε,(fun q => Real.log (Ω ε q))],
        ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
          |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
            ((partialV (bnc04Domain a (c ε) (X ε)))^[j] f)) p| ≤ C)
    (hnear : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), p.2-p.1 ≤ δ →
      |wordPartial (bnc04Domain a (c ε) (X ε)) [true,true] (φ ε) p| ≤ A ∧
      (∀ w : List Bool, w.length=3 →
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (φ ε) p| ≤ A ∧
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (fun q => Real.log (Ω ε q)) p| ≤ A))
    (hμ : 0 < μ)
    (hLower : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      μ ≤ Ω ε p ∧ μ ≤ partialV (bnc04Domain a (c ε) (X ε)) (r ε) p)
    (hCharts : ∀ ε ∈ J,
      YClass.ckNorm 4 H (chart ε)+YClass.ckNorm 4 (Htilde ε) (inverse ε) ≤ K) :
    ∃ B > 0,
      (∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
        (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
          (|((partialU (bnc04Domain a (c ε) (X ε)))^[i]
              ((partialV (bnc04Domain a (c ε) (X ε)))^[j] (Ω ε))) p|+
           |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
              ((partialV (bnc04Domain a (c ε) (X ε)))^[j] (r ε))) p|+
           |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
              ((partialV (bnc04Domain a (c ε) (X ε)))^[j] (φ ε))) p|)) ≤ B ∧
        B⁻¹ ≤ Ω ε p ∧ B⁻¹ ≤ partialV (bnc04Domain a (c ε) (X ε)) (r ε) p) ∧
      ∀ ε ∈ J,
        YClass.ckNorm 4 H (chart ε)+YClass.ckNorm 4 (Htilde ε) (inverse ε) ≤ B := by
  obtain ⟨N,hN,hXi⟩ := bn05f_xi_rows_from_source hδ hC hA hleft hwidth hs hΩBound hfirst haway
    (fun ε hε p hp hn => (hnear ε hε p hp hn).2)
  exact bn05f_on_polygon hδ hm hN.le hA hL hleft hright hspan hs hnorm hΩ hrad hXi hnear hμ hLower hCharts

end CriticalCollapse.BnChainC
