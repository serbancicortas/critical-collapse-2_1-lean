module

public import CriticalCollapse.Proofs.NonColl.RealBoundaryFlux

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull Rii283 RiiX2

/-- Graph node L94-AUDIT (L1294-CLOSE §3.3, source L.1484–1491):
first derivatives pulled back from an original carrier to a real chart,
with the actual within-domain Jacobian and both source domains explicit. -/
theorem l94Audit_realPullbackPartials {m : ℝ} {S D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hS : UniqueDiffOn ℝ S) (hneg : ∀ p ∈ S, p.2 < 0)
    (hmap : MapsTo (fun p : ℝ × ℝ => (p.1,inverseVChart m p.2)) S D)
    (hf : DifferentiableOn ℝ f D) :
    let w := fun p : ℝ × ℝ => (p.1,inverseVChart m p.2)
    let j := fun W : ℝ => 2 * m * |W| ^ (2 * m - 1)
    ∀ p ∈ S, partialU S (f ∘ w) p = partialU D f (w p) ∧
      partialV S (f ∘ w) p = j p.2 * partialV D f (w p) := by
  intro w j p hp
  have hpos : 0 < -p.2 := neg_pos.mpr (hneg p hp)
  have h0 := (((hasDerivAt_id p.2).neg).rpow_const (p := 2 * m) (Or.inl hpos.ne')).neg
  change HasDerivAt (fun t : ℝ => -(-t) ^ (2 * m))
    (-(-1 * (2 * m) * (-p.2) ^ (2 * m - 1))) p.2 at h0
  have hw : HasDerivAt (inverseVChart m) (j p.2) p.2 := by
    have hEq : inverseVChart m =ᶠ[nhds p.2] fun t => -(-t) ^ (2 * m) := by
      filter_upwards [Iio_mem_nhds (hneg p hp)] with t ht
      simp [inverseVChart, abs_of_neg ht]
    refine (h0.congr_of_eventuallyEq hEq).congr_deriv ?_
    simp only [j, abs_of_neg (hneg p hp)]
    ring
  have hdiff := (hf _ (hmap hp)).hasFDerivWithinAt.comp p
    (hasFDerivAt_fst.prodMk (hw.comp_hasFDerivAt p hasFDerivAt_snd)).hasFDerivWithinAt hmap
  constructor
  · simpa [w, partialU, Function.comp_def, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul] using partialU_eq_of_hasFDerivWithinAt hdiff (hS p hp)
  · have hv := partialV_eq_of_hasFDerivWithinAt hdiff (hS p hp)
    have hE : partialV S (f ∘ w) p = fderivWithin ℝ f D (w p) (0,j p.2) := by
      simpa [w, j, partialV, Function.comp_def, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul] using hv
    rw [show (0,j p.2) = j p.2 • ((0,1) : ℝ × ℝ) by simp, map_smul, smul_eq_mul] at hE
    exact hE

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4, source L.1638–1675):
the five-term chart error is exactly the weighted physical error. True and
approximate scalar derivatives retain their respective original domains. -/
theorem l94Audit_realWeightedError {m : ℝ} (hm : 0 < m)
    {S D R : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hneg : ∀ p ∈ S, p.2 < 0)
    (hmapD : MapsTo (fun p : ℝ × ℝ => (p.1,inverseVChart m p.2)) S D)
    (hmapR : MapsTo (fun p : ℝ × ℝ => (p.1,inverseVChart m p.2)) S R)
    (φ φa Fa a b : ℝ × ℝ → ℝ)
    (hφ : DifferentiableOn ℝ φ D) (hφa : DifferentiableOn ℝ φa R) :
    let w := fun p : ℝ × ℝ => (p.1,inverseVChart m p.2)
    let ψ := fun q => φ (w q) - φa (w q)
    let ρ := fun q : ℝ × ℝ => |q.2| ^ (2 * m - 1)
    ∀ q ∈ S,
      ρ q * (-Fa (w q) - a (w q) * partialV D φ (w q) - b (w q) * partialU D φ (w q)) =
        -(ρ q * Fa (w q)) - (2 * m)⁻¹ * a (w q) *
          (partialV S ψ q + 2 * m * ρ q * partialV R φa (w q)) -
          (ρ q * b (w q)) * (partialU S ψ q + partialU R φa (w q)) := by
  intro w ψ ρ q hq
  have hw : DifferentiableOn ℝ w S :=
    (contDiffOn_fst.prodMk ((l94Audit_inverseSmooth m).of_le (by simp) |>.comp
      contDiffOn_snd (fun p hp => hneg p hp))).differentiableOn one_ne_zero
  have hf := hφ.comp hw hmapD
  have hg := hφa.comp hw hmapR
  have fparts := l94Audit_realPullbackPartials hS hneg hmapD hφ q hq
  have gparts := l94Audit_realPullbackPartials hS hneg hmapR hφa q hq
  have heU : partialU S ψ q = partialU D φ (w q) - partialU R φa (w q) := by
    change partialU S (fun p => (φ ∘ w) p - (φa ∘ w) p) q = _
    rw [partialU_sub (hS q hq) (hf q hq) (hg q hq),fparts.1,gparts.1]
  have heV : partialV S ψ q =
      (2 * m * ρ q) * partialV D φ (w q) - (2 * m * ρ q) * partialV R φa (w q) := by
    change partialV S (fun p => (φ ∘ w) p - (φa ∘ w) p) q = _
    rw [partialV_sub (hS q hq) (hf q hq) (hg q hq),fparts.2,gparts.2]
  rw [heU,heV]
  field_simp [show 2 * m ≠ 0 by positivity]
  <;> ring

end CriticalCollapse.NonColl
