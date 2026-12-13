module

public import CriticalCollapse.Proofs.Alg30.RRBDL
public import CriticalCollapse.Proofs.BondiConv2.Radial
public import CriticalCollapse.Proofs.RrChainB.DeltaSystem

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps Alg30

/-- Graph nodes RR-63-F / RR-63-DC2-CONS (P63-65-RERUNS §3.6):
the radial second-jet formula is linear in the scalar field, so its
source epsilon scaling can be kept outside the conversion. -/
theorem rr63F_radialSecond_scaling (k f1 f2 r2 p : ℝ) :
    rrDr2 (k*f1) (k*f2) r2 p = k*rrDr2 f1 f2 r2 p := by
  unfold rrDr2
  ring

/-- Graph node RR-63-DC2-CONS, I-j and I-g at order 2 (RR-63D-C2
§4.1 C-1): the five-term bound for actual null
jets, with the scalar scaling factor retained exactly. The numerical
coefficients come from the landed RR-BDL theorem. -/
theorem rr63Dc2Cons_secondRadialBound
    {D : Set (ℝ × ℝ)} (r rE f fE : ℝ × ℝ → ℝ) (k : ℝ) (q : ℝ × ℝ)
    (hP : 1/4 ≤ partialV D r q) (hPE : 1/4 ≤ partialV D rE q) :
    |rrDr2 (partialV D fE q) (partialV D (partialV D fE) q)
        (partialV D (partialV D rE) q) (partialV D rE q)-
      k*rrDr2 (partialV D f q) (partialV D (partialV D f) q)
        (partialV D (partialV D r) q) (partialV D r q)| ≤
      16*|partialV D (partialV D fE) q-k*partialV D (partialV D f) q|+
      128*|k*partialV D (partialV D f) q| *|partialV D rE q-partialV D r q|+
      64*|partialV D (partialV D rE) q-partialV D (partialV D r) q| *|partialV D fE q|+
      64*|partialV D (partialV D r) q| *|partialV D fE q-k*partialV D f q|+
      768*|partialV D (partialV D r) q| *|k*partialV D f q| *|partialV D rE q-partialV D r q| := by
  let x : RRBDLJet := ⟨k*partialV D f q,partialV D fE q,partialV D r q,partialV D rE q,
    k*partialV D (partialV D f) q,partialV D (partialV D fE) q,
    partialV D (partialV D r) q,partialV D (partialV D rE) q⟩
  have H := rrBdl_bound2 x hP hPE
  change |rrDr2 _ _ _ _-rrDr2 (k*_) (k*_) _ _| ≤ _ at H
  rwa [rr63F_radialSecond_scaling] at H

/-- Graph node RR-63-DC2-CONS, I-l (RR-63D-C2 §4.2): the mixed
null-scalar quotient difference has the exact source two-term bound. -/
theorem rr63Dc2Cons_radialNullBound
    {D : Set (ℝ × ℝ)} (r rE phi phiE : ℝ × ℝ → ℝ) (k : ℝ) (q : ℝ × ℝ)
    (hP : 1/4 ≤ partialV D r q) (hPE : 1/4 ≤ partialV D rE q) :
    |partialU D (partialV D phiE) q/partialV D rE q-
        k*(partialU D (partialV D phi) q/partialV D r q)| ≤
      4*|partialU D (partialV D phiE) q-k*partialU D (partialV D phi) q|+
      16*|k*partialU D (partialV D phi) q| *|partialV D rE q-partialV D r q| := by
  let x : RRBDLJet := ⟨k*partialU D (partialV D phi) q,partialU D (partialV D phiE) q,
    partialV D r q,partialV D rE q,0,0,0,0⟩
  have H := rrBdl_bound1 x hP hPE
  change |_/_-k*_/_| ≤ _ at H
  simpa only [mul_div_assoc] using H

/-- Graph node RR-63-F, I-k (P63-65-RERUNS §3.6): the null scalar
difference is exactly the within-domain u derivative of delta phi. -/
theorem rr63F_nullScalarDifference {D : Set (ℝ × ℝ)} {phi phiE : ℝ × ℝ → ℝ}
    {eps : ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 phi D)
    (he : ContDiffOn ℝ 1 phiE D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D phiE p-(1-eps)*partialU D phi p =
      partialU D (scalarDifference phi phiE eps) p := by
  unfold scalarDifference
  rw [partialU_sub (hD p hp) (he.differentiableOn (by norm_num) p hp)
    ((hf.differentiableOn (by norm_num) p hp).const_mul _),
    GT03.partialU_const_mul _ (hD p hp) (hf.differentiableOn (by norm_num) p hp)]

/-- Graph node RR-63-F, I-h at zero order (P63-65-RERUNS §3.6):
the Bondi gammabar difference is exactly minus twice delta-r-u. -/
theorem rr63F_gammabarDifference {D : Set (ℝ × ℝ)} {r rE : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 1 r D)
    (he : ContDiffOn ℝ 1 rE D) {p : ℝ × ℝ} (hp : p ∈ D) :
    -2*partialU D rE p-(-2*partialU D r p) =
      -2*partialU D (radiusDifference r rE) p := by
  unfold radiusDifference
  rw [partialU_sub (hD p hp) (he.differentiableOn (by norm_num) p hp)
    (hr.differentiableOn (by norm_num) p hp)]
  ring

end CriticalCollapse.RrChainB
