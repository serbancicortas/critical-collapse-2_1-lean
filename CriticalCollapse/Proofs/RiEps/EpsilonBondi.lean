module

public import CriticalCollapse.Proofs.RiEps.DomainRegularity

@[expose] public section
namespace CriticalCollapse.RiEps
open Set
open scoped ContDiff

/-- Graph nodes RIE-BC3/RIE-BCU (RIEPS-CLOSE §5.2; arXiv v1 L.2595):
the intrinsic classical solution and positive outgoing radius derivative
give the genuine Bondi inverse and classical field regularity on the
actual retained epsilon region. No inverse or Bondi regularity premise
is assumed. Quantitative weighted bounds are separate obligations. -/
theorem epsilonBondiFields_regularity {k : ℕ} {uIn uE c Lambda eps : ℝ}
    {O r phi : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Lambda
      (NCData.regionIEps uIn uE c Lambda eps) O r phi)
    (hv : ∀ p ∈ NCData.regionIEps uIn uE c Lambda eps,
      0 < partialV (NCData.regionIEps uIn uE c Lambda eps) r p) :
    let D := NCData.regionIEps uIn uE c Lambda eps
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let inv := Function.invFunOn chart D
    BijOn chart D B ∧
    ContDiffOn ℝ (k+1 : ℕ) inv B ∧
    ContDiffOn ℝ k (fun q => phi (inv q)) B ∧
    ContDiffOn ℝ k (fun q => O (inv q) / partialV D r (inv q)) B ∧
    ContDiffOn ℝ k (fun q => -2 * partialU D r (inv q)) B := by
  have hd := epsilonRegion_compact_slices uIn uE c Lambda eps
  have hc := Gt36.gt36_compact_chart hs.2.1 hd.1 hd.2 hs.2.2.2.1 hv
  have hf := Gt36.gt36_forward_regularity hs hv
  have hmap := (surjOn_image (Gt36.bondiMap r)
    (NCData.regionIEps uIn uE c Lambda eps)).mapsTo_invFunOn
  have hi : ContDiffOn ℝ k
      (Function.invFunOn (Gt36.bondiMap r) (NCData.regionIEps uIn uE c Lambda eps))
      (Gt36.bondiMap r '' NCData.regionIEps uIn uE c Lambda eps) :=
    hc.2.2.2.2.of_le (by exact_mod_cast (Nat.le_succ k))
  exact ⟨hc.1, hc.2.2.2.2, hs.2.2.2.2.1.comp hi hmap,
    hf.2.1.comp hi hmap, hf.2.2.1.comp hi hmap⟩

/-- Graph node RIE-B01 (RIEPS-CLOSE §5.4, arXiv v1 L.954–955):
actual epsilon-region Bondi values and all first-order representatives
used in the six difference families. The domain ordering is precisely
the intrinsic curve ordering, not an assumed chart or conversion. -/
theorem epsilonBondiFields_first {uIn uE c Lambda eps : ℝ}
    {O r phi : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Lambda
      (NCData.regionIEps uIn uE c Lambda eps) O r phi)
    (hu : uIn < uE)
    (hwidth : ∀ u ∈ Icc uIn uE, u < NCData.vCurveEps c Lambda eps u)
    (hv : ∀ p ∈ NCData.regionIEps uIn uE c Lambda eps,
      0 < partialV (NCData.regionIEps uIn uE c Lambda eps) r p) :
    let D := NCData.regionIEps uIn uE c Lambda eps
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let inv := Function.invFunOn chart D
    let g := fun p => O p / partialV D r p
    let gb := fun p => -2 * partialU D r p
    let phiB := fun q => phi (inv q)
    let gB := fun q => g (inv q)
    let gbB := fun q => gb (inv q)
    BijOn chart D B ∧
    ContDiffOn ℝ 3 inv B ∧
    ContDiffOn ℝ 2 phiB B ∧ ContDiffOn ℝ 2 gB B ∧ ContDiffOn ℝ 2 gbB B ∧
    ∀ p ∈ D,
      phiB (chart p) = phi p ∧ gB (chart p) = g p ∧ gbB (chart p) = gb p ∧
      partialV B phiB (chart p) = partialV D phi p / partialV D r p ∧
      BondiConv2.bondiN B (gbB (chart p)) phiB (chart p) = partialU D phi p ∧
      partialV B gB (chart p) = partialV D g p / partialV D r p ∧
      partialV B gbB (chart p) = -Lambda * g p * r p := by
  have hd := epsilonRegion_compact_slices uIn uE c Lambda eps
  exact bondiFields_first_of_solution hs hd.1
    (epsilonRegion_subset_closure_interior hu hwidth) hd.2 hv

end CriticalCollapse.RiEps
