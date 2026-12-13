module

public import CriticalCollapse.Proofs.Ria279.WeightedCentre

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull CentreExt LocRi191 Rij276

/-- Graph node C2PHI-MAIN, centre extension in E6
(C2PHI-I L376–399): an r^(3/2) majorant makes both actual within-D
partials zero at a zero-radius point of a contained nondegenerate
triangle. This supplies a higher weighted-derivative centre criterion,
without assuming a smooth extension of sqrt(r). -/
theorem weightedHigherCentre_zeroPartials {D : Set (ℝ × ℝ)} {u v : ℝ}
    (huv : u < v) {r g : ℝ × ℝ → ℝ} {C : ℝ}
    (_hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 1 r D)
    (hsub : centreTriangle u v ⊆ D)
    (hr0 : ∀ q ∈ centreTriangle u v, 0 ≤ r q)
    (hbound : ∀ q ∈ centreTriangle u v, |g q| ≤ C*Real.sqrt (r q)*r q)
    {p : ℝ × ℝ} (hp : p ∈ centreTriangle u v) (hrp : r p = 0) (hgp : g p = 0) :
    partialU D g p = 0 ∧ partialV D g p = 0 := by
  let T := centreTriangle u v
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle huv
  have hrT := hr.mono hsub
  have hs : Tendsto (fun q => Real.sqrt (r q)) (𝓝[T] p) (𝓝 0) := by
    simpa only [hrp,Real.sqrt_zero] using (hrT.continuousOn p hp).sqrt.tendsto
  have hlo : (fun q => Real.sqrt (r q)) =o[𝓝[T] p] (fun _ => (1:ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 hs
  have hbig : r =O[𝓝[T] p] (fun q => q-p) := by
    simpa only [hrp,sub_zero] using (hrT.differentiableOn (by norm_num) p hp).isBigO_sub
  have hprod : (fun q => Real.sqrt (r q)*r q) =o[𝓝[T] p] (fun q => q-p) := by
    simpa only [smul_eq_mul,one_smul] using hlo.smul_isBigO hbig
  have hdom : g =O[𝓝[T] p] (fun q => Real.sqrt (r q)*r q) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [self_mem_nhdsWithin] with q hq
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (hr0 q hq),mul_assoc] using hbound q hq
  have hder : HasFDerivWithinAt g (0 : (ℝ × ℝ) →L[ℝ] ℝ) T p := by
    apply HasFDerivWithinAt.of_isLittleO
    simpa only [hgp,sub_zero,zero_apply,sub_zero] using hdom.trans_isLittleO hprod
  by_cases hd : DifferentiableWithinAt ℝ g D p
  · rw [← Model2.partialU_subset hsub hT hp hd,← Model2.partialV_subset hsub hT hp hd,
      partialU_eq_of_hasFDerivWithinAt hder (hT p hp),
      partialV_eq_of_hasFDerivWithinAt hder (hT p hp)]
    simp only [zero_apply,and_self]
  · constructor
    · change fderivWithin ℝ g D p (1,0) = 0
      rw [fderivWithin_zero_of_not_differentiableWithinAt hd]
      rfl
    · change fderivWithin ℝ g D p (0,1) = 0
      rw [fderivWithin_zero_of_not_differentiableWithinAt hd]
      rfl

end CriticalCollapse.Ria279
