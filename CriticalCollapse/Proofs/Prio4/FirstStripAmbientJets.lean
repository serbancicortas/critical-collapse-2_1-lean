module

public import CriticalCollapse.Proofs.Prio4.FirstStripCanonicalSlices
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.Prio4
open Set Elem NCData RrChainC Rrx294 BdBondi

/-- Graph node RIIE1-BD (source L.896–898). A radial jet computed in
a larger domain is regular there and restricts to the same frozen
radial jet on a smaller domain with unique derivatives. -/
theorem firstStrip_radialIterate_restrict {S D : Set (ℝ × ℝ)}
    {r f : ℝ × ℝ → ℝ} (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hsub : S ⊆ D) (j m : ℕ)
    (hr : ContDiffOn ℝ (m+j+1 : ℕ) r D)
    (hf : ContDiffOn ℝ (m+j : ℕ) f D)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0) :
    ContDiffOn ℝ m ((radial D r)^[j] f) D ∧
    EqOn ((radial S r)^[j] f) ((radial D r)^[j] f) S := by
  induction j generalizing m with
  | zero => simpa only [Nat.add_zero, Function.iterate_zero_apply] using
      ⟨hf,fun _ _ => rfl⟩
  | succ j ih =>
    have hr' : ContDiffOn ℝ (m+1+j+1 : ℕ) r D := by
      simpa only [show m+1+j+1 = m+(j+1)+1 by omega] using hr
    have hf' : ContDiffOn ℝ (m+1+j : ℕ) f D := by
      simpa only [show m+1+j = m+(j+1) by omega] using hf
    obtain ⟨hF,heq⟩ := ih (m+1) hr' hf'
    have hrDiff : ContDiffOn ℝ (m+1 : ℕ) r D :=
      hr.of_le (by exact_mod_cast (show m+1 ≤ m+(j+1)+1 by omega))
    simp only [Function.iterate_succ_apply']
    refine ⟨(Calc.contDiffOn_partialV hD hF).div
      (Calc.contDiffOn_partialV hD hrDiff) hv,?_⟩
    intro p hp
    change partialV S ((radial S r)^[j] f) p / partialV S r p =
      partialV D ((radial D r)^[j] f) p / partialV D r p
    rw [DoubleNull.partialV_congr heq hp,
      Model2.partialV_subset hsub hS hp (hF.differentiableOn (by norm_cast) p (hsub hp)),
      Model2.partialV_subset hsub hS hp (hrDiff.differentiableOn (by norm_cast) p (hsub hp))]

/-- Graph node RIIE1-BD (source L.2616–2621). The canonical slice jets
before the first-strip tip agree with the ambient jets on the actual
development. A continuous bound there extends to the ambient jet at
the terminal point by taking the limit along the seam. -/
theorem firstStrip_terminal_ambientRadialBound {c Λ uIn eps : ℝ}
    {D : Set (ℝ × ℝ)} {O r φ f g M : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hc : cEps c eps ≠ 0)
    (hu : uIn < uEps eps) (j : ℕ) (hj : j ≤ 3)
    (hD : UniqueDiffOn ℝ D)
    (hSub : firstStrip c Λ uIn eps ⊆ D)
    (hr : ContDiffOn ℝ (j+1 : ℕ) r D) (hf : ContDiffOn ℝ 3 f D)
    (hv : ∀ p ∈ D, 0 < partialV D r p)
    (hSol : IsDoubleNullSolution 3 Λ (firstStrip c Λ uIn eps) O r φ)
    (hg : ContinuousOn g D) (hM : ContinuousOn M D)
    (hBound : ∀ p ∈ firstStrip c Λ uIn eps, p.1 < uEps eps →
      |sourceRadialJet (firstStrip c Λ uIn eps) r f j p - g p| ≤ M p) :
    |((radial D r)^[j] f) (uEps eps,epsilonSeam c Λ eps) -
      g (uEps eps,epsilonSeam c Λ eps)| ≤ M (uEps eps,epsilonSeam c Λ eps) := by
  let S := firstStrip c Λ uIn eps
  have hS := hSol.2.1
  have hp : (uEps eps,epsilonSeam c Λ eps) ∈ S :=
    ⟨⟨hu.le,le_rfl,le_rfl,(vCurveEps_neg c Λ eps (uEps eps) hΛ hc (uEps_neg he)).le⟩,le_rfl⟩
  have hrv : ∀ p ∈ S, 0 < partialV S r p := by
    intro p hp
    rw [Model2.partialV_subset hSub hS hp (hr.differentiableOn (by norm_cast) p (hSub hp))]
    exact hv p (hSub hp)
  obtain ⟨hreg,hEq⟩ := firstStrip_radialIterate_restrict hS hD hSub j 0
    (by simpa only [Nat.zero_add] using hr)
    (by simpa only [Nat.zero_add] using hf.of_le (by exact_mod_cast hj))
    (fun p hp => (hv p hp).ne')
  have hjet := firstStrip_sourceRadialJet hΛ he hc hSol hrv (hf.mono hSub)
  have hclose := firstStrip_terminal_mem_closure hΛ he hc hu
  refine ContinuousWithinAt.closure_le hclose
    (((hreg.continuousOn _ (hSub hp)).sub (hg _ (hSub hp))).abs.mono
      (fun _ h => hSub h.1))
    ((hM _ (hSub hp)).mono (fun _ h => hSub h.1)) ?_
  intro p hp
  change |((radial D r)^[j] f) p - g p| ≤ M p
  rw [← hEq hp.1,← hjet p hp.1 hp.2 j hj]
  exact hBound p hp.1 hp.2

end CriticalCollapse.Prio4
