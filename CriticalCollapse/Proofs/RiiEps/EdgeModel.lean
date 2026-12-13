module

public import CriticalCollapse.Proofs.RiiEps.EdgeErrors
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE2-Z (source L.2668): the approximate scalar inherits
the actual solution's classical regularity on the entire closed negative strip. -/
theorem phiApprox_contDiffOn {uIn uEnd vEnd : ℝ} {φ : ℝ × ℝ → ℝ} {k : ℕ}
    (hu : uIn ≤ uEnd) (huEnd : uEnd < 0) (hvEnd : vEnd ≤ 0)
    (hφ : ContDiffOn ℝ k φ (strip uIn uEnd vEnd)) :
    ContDiffOn ℝ k (phiApprox uEnd vEnd φ) (strip uIn uEnd vEnd) := by
  let D := strip uIn uEnd vEnd
  have hneg : ∀ p ∈ D, p.1 < 0 := fun p hp => hp.1.2.trans_lt huEnd
  have hcoef : ContDiffOn ℝ k (fun p : ℝ × ℝ => Real.sqrt (|uEnd|/(-p.1))) D :=
    (contDiffOn_const.div contDiffOn_fst.neg
      (fun p hp => (neg_pos.mpr (hneg p hp)).ne')).sqrt
      (fun p hp => (div_pos (abs_pos.mpr huEnd.ne) (neg_pos.mpr (hneg p hp))).ne')
  have hU : ContDiffOn ℝ k (fun p : ℝ × ℝ => φ (p.1,vEnd)) D :=
    hφ.comp (contDiffOn_fst.prodMk contDiffOn_const)
      (fun _ hp => ⟨hp.1, le_rfl, hvEnd⟩)
  have hV : ContDiffOn ℝ k (fun p : ℝ × ℝ => φ (uEnd,p.2)) D :=
    hφ.comp (contDiffOn_const.prodMk contDiffOn_snd)
      (fun _ hp => ⟨⟨hu,le_rfl⟩,hp.2⟩)
  apply (hU.add (hcoef.mul (hV.sub contDiffOn_const))).congr
  intro p hp
  dsimp [phiApprox]
  rw [abs_of_neg (hneg p hp)]

/-- Graph node RIIE2-Z (source L.2309–2326, L.2657): prescribed outgoing
radius agreement gives agreement of the frozen outgoing derivatives, even
when the background and perturbed spacetime domains differ. -/
theorem radius_data_partialV {a b u : ℝ} {D DE : Set (ℝ × ℝ)}
    {r rE : ℝ × ℝ → ℝ} (hab : a < b)
    (hD : ∀ v ∈ Icc a b, (u,v) ∈ D)
    (hDE : ∀ v ∈ Icc a b, (u,v) ∈ DE)
    (hr : DifferentiableOn ℝ r D) (hrE : DifferentiableOn ℝ rE DE)
    (hdata : ∀ v ∈ Icc a b, rE (u,v) = r (u,v)) :
    ∀ v ∈ Icc a b, partialV DE rE (u,v) = partialV D r (u,v) := by
  intro v hv
  have ht : HasDerivWithinAt (fun t => r (u,t)) (partialV D r (u,v)) (Icc a b) v :=
    (hr _ (hD v hv)).hasFDerivWithinAt.comp_hasDerivWithinAt v
      (((hasDerivAt_const v u).prodMk (hasDerivAt_id v)).hasDerivWithinAt) hD
  have htE : HasDerivWithinAt (fun t => rE (u,t)) (partialV DE rE (u,v)) (Icc a b) v :=
    (hrE _ (hDE v hv)).hasFDerivWithinAt.comp_hasDerivWithinAt v
      (((hasDerivAt_const v u).prodMk (hasDerivAt_id v)).hasDerivWithinAt) hDE
  exact (uniqueDiffOn_Icc hab v hv).eq_deriv _ htE (ht.congr hdata (hdata v hv))

/-- Graph node RIIE2-Z: the model specialization
with the actual lapse quotient and frozen outgoing radius derivative.
All edges of the closed strip are included. Source non-collapsing radius data
identify its outgoing derivative with the background datum by `radius_data_partialV`. -/
theorem riiE2Z_model {uIn uEnd vEnd Λ a : ℝ} (Ω2 r φ : ℝ × ℝ → ℝ)
    (hu : uIn < uEnd) (huEnd : uEnd < 0) (hvEnd : vEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip uIn uEnd vEnd) Ω2 r φ)
    (hrV : ∀ v ∈ Icc vEnd 0, 0 < partialV (strip uIn uEnd vEnd) r (uEnd,v)) :
    let D := strip uIn uEnd vEnd
    let γ := fun p => Ω2 p / partialV D r p
    (∀ u ∈ Icc uIn uEnd,
      φ (u,vEnd)-phiApprox uEnd vEnd φ (u,vEnd) = 0 ∧
      partialU D (fun p => φ p-phiApprox uEnd vEnd φ p) (u,vEnd) = 0) ∧
    (∀ v ∈ Icc vEnd 0,
      φ (uEnd,v)-phiApprox uEnd vEnd φ (uEnd,v) = 0 ∧
      partialV D (fun p => φ p-phiApprox uEnd vEnd φ p) (uEnd,v) = 0 ∧
      gammaApprox Λ a uEnd γ (uEnd,v) = γ (uEnd,v) ∧
      radiusVApprox Λ a uEnd γ (partialV D r) (uEnd,v) = partialV D r (uEnd,v) ∧
      |uEnd| ^ a / γ (uEnd,v) - |uEnd| ^ a /
        gammaApprox Λ a uEnd γ (uEnd,v) = 0 ∧
      partialV D r (uEnd,v)-radiusVApprox Λ a uEnd γ (partialV D r) (uEnd,v) = 0) := by
  dsimp only
  apply riiE2Z φ (fun p => Ω2 p / partialV (strip uIn uEnd vEnd) r p)
    (partialV (strip uIn uEnd vEnd) r) hu huEnd hvEnd
  intro v hv
  exact div_pos (hsol.2.2.2.2.2.1 (uEnd,v) ⟨⟨hu.le,le_rfl⟩,hv⟩) (hrV v hv)

/-- Graph node RIIE2-Z: the actual differences
of the two tangential scalar derivatives vanish on their respective edges.
Classical C3 regularity justifies subtracting the frozen partials. -/
theorem riiE2Z_derivative_errors {uIn uEnd vEnd Λ a : ℝ} (Ω2 r φ : ℝ × ℝ → ℝ)
    (hu : uIn < uEnd) (huEnd : uEnd < 0) (hvEnd : vEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip uIn uEnd vEnd) Ω2 r φ)
    (hrV : ∀ v ∈ Icc vEnd 0, 0 < partialV (strip uIn uEnd vEnd) r (uEnd,v)) :
    let D := strip uIn uEnd vEnd
    (∀ u ∈ Icc uIn uEnd,
      partialU D φ (u,vEnd)-partialU D (phiApprox uEnd vEnd φ) (u,vEnd) = 0) ∧
    (∀ v ∈ Icc vEnd 0,
      partialV D φ (uEnd,v)-partialV D (phiApprox uEnd vEnd φ) (uEnd,v) = 0) := by
  let D := strip uIn uEnd vEnd
  have hφ : ContDiffOn ℝ 3 φ D := hsol.2.2.2.2.1
  have hA := phiApprox_contDiffOn hu.le huEnd hvEnd.le hφ
  have hzero := riiE2Z_model (a := a) Ω2 r φ hu huEnd hvEnd hsol hrV
  constructor
  · intro u huI
    have hp : (u,vEnd) ∈ D := ⟨huI,le_rfl,hvEnd.le⟩
    have heq : partialU D (fun p => φ p-phiApprox uEnd vEnd φ p) (u,vEnd) =
        partialU D φ (u,vEnd)-partialU D (phiApprox uEnd vEnd φ) (u,vEnd) := by
      unfold partialU
      rw [fderivWithin_fun_sub (hsol.2.1 _ hp)
        (hφ.differentiableOn (by norm_num) _ hp) (hA.differentiableOn (by norm_num) _ hp)]
      rfl
    exact heq.symm.trans (hzero.1 u huI).2
  · intro v hvI
    have hp : (uEnd,v) ∈ D := ⟨⟨hu.le,le_rfl⟩,hvI⟩
    have heq : partialV D (fun p => φ p-phiApprox uEnd vEnd φ p) (uEnd,v) =
        partialV D φ (uEnd,v)-partialV D (phiApprox uEnd vEnd φ) (uEnd,v) := by
      unfold partialV
      rw [fderivWithin_fun_sub (hsol.2.1 _ hp)
        (hφ.differentiableOn (by norm_num) _ hp) (hA.differentiableOn (by norm_num) _ hp)]
      rfl
    exact heq.symm.trans (hzero.2 v hvI).2.1

end CriticalCollapse.RiiEps
