module

public import CriticalCollapse.Proofs.GGGou2.Persistence
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

namespace CriticalCollapse.GGGou2

open Set Goursat GGGou

/-- Graph node GG-GOU (GTCONT-GAPS L.74-78, Step D): the wave forcing is
`C^n` whenever the solution is `C^(n+1)`, with no sign restriction on `Λ`. -/
theorem waveForcing_regular {Λ u₀ u₁ v₀ v₁ : ℝ} {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hsol : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1)
    (n : ℕ) (hX : ContDiffOn ℝ (n + 1 : ℕ) X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)) :
    ContDiffOn ℝ n (fun p => waveF Λ (X p) (A p) (B p)) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  let I := uIcc u₀ u₁
  let J := uIcc v₀ v₁
  let Q := I ×ˢ J
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex ((convex_uIcc _ _).prod (convex_uIcc _ _))
    (rectangle_interior_nonempty hu hv)
  have hA := contDiffOn_uField (uniqueDiffOn_uIcc_of_ne hu) hQ hX hsol.2.2.2.1
  have hswap : ContDiffOn ℝ (n + 1 : ℕ) (fun p => X (p.2, p.1)) (J ×ˢ I) :=
    hX.comp ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn) (fun _ hp => ⟨hp.2, hp.1⟩)
  have hQs : UniqueDiffOn ℝ (J ×ˢ I) := uniqueDiffOn_convex ((convex_uIcc _ _).prod (convex_uIcc _ _))
    (rectangle_interior_nonempty hv hu)
  have hBs := contDiffOn_uField (uniqueDiffOn_uIcc_of_ne hv) hQs hswap
    (fun p hp => hsol.2.2.2.2.1 (p.2, p.1) ⟨hp.2, hp.1⟩)
  have hB : ContDiffOn ℝ n B Q :=
    hBs.comp ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn) (fun _ hp => ⟨hp.2, hp.1⟩)
  exact (contDiffOn_waveF_u_all Λ n).comp
    (((hX.of_le (by norm_cast; omega)).prodMk hB).prodMk hA) (fun p hp => hr p hp)

/-- Graph node GG-GOU (GTCONT-GAPS L.83-86, Step A): every linear
projection of the wave system obeys both mixed equations in the frozen scalar
partial carriers, with actual one-sided transverse derivatives. -/
theorem projected_mixed_derivatives {Λ u₀ u₁ v₀ v₁ : ℝ} {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hsol : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1)
    (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :
    (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun t => partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
        (fun q => L (X q)) (p.1, t)) (L (waveF Λ (X p) (A p) (B p))) (uIcc v₀ v₁) p.2) ∧
    (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun s => partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
        (fun q => L (X q)) (s, p.2)) (L (waveF Λ (X p) (A p) (B p))) (uIcc u₀ u₁) p.1) := by
  let I := uIcc u₀ u₁
  let J := uIcc v₀ v₁
  let Q := I ×ˢ J
  let F := fun p => waveF Λ (X p) (A p) (B p)
  obtain ⟨hXc, hAc, hBc, hdu, hdv, hdvA⟩ := hsol
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex ((convex_uIcc _ _).prod (convex_uIcc _ _))
    (rectangle_interior_nonempty hu hv)
  have hF : ContinuousOn F Q :=
    (continuousOn_waveF Λ).comp (hXc.prodMk (hAc.prodMk hBc)) (fun p hp => (hr p hp).ne')
  have hduB := schwarz_finite ordConnected_uIcc ordConnected_uIcc
    ⟨v₀, left_mem_uIcc, v₁, right_mem_uIcc, hv⟩ hXc hAc hBc hF hdu hdv hdvA
  have hfd := hasFDerivWithinAt_of_slices (convex_uIcc _ _) (convex_uIcc _ _)
    (rectangle_interior_nonempty hu hv)
    (L.continuous.comp_continuousOn hXc) (L.continuous.comp_continuousOn hAc)
    (L.continuous.comp_continuousOn hBc)
    (fun p hp => L.hasFDerivAt.comp_hasDerivWithinAt p.1 (hdu p hp))
    (fun p hp => L.hasFDerivAt.comp_hasDerivWithinAt p.2 (hdv p hp))
  have hU : EqOn (partialU Q (fun q => L (X q))) (fun q => L (A q)) Q := by
    intro p hp
    unfold partialU
    have hd : HasFDerivWithinAt (fun q => L (X q)) (sliceDifferential (L (A p)) (L (B p))) Q p :=
      hfd p hp
    rw [hd.fderivWithin (hQ p hp)]
    simp
  have hV : EqOn (partialV Q (fun q => L (X q))) (fun q => L (B q)) Q := by
    intro p hp
    unfold partialV
    have hd : HasFDerivWithinAt (fun q => L (X q)) (sliceDifferential (L (A p)) (L (B p))) Q p :=
      hfd p hp
    rw [hd.fderivWithin (hQ p hp)]
    simp
  constructor
  · intro p hp
    exact (L.hasFDerivAt.comp_hasDerivWithinAt p.2 (hdvA p hp)).congr_of_mem
      (fun t ht => hU ⟨hp.1, ht⟩) hp.2
  · intro p hp
    exact (L.hasFDerivAt.comp_hasDerivWithinAt p.1 (hduB p hp)).congr_of_mem
      (fun s hs => hV ⟨hs, hp.2⟩) hp.1

end CriticalCollapse.GGGou2
