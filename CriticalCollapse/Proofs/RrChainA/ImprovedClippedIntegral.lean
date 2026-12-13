module

public import CriticalCollapse.Proofs.RrChainA.ClippedFlux

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull Ria279

/-- K4a: integrating the Young majorant over the clipped past retains
the incoming cone flux and costs at most two widths times the quadratic
flux level and half the squared width times the forcing density. -/
theorem r63b4_integrateClippedYoung {D : Set (ℝ × ℝ)} {u v seam k Q B : ℝ}
    (huv : u ≤ v) (hus : u ≤ seam) (hk : 0 ≤ k) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : clippedDelta7 u v seam ⊆ D)
    (hz : ∀ t ∈ Icc u (min v seam), partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0)
    (hE : ∀ p ∈ clippedDelta7 u v seam, clippedEnergy7 D f p.1 p.2 seam ≤ B)
    (hpoint : ∀ p ∈ clippedDelta7 u v seam,
      partialV D (fun q => (partialU D f q)^2) p -
        partialU D (fun q => (partialV D f q)^2) p ≤
          k*((partialU D f p)^2+(partialV D f p)^2)+Q) :
    clippedEnergy7 D f u v seam ≤
      (∫ t in min v seam..v, (partialV D f (min v seam,t))^2) +
        2*k*(v-u)*B+Q*(v-u)^2/2 := by
  let A := fun q => (partialU D f q)^2
  let G := fun q => (partialV D f q)^2
  let J := fun q => partialV D A q - partialU D G q
  let density := fun q => A q + G q
  have hcU := contDiffOn_partialU (n := 1) hf hD
  have hcV := contDiffOn_partialV (n := 1) hf hD
  have hA : ContDiffOn ℝ 1 A D := hcU.pow 2
  have hG : ContDiffOn ℝ 1 G D := hcV.pow 2
  have hJ : ContinuousOn J (clippedDelta7 u v seam) :=
    ((contDiffOn_partialV (n := 0) hA hD).continuousOn.sub
      (contDiffOn_partialU (n := 0) hG hD).continuousOn).mono hsub
  have hd : ContinuousOn density (clippedDelta7 u v seam) :=
    (hA.continuousOn.add hG.continuousOn).mono hsub
  have hmaj := r63b3srcClipped_bulkMono7 huv hus hJ
    ((continuousOn_const.mul hd).add continuousOn_const) hpoint
  have hdiv := r63b3_clippedDivergence huv hus hD hsub hA hG
    (fun t ht => by simp [A,G,(hz t ht).1,(hz t ht).2])
  have hslice := r63b3srcClipped_density7 huv hus hB
    (hcU.continuousOn.mono hsub) (hcV.continuousOn.mono hsub)
    (fun t ht => by
      have h := hE (u,t) ⟨le_rfl,le_min ht.1 hus,ht.2⟩
      have hn := intervalIntegral.integral_nonneg (μ := volume) ht.1
        (f := fun s => (partialV D f (u,s))^2) (fun _ _ => sq_nonneg _)
      dsimp only [clippedEnergy7] at h
      linarith only [h,hn])
    (fun s hs => by
      have h := hE (s,v) ⟨hs.1,hs.2,le_rfl⟩
      have hn := intervalIntegral.integral_nonneg (μ := volume) hs.2
        (f := fun t => (partialU D f (t,v))^2) (fun _ _ => sq_nonneg _)
      dsimp only [clippedEnergy7] at h
      linarith only [h,hn])
  have hconst : (∫ s in u..min v seam, ∫ _t in s..v, Q) ≤ Q*(v-u)^2/2 := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      (f := fun _ : ℝ => v) (g := fun s => s) intervalIntegrable_const
        (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    have he : 0 ≤ Q*(v-min v seam)^2 := by positivity
    nlinarith only [he]
  change (∫ s in u..min v seam, ∫ t in s..v, J (s,t)) ≤
    ∫ s in u..min v seam, ∫ t in s..v, (k*density (s,t)+Q) at hmaj
  rw [r63b3srcClipped_bulkAdd7 huv hus (f := fun q => k*density q) (g := fun _ => Q)
    (continuousOn_const.mul hd) continuousOn_const]
    at hmaj
  simp only [intervalIntegral.integral_const_mul] at hmaj
  change (∫ s in u..min v seam, ∫ t in s..v, J (s,t)) =
    clippedEnergy7 D f u v seam - ∫ t in min v seam..v, G (min v seam,t) at hdiv
  exact by
    change (∫ s in u..min v seam, ∫ t in s..v, density (s,t)) ≤ 2*(v-u)*B at hslice
    have hscaled := mul_le_mul_of_nonneg_left hslice hk
    change clippedEnergy7 D f u v seam ≤
      (∫ t in min v seam..v, G (min v seam,t)) + 2*k*(v-u)*B+Q*(v-u)^2/2
    linarith only [hmaj,hdiv,hscaled,hconst]

end CriticalCollapse.RrChainA
