module

public import CriticalCollapse.Proofs.NonColl.Family
public import CriticalCollapse.Proofs.Bnc181.RpLoc
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace CriticalCollapse.NonColl

open Set
open scoped ContDiff

/-- Graph node BN-10 and D6-CUTOFFS (BRANCH-NEGATIVE L.317–319,
COVERING L.274–277). The uniform positive lower Jacobian gives a
single interior comparison cutoff for all parameters in its range.
The upper cap is the independently fixed exterior bootstrap width. -/
theorem bn10_commonExteriorCutoff {κ V₀ V₆ εstar : ℝ}
    {coordinate : ℝ → ℝ → ℝ} (hκ : 0 < κ) (hV₀ : 0 < V₀) (hV₆ : 0 < V₆)
    (hzero : ∀ ε ∈ Ioo (0 : ℝ) εstar, coordinate ε 0 = 0)
    (hchart : ∀ ε ∈ Ioo (0 : ℝ) εstar, DifferentiableOn ℝ (coordinate ε) (Icc 0 V₀))
    (hlower : ∀ ε ∈ Ioo (0 : ℝ) εstar, ∀ V ∈ Icc 0 V₀,
      κ ≤ derivWithin (coordinate ε) (Icc 0 V₀) V) :
    let Vsharp := min (κ * V₀ / 2) V₆
    0 < Vsharp ∧ Vsharp ≤ V₆ ∧ ∀ ε ∈ Ioo (0 : ℝ) εstar,
      2 * Vsharp ≤ coordinate ε V₀ := by
  refine ⟨lt_min (by positivity) hV₆, min_le_right _ _, ?_⟩
  intro ε hε
  have hdiff := hchart ε hε
  have hder : ∀ V ∈ interior (Icc (0 : ℝ) V₀), κ ≤ deriv (coordinate ε) V := by
    intro V hV
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hV)]
    exact hlower ε hε V (interior_subset hV)
  have hg := (convex_Icc 0 V₀).mul_sub_le_image_sub_of_le_deriv
    hdiff.continuousOn (hdiff.mono interior_subset) hder
    0 ⟨le_rfl,hV₀.le⟩ V₀ ⟨hV₀.le,le_rfl⟩ hV₀.le
  rw [sub_zero, hzero ε hε, sub_zero] at hg
  have hcap := min_le_left (κ * V₀ / 2) V₆
  linarith

/-- Graph node BN-10(iii) (BRANCH-NEGATIVE L.317–322): the lower radius
derivative on the background cone gives both the interior margin and the
strict gap to the outer background radius. The endpoint error then
preserves half of the interior margin. -/
theorem bn10_radiusMargins
    {uIn c c₀ V₀ Vsharp E ε : ℝ} {radius0 : ℝ → ℝ} {R : ℝ}
    (huIn : uIn < 0) (hc₀ : 0 < c₀) (hsharp : 0 < Vsharp) (hwidth : Vsharp ≤ V₀)
    (hr0 : DifferentiableOn ℝ radius0 (Icc 0 V₀))
    (hder : ∀ V ∈ Icc 0 V₀,
      c₀ * |uIn| ^ (c ^ 2 + 2) ≤ derivWithin radius0 (Icc 0 V₀) V)
    (herr : |R - radius0 Vsharp| ≤ E * ε)
    (hε : E * ε ≤ c₀ * |uIn| ^ (c ^ 2 + 2) * (Vsharp - Vsharp / 2) / 2) :
    let Vflat := Vsharp / 2
    let rIn := radius0 Vflat
    let μ := c₀ * |uIn| ^ (c ^ 2 + 2) * (Vsharp - Vflat) / 2
    0 < μ ∧ rIn + μ ≤ R ∧
    c₀ * |uIn| ^ (c ^ 2 + 2) * (V₀ - Vflat) ≤ radius0 V₀ - rIn ∧
    0 < c₀ * |uIn| ^ (c ^ 2 + 2) * (V₀ - Vflat) := by
  have hs : 0 < c₀ * |uIn| ^ (c ^ 2 + 2) :=
    mul_pos hc₀ (Real.rpow_pos_of_pos (abs_pos.mpr huIn.ne) _)
  have hflat : Vsharp / 2 ∈ Icc (0 : ℝ) V₀ := ⟨by linarith, by linarith⟩
  have hg (V) (hV : V ∈ Icc (0 : ℝ) V₀) (hle : Vsharp / 2 ≤ V) :
      c₀ * |uIn| ^ (c ^ 2 + 2) * (V - Vsharp / 2) ≤ radius0 V - radius0 (Vsharp / 2) := by
    apply (convex_Icc 0 V₀).mul_sub_le_image_sub_of_le_deriv hr0.continuousOn
      (hr0.mono interior_subset) _ _ hflat V hV hle
    intro x hx
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
    exact hder x (interior_subset hx)
  have hR := hg Vsharp ⟨hsharp.le, hwidth⟩ (by linarith)
  refine ⟨div_pos (mul_pos hs (by linarith)) (by norm_num), ?_,
    hg V₀ ⟨by linarith, le_rfl⟩ (by linarith), mul_pos hs (by linarith)⟩
  linarith [(abs_le.mp herr).1]

/-- Graph node BN-10(iv) (BRANCH-NEGATIVE L.323–326): the regular centre
and positive radial derivative make the closed cone a C4 increasing
bijection onto its full radial interval. The radial datum is pulled back
by the inverse on that interval, including both endpoints. -/
theorem bn10_radialParametrization
    {centre Vsharp rIn μ : ℝ} {radius φ : ℝ → ℝ}
    (hends : centre < Vsharp)
    (hr : ContDiffOn ℝ 4 radius (Icc centre Vsharp))
    (hφ : ContDiffOn ℝ 3 φ (Icc centre Vsharp))
    (hzero : radius centre = 0)
    (hpos : ∀ x ∈ Icc centre Vsharp, 0 < derivWithin radius (Icc centre Vsharp) x)
    (hmargin : rIn + μ ≤ radius Vsharp) :
    ∃ ξ d : ℝ → ℝ,
      ContDiffOn ℝ 4 radius (Icc centre Vsharp) ∧
      StrictMonoOn radius (Icc centre Vsharp) ∧
      BijOn radius (Icc centre Vsharp) (Icc 0 (radius Vsharp)) ∧
      InvOn ξ radius (Icc centre Vsharp) (Icc 0 (radius Vsharp)) ∧
      MapsTo ξ (Icc 0 (radius Vsharp)) (Icc centre Vsharp) ∧
      ContDiffOn ℝ 4 ξ (Icc 0 (radius Vsharp)) ∧
      ContDiffOn ℝ 3 d (Icc 0 (radius Vsharp)) ∧
      Icc 0 (rIn + μ) ⊆ Icc 0 (radius Vsharp) ∧
      ∀ ρ ∈ Icc 0 rIn, d ρ = φ (ξ ρ) := by
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc ⟨centre, ⟨le_rfl,hends.le⟩, Vsharp, ⟨hends.le,le_rfl⟩, hends.ne⟩
    hr (by norm_num) hpos
  have himage := hr.continuousOn.image_Icc_of_monotoneOn hends.le hd.strictMonoOn.monotoneOn
  rw [hzero] at himage
  have hbij : BijOn radius (Icc centre Vsharp) (Icc 0 (radius Vsharp)) := by
    rw [← himage]
    exact ⟨hd.mapsTo, hd.strictMonoOn.injOn, surjOn_image _ _⟩
  have hinv : ContDiffOn ℝ 4 (Function.invFunOn radius (Icc centre Vsharp))
      (Icc 0 (radius Vsharp)) := himage ▸ hd.contDiffOn_inv
  have hmaps := hbij.surjOn.mapsTo_invFunOn
  refine ⟨Function.invFunOn radius (Icc centre Vsharp),
    φ ∘ Function.invFunOn radius (Icc centre Vsharp), hr, hd.strictMonoOn, hbij,
    hbij.invOn_invFunOn, hmaps, hinv, hφ.comp (hinv.of_le (by norm_num)) hmaps,
    Icc_subset_Icc le_rfl hmargin, ?_⟩
  intro ρ _
  rfl

/-- Graph node P:main-noncollapsing-proposition#convergence-on-c-in
(BRANCH-NEGATIVE L.317–326, BNASM-CLOSE §5). The shared radial interval
is obtained from the actual background radius on the exterior cone and
the radius difference in the complete BN-05e input. The background
derivative is restricted from the double-null domain to the cone before
applying the closed-interval estimate. -/
theorem mainNoncollapsingProposition_convergenceOnCIn_of_radiusDifference
    {c η uIn V₀ Vsharp c₀ εdiff : ℝ}
    {d : ℝ → ℝ → ℝ} {d₀ : ℝ → ℝ}
    {radius : ℝ → ℝ × ℝ → ℝ} {radius0 : ℝ × ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)}
    (huIn : uIn < 0) (hc₀ : 0 < c₀)
    (hsharp : 0 < Vsharp) (hwidth : Vsharp ≤ V₀)
    (hεdiff : 0 < εdiff)
    (hcone : MapsTo (fun v => (uIn,v)) (Icc 0 V₀) D₀)
    (hr0 : DifferentiableOn ℝ radius0 D₀)
    (hrIn : 0 < radius0 (uIn,Vsharp / 2))
    (hder : ∀ V ∈ Icc 0 V₀,
      c₀ * |uIn| ^ (c ^ 2 + 2) ≤ partialV D₀ radius0 (uIn,V))
    (hBN05e : ∃ C > 0,
      ContDiffOn ℝ 2 d₀ (Icc 0 (radius0 (uIn,V₀))) ∧
      ∀ ε ∈ Ioo (0 : ℝ) εdiff,
        ContDiffOn ℝ 2 (d ε) (Icc 0 (radius ε (uIn,Vsharp))) ∧
        (∀ i ≤ 2, ∀ ρ ∈ Icc 0 (radius ε (uIn,Vsharp)),
          |iteratedDerivWithin i (d ε) (Icc 0 (radius ε (uIn,Vsharp))) ρ -
            iteratedDerivWithin i d₀ (Icc 0 (radius0 (uIn,V₀))) ρ| ≤ C * ε) ∧
        (∀ w ∈ Icc 0 Vsharp,
          |radius ε (uIn,w) - radius0 (uIn,w)| ≤ C * ε * |uIn| ^ (c ^ 2 + 2 - 2 * η))) :
    let rIn := radius0 (uIn,Vsharp / 2)
    ∃ εfam > 0, ∃ C > 0,
      εfam ≤ εdiff ∧ ContDiffOn ℝ 2 d₀ (Icc 0 rIn) ∧
      ∀ ε ∈ Ioo (0 : ℝ) εfam,
        ContDiffOn ℝ 2 (d ε) (Icc 0 rIn) ∧
        ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
          |iteratedDerivWithin i (d ε) (Icc 0 rIn) ρ -
            iteratedDerivWithin i d₀ (Icc 0 rIn) ρ| ≤ C * ε := by
  let rIn := radius0 (uIn,Vsharp / 2)
  let μ := c₀ * |uIn| ^ (c ^ 2 + 2) * (Vsharp - Vsharp / 2) / 2
  obtain ⟨C, hC, hd₀, hdiff⟩ := hBN05e
  let E := C * |uIn| ^ (c ^ 2 + 2 - 2 * η)
  have hu : 0 < |uIn| := abs_pos.mpr huIn.ne
  have hE : 0 < E := mul_pos hC (Real.rpow_pos_of_pos hu _)
  have hμ : 0 < μ := by
    dsimp only [μ]
    exact div_pos (mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos hu _)) (by linarith))
      (by norm_num)
  have hV₀ : 0 < V₀ := hsharp.trans_le hwidth
  have hslice (V : ℝ) (hV : V ∈ Icc (0 : ℝ) V₀) :
      HasDerivWithinAt (fun w => radius0 (uIn,w)) (partialV D₀ radius0 (uIn,V))
        (Icc 0 V₀) V :=
    Bnc181.hasDerivWithinAt_slice_v (hr0 (uIn,V) (hcone hV)) hcone
  have hbgDer : DifferentiableOn ℝ (fun w => radius0 (uIn,w)) (Icc 0 V₀) :=
    fun V hV => (hslice V hV).differentiableWithinAt
  have hbgLower (V : ℝ) (hV : V ∈ Icc (0 : ℝ) V₀) :
      c₀ * |uIn| ^ (c ^ 2 + 2) ≤ derivWithin (fun w => radius0 (uIn,w)) (Icc 0 V₀) V := by
    rw [(hslice V hV).derivWithin (uniqueDiffOn_Icc hV₀ V hV)]
    exact hder V hV
  have hbg : rIn ≤ radius0 (uIn,V₀) := by
    have hg := bn10_radiusMargins (R := radius0 (uIn,Vsharp)) (E := 0) (ε := 0)
      huIn hc₀ hsharp hwidth hbgDer hbgLower (by simp)
      (by simpa only [zero_mul] using hμ.le)
    linarith [hg.2.2.1, hg.2.2.2]
  let εfam := min εdiff (μ / E)
  have hεfam : 0 < εfam := lt_min hεdiff (div_pos hμ hE)
  refine ⟨εfam, hεfam, C, hC, min_le_left _ _, hd₀.mono (Icc_subset_Icc le_rfl hbg), ?_⟩
  intro ε hε
  obtain ⟨hd, hscalar, hradius⟩ :=
    hdiff ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hEndpoint : |radius ε (uIn,Vsharp) - radius0 (uIn,Vsharp)| ≤ E * ε := by
    simpa only [E, mul_right_comm C] using hradius Vsharp ⟨hsharp.le,le_rfl⟩
  have hsmall : E * ε ≤ μ := by
    rw [mul_comm]
    exact (le_div_iff₀ hE).mp (hε.2.trans_le (min_le_right _ _)).le
  have hg := bn10_radiusMargins huIn hc₀ hsharp hwidth hbgDer hbgLower hEndpoint hsmall
  have hR : rIn ≤ radius ε (uIn,Vsharp) := by linarith [hg.1, hg.2.1]
  refine ⟨hd.mono (Icc_subset_Icc le_rfl hR), ?_⟩
  apply mainNoncollapsing_convergenceOnCIn_restrict hrIn hR hbg hd hd₀
  intro i hi ρ hρ
  exact hscalar i hi ρ (Icc_subset_Icc le_rfl hR hρ)

/-- Graph node P:main-noncollapsing-proposition#in-particular-family
(BRANCH-NEGATIVE L.317–326, BNASM-CLOSE §6.4). Derive the common radial
range from the BN-05e radius difference, then combine the resulting C2
convergence with both clauses of BN-13 on the negative family. -/
theorem mainNoncollapsingProposition_convergentFamily_of_radiusDifference
    {Λ c η uIn V₀ Vsharp c₀ εdiff εstar : ℝ}
    {d : ℝ → ℝ → ℝ} {d₀ : ℝ → ℝ}
    {radius : ℝ → ℝ × ℝ → ℝ} {radius0 : ℝ × ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)}
    (huIn : uIn < 0) (hc₀ : 0 < c₀)
    (hsharp : 0 < Vsharp) (hwidth : Vsharp ≤ V₀)
    (hεdiff : 0 < εdiff) (hεstar : 0 < εstar)
    (hcone : MapsTo (fun v => (uIn,v)) (Icc 0 V₀) D₀)
    (hr0 : DifferentiableOn ℝ radius0 D₀)
    (hrIn : 0 < radius0 (uIn,Vsharp / 2))
    (hder : ∀ V ∈ Icc 0 V₀,
      c₀ * |uIn| ^ (c ^ 2 + 2) ≤ partialV D₀ radius0 (uIn,V))
    (hBN05e : ∃ C > 0,
      ContDiffOn ℝ 2 d₀ (Icc 0 (radius0 (uIn,V₀))) ∧
      ∀ ε ∈ Ioo (0 : ℝ) εdiff,
        ContDiffOn ℝ 2 (d (-ε)) (Icc 0 (radius ε (uIn,Vsharp))) ∧
        (∀ i ≤ 2, ∀ ρ ∈ Icc 0 (radius ε (uIn,Vsharp)),
          |iteratedDerivWithin i (d (-ε)) (Icc 0 (radius ε (uIn,Vsharp))) ρ -
            iteratedDerivWithin i d₀ (Icc 0 (radius0 (uIn,V₀))) ρ| ≤ C * ε) ∧
        (∀ w ∈ Icc 0 Vsharp,
          |radius ε (uIn,w) - radius0 (uIn,w)| ≤ C * ε * |uIn| ^ (c ^ 2 + 2 - 2 * η)))
    (hBN13 : ∀ lam ∈ Ioo (-εstar) (0 : ℝ),
      (∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (radius0 (uIn,Vsharp / 2)) (d lam) D Ω2 r φ) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (radius0 (uIn,Vsharp / 2)) (d lam) D Ω2 r φ →
          D = domainOfDependence (radius0 (uIn,Vsharp / 2))) :
    let rIn := radius0 (uIn,Vsharp / 2)
    ∃ εfam > 0, ∃ C > 0,
      εfam ≤ εdiff ∧ εfam ≤ εstar ∧
      (∀ ε ∈ Ioo (0 : ℝ) εfam, ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
        |iteratedDerivWithin i (d (-ε)) (Icc 0 rIn) ρ -
          iteratedDerivWithin i d₀ (Icc 0 rIn) ρ| ≤ C*ε) ∧
    ContDiffOn ℝ 2 d₀ (Icc 0 rIn) ∧
    (∀ lam ∈ Ioo (-εfam) (0 : ℝ), ContDiffOn ℝ 2 (d lam) (Icc 0 rIn)) ∧
    (∀ δ > 0, ∃ ε ∈ Ioo (0 : ℝ) εfam, ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
      |iteratedDerivWithin i (d (-ε)) (Icc 0 rIn) ρ -
        iteratedDerivWithin i d₀ (Icc 0 rIn) ρ| < δ) ∧
    (∀ lam ∈ Ioo (-εfam) (0 : ℝ),
      ∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (d lam) D Ω2 r φ) ∧
    (∀ lam ∈ Ioo (-εfam) (0 : ℝ),
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (d lam) D Ω2 r φ →
        D = domainOfDependence rIn ∧ ¬ FormsSingularity rIn D ∧
        (∀ p ∈ domainOfDependence rIn,
          0 ≤ r p ∧ (r p = 0 ↔ p ∈ centerLine)) ∧
        (∀ p ∈ domainOfDependence rIn,
          p ∈ centerLine → hawkingMass Λ D Ω2 r p = 0)) := by
  obtain ⟨εconv,hεconv,C,hC,hcap,hd₀,hconv⟩ :=
    mainNoncollapsingProposition_convergenceOnCIn_of_radiusDifference
      huIn hc₀ hsharp hwidth hεdiff hcone hr0 hrIn hder hBN05e
  let εfam := min εconv εstar
  have hεfam : 0 < εfam := lt_min hεconv hεstar
  have hconv' (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) εfam) :=
    hconv ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hfamily := mainNoncollapsingProposition_inParticularFamily_of_inputs
    (Λ := Λ) hεfam ⟨C,hC,hd₀,hconv'⟩ (fun lam hlam =>
      hBN13 lam ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hlam.1, hlam.2⟩)
  exact ⟨εfam,hεfam,C,hC,(min_le_left _ _).trans hcap,min_le_right _ _,
    (fun ε hε => (hconv' ε hε).2),hfamily⟩

end CriticalCollapse.NonColl
