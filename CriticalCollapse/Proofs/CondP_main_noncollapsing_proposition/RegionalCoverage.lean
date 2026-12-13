module

public import CriticalCollapse.Proofs.P66ExtA.NativeExteriorCoverage
public import CriticalCollapse.Proofs.LocRi191.Radius

@[expose] public section

namespace CriticalCollapse.Cond

open Set Geom LocRi191 P66ExtA DoubleNull MeasureTheory

set_option autoImplicit false

/-- Exterior coverage at its top outgoing label supplies the lower-right
corner of the mixed domain. The backward-past property then gives the
entire mixed domain for the very same regional witness. -/
theorem mainNoncollapsing_fullDomain_of_exteriorCoverage
    {k : ℕ} {Λ a t V₀ : ℝ} {T K : ℝ → ℝ}
    {centre : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kM a t (K V₀)) (dataM a t (K V₀)) centerLine
      centre Ωd rd φd)
    (hat : a ≤ t) (hV₀ : 0 ≤ V₀) (hWidth : 0 ≤ T V₀)
    (hChart : IsIncrDiffeoOn 4 T (Function.invFunOn T (Icc 0 V₀)) (Icc 0 V₀) (Icc 0 (T V₀)))
    (hCoverage : outgoingChartDomain (Icc a t) (Icc 0 (T V₀))
      (K ∘ Function.invFunOn T (Icc 0 V₀)) d.domain = exteriorRectangle a t (T V₀)) :
    d.domain = kM a t (K V₀) := by
  have hCorner : (a, T V₀) ∈ exteriorRectangle a t (T V₀) :=
    ⟨⟨le_rfl, hat⟩, hWidth, le_rfl⟩
  rw [← hCoverage] at hCorner
  have hInv : Function.invFunOn T (Icc 0 V₀) (T V₀) = V₀ :=
    hChart.leftInvOn ⟨hV₀, le_rfl⟩
  have hMapped : (a, K (Function.invFunOn T (Icc 0 V₀) (T V₀))) ∈ d.domain := hCorner.2
  have hCorner' : (a, K V₀) ∈ d.domain := by
    simpa only [hInv] using hMapped
  exact Subset.antisymm d.sub (fun p hp => d.past.2 _ hCorner' p hp ⟨hp.1, hp.2.2.2⟩)

/-- The radius wave equation propagates the positive outgoing slope
backward from the terminal ray or the normalized centre. -/
theorem mainNoncollapsing_fullWidthSlope {Λ a t X : ℝ} {centre : ℝ → ℝ}
    {Ωd rd φd : ℝ × ℝ → ℝ} (hΛ : Λ ≤ 0)
    (d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine centre Ωd rd φd)
    (hFull : d.domain = kM a t X)
    (hTop : ∀ v ∈ Icc t X, 0 < partialV d.domain d.radius (t, v)) :
    ∀ p ∈ d.domain, 0 < partialV d.domain d.radius p := by
  intro p hp
  obtain ⟨ha, ht, huv, hX⟩ := d.sub hp
  let b := min t p.2
  have hpb : p.1 ≤ b := le_min ht huv
  have hSeg (u : ℝ) (hu : u ∈ Icc p.1 b) : (u, p.2) ∈ d.domain :=
    hFull.symm ▸ ⟨ha.trans hu.1, hu.2.trans (min_le_left _ _), hu.2.trans (min_le_right _ _), hX⟩
  have hAtB : 0 < partialV d.domain d.radius (b, p.2) := by
    rcases le_total t p.2 with h | h
    · simpa only [b, min_eq_left h] using hTop p.2 ⟨h, hX⟩
    · have hCentre : (b, p.2) ∈ centerLine := min_eq_right h
      rw [(d.centre _ ⟨hSeg b ⟨hpb, le_rfl⟩, hCentre⟩).2.1]
      norm_num
  have hRadius : ∀ q ∈ d.domain, 0 ≤ d.radius q := by
    intro q hq
    by_cases hc : q ∈ centerLine
    · rw [(d.centre q ⟨hq, hc⟩).1]
    · exact (d.positive q hq hc).le
  have hMixed (u : ℝ) (hu : u ∈ Icc p.1 b) :
      partialU d.domain (partialV d.domain d.radius) (u, p.2) ≤ 0 := by
    have h := (d.solution.2.2.2.2.2.2 _ (hSeg u hu)).2.1
    have hProd := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hΛ (d.solution.2.2.2.2.2.1 _ (hSeg u hu)).le)
      (hRadius _ (hSeg u hu))
    linarith only [h, hProd]
  have hNonneg := intervalIntegral.integral_nonneg (μ := volume) (f := fun u =>
    -partialU d.domain (partialV d.domain d.radius) (u, p.2)) hpb
    (fun u hu => neg_nonneg.mpr (hMixed u hu))
  rw [intervalIntegral.integral_neg] at hNonneg
  have hNeg := neg_nonneg.mp hNonneg
  have hRadius₂ : ContDiffOn ℝ 2 d.radius d.domain := d.solution.2.2.2.1.of_le (by norm_num)
  have hIntegral := Energy2.integral_partialU_segment (a := p.1) (b := b) (V := p.2)
    d.solution.2.1 (contDiffOn_partialV hRadius₂ d.solution.2.1)
    (fun u hu => hSeg u (by rwa [uIcc_of_le hpb] at hu))
  rw [hIntegral] at hNeg
  have hOrder : partialV d.domain d.radius (b, p.2) ≤ partialV d.domain d.radius p := by
    obtain ⟨u,v⟩ := p
    exact sub_nonpos.mp hNeg
  exact hAtB.trans_le hOrder

/-- The lapse in the upper chart acquires the inverse outgoing Jacobian.
At the seam this gives the exact matching identity in the corrected M1. -/
theorem mainNoncollapsing_seamMatching {n : ℕ} {Vε V₀ v : ℝ}
    (hV : Vε < V₀) {F K : ℝ → ℝ} {j : ℝ}
    (hF : IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vε V₀))
      (Icc Vε V₀) (Icc (F Vε) (F V₀)))
    (hFd : HasDerivAt F j Vε) (hKv : K Vε = v)
    (hKd : HasDerivAt K (2 * (n : ℝ) * |Vε| ^ (2 * (n : ℝ) - 1)) Vε)
    (Ω r φ : ℝ × ℝ → ℝ) :
    let H := K ∘ Function.invFunOn F (Icc Vε V₀)
    let I := Icc (F Vε) (F V₀)
    ∀ u : ℝ,
      outgoingChartField H r (u, F Vε) = r (u, v) ∧
      outgoingChartField H φ (u, F Vε) = φ (u, v) ∧
      outgoingChartLapse I H Ω (u, F Vε) * deriv F Vε =
        2 * (n : ℝ) * |Vε| ^ (2 * (n : ℝ) - 1) * Ω (u, v) := by
  intro H I u
  let Iold := Icc Vε V₀
  have hε : Vε ∈ Iold := ⟨le_rfl, hV.le⟩
  have hLeft := hF.leftInvOn hε
  have hDerF := hFd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hV _ hε)
  have hI : F Vε ∈ I := hF.mapsTo hε
  have hFI := hF.symm.derivWithin_inv_mul (by norm_num) hI
  change derivWithin F Iold (Function.invFunOn F Iold (F Vε)) *
    derivWithin (Function.invFunOn F Iold) I (F Vε) = 1 at hFI
  rw [hLeft, hDerF] at hFI
  have hBack := (hF.contDiffOn_inv.differentiableOn (by norm_num) _ hI).hasDerivWithinAt
  have hKd' : HasDerivAt K (2 * (n : ℝ) * |Vε| ^ (2 * (n : ℝ) - 1))
      (Function.invFunOn F Iold (F Vε)) := hLeft.symm ▸ hKd
  have hDer := (hKd'.comp_hasDerivWithinAt (F Vε) hBack).derivWithin (hF.uniqueDiffOn' _ hI)
  have hPoint : H (F Vε) = v := (congrArg K hLeft).trans hKv
  refine ⟨congrArg (fun w => r (u, w)) hPoint, congrArg (fun w => φ (u, w)) hPoint, ?_⟩
  change Ω (u, H (F Vε)) * derivWithin H I (F Vε) * deriv F Vε = _
  rw [hPoint, hDer, hFd.deriv]
  calc
    _ = 2 * (n : ℝ) * |Vε| ^ (2 * (n : ℝ) - 1) * Ω (u, v) *
          (j * derivWithin (Function.invFunOn F Iold) I (F Vε)) := by ring
    _ = _ := by rw [hFI, mul_one]

end CriticalCollapse.Cond
