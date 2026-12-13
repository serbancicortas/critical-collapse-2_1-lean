module

public import CriticalCollapse.Proofs.CondCOV_ROOT.ExteriorWidth
public import CriticalCollapse.Proofs.BnChainB.Backward
public import CriticalCollapse.Proofs.BnChainB.EqualRadius
import CriticalCollapse.Proofs.GammaCe.GammaFormula
import CriticalCollapse.Proofs.LocRi191.BackwardMixed

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 B0x287 BnChainA BnChainB Elem FrontierBP Geom

set_option autoImplicit false

private theorem monotone_radius_slice {a l b : ℝ} {D : Set (ℝ × ℝ)}
    {r : ℝ × ℝ → ℝ} (hLine : ∀ v ∈ Icc l b, (a, v) ∈ D)
    (hDiff : DifferentiableOn ℝ r D) (hPos : ∀ v ∈ Icc l b, 0 < partialV D r (a, v)) :
    StrictMonoOn (fun v => r (a, v)) (Icc l b) := by
  have hDeriv (v : ℝ) (hv : v ∈ Icc l b) :=
    GammaCe.trace_hasDerivWithinAt hLine (hDiff _ (hLine v hv))
  apply strictMonoOn_of_deriv_pos (convex_Icc l b) (fun v hv => (hDeriv v hv).continuousWithinAt)
  intro v hv
  rw [interior_Icc] at hv
  have hMem : v ∈ Icc l b := ⟨hv.1.le, hv.2.le⟩
  exact ((hDeriv v hMem).hasDerivAt (Icc_mem_nhds hv.1 hv.2)).deriv.symm ▸ hPos v hMem

private theorem background_radius_strictMonoOn
    {n : ℕ} {Λ κ CE CI uIn₀ V₀ u₁ W : ℝ}
    (hu₁ : u₁ ∈ Ioo uIn₀ 0) (hWidth : W ≤ V₀)
    {Ωbg rbg φbg : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg) :
    StrictMonoOn (fun w => rbg (u₁, w)) (Icc 0 W) := by
  have hLine (w : ℝ) (hw : w ∈ Icc 0 W) : (u₁, w) ∈ regionExt uIn₀ V₀ :=
    ⟨hu₁.1.le, hu₁.2, hw.1, hw.2.trans hWidth⟩
  have hSub : regionExt uIn₀ V₀ ⊆ b0P n uIn₀ V₀ := fun _ hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  apply monotone_radius_slice hLine ((hBg.1.1.2.2.2.1.differentiableOn (by norm_num)).mono hSub)
  intro w hw
  have hSlope := hBg.2.2.1 _ (hLine w hw)
  exact hSlope.2.trans_le hSlope.1

private theorem radius_interpolate {W l b M : ℝ} {g R : ℝ → ℝ}
    (hW : 0 < W) (hlb : l < b) (hg : StrictMonoOn g (Icc 0 W))
    (hR : ContinuousOn R (Icc l b)) (hInc : R l ≤ R b)
    (hLeft : |R l - g 0| ≤ M) (hRight : |R b - g W| ≤ M) :
    ∃ H : ℝ → ℝ, H 0 = l ∧ H W = b ∧
      ∀ w ∈ Icc 0 W, H w ∈ Icc l b ∧ |R (H w) - g w| ≤ M := by
  have hZero : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl, hW.le⟩
  have hEnd : W ∈ Icc 0 W := ⟨hW.le, le_rfl⟩
  have hGap : 0 < g W - g 0 := sub_pos.mpr (hg hZero hEnd hW)
  let t := fun w => (g w - g 0) / (g W - g 0)
  let target := fun w => (1 - t w) * R l + t w * R b
  have hWeight (w : ℝ) (hw : w ∈ Icc 0 W) : t w ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hg.monotoneOn hZero hw hw.1)) hGap.le,
      (div_le_one hGap).mpr (sub_le_sub_right (hg.monotoneOn hw hEnd hw.2) _)⟩
  have hImage (w : ℝ) (hw : w ∈ Icc 0 W) : target w ∈ R '' Icc l b := by
    obtain ⟨ht₀, ht₁⟩ := hWeight w hw
    apply intermediate_value_Icc hlb.le hR
    exact ⟨by dsimp only [target]; nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr hInc)],
      by dsimp only [target]; nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hInc)]⟩
  let H := fun w => if w = 0 then l else if w = W then b else invFunOn R (Icc l b) (target w)
  refine ⟨H, ite_eq_left rfl, by simp [H, hW.ne'], ?_⟩
  intro w hw
  rcases eq_or_ne w 0 with rfl | hw₀
  · simpa [H] using And.intro (show l ∈ Icc l b from ⟨le_rfl, hlb.le⟩) hLeft
  rcases eq_or_ne w W with rfl | hwW
  · simpa [H, hW.ne'] using And.intro (show b ∈ Icc l b from ⟨hlb.le, le_rfl⟩) hRight
  have hValue : (1 - t w) * g 0 + t w * g W = g w := by
    calc
      _ = g 0 + t w * (g W - g 0) := by ring
      _ = g w := by dsimp only [t]; rw [div_mul_cancel₀ _ hGap.ne']; ring
  obtain ⟨ht₀, ht₁⟩ := hWeight w hw
  rw [show H w = invFunOn R (Icc l b) (target w) by simp [H, hw₀, hwW]]
  refine ⟨invFunOn_mem (hImage w hw), ?_⟩
  rw [invFunOn_eq (hImage w hw), ← hValue]
  calc
    _ = |(1 - t w) * (R l - g 0) + t w * (R b - g W)| := by
      dsimp only [target]
      congr 1
      ring
    _ ≤ (1 - t w) * |R l - g 0| + t w * |R b - g W| := by
      simpa only [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht₁), abs_of_nonneg ht₀] using
        abs_add_le ((1 - t w) * (R l - g 0)) (t w * (R b - g W))
    _ ≤ (1 - t w) * M + t w * M := by gcongr
    _ = M := by ring

/-- The chart used by the covering interfaces can be chosen by interpolating
in area radius. The error throughout the exterior interval is bounded by the
two endpoint errors, and the endpoints retain their original labels. -/
theorem COV_ROOT_negative_exterior_rechart
    {n : ℕ} {Λ κ CE CI uIn₀ V₀ u₁ εStar Cd η : ℝ}
    (huIn₀ : -1 < uIn₀) (hV₀ : 0 < V₀) (hu₁ : u₁ ∈ Ioo uIn₀ 0)
    {Ωbg rbg φbg : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg)
    (hStarSmall : εStar ≤ min 1 (eps1 u₁))
    (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ) :
    let q := b0c n ^ 2
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    let W := min (κ₁ * V₀ / 2) V₀
    let T := bnTildeV n u₁ V₀ Ωbg rbg
    let cut := fun ε w => invFunOn (T ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε W)
    let D := fun ε => kM u₁ (uEps ε) (X ε)
    let M := fun ε => Cd * ε * |u₁|^(q + 2 - 2 * η)
    (∀ ε ∈ Ioo 0 εStar,
      u₁ < uEps ε ∧ uEps ε < K ε 0 ∧ K ε 0 < X ε ∧
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
      (∀ v ∈ Icc u₁ (X ε), 0 < partialV (D ε) (r ε) (u₁, v))) →
    (∀ ε ∈ Ioo 0 εStar,
      |r ε (u₁, K ε 0) - rbg (u₁, 0)| ≤ M ε ∧ |r ε (u₁, X ε) - rbg (u₁, W)| ≤ M ε) →
    ∃ K' : ℝ → ℝ → ℝ,
      (∀ ε, K' ε 0 = K ε 0) ∧ (∀ ε, K' ε (cut ε W) = X ε) ∧
      (∀ ε ∈ Ioo 0 εStar, ∀ w ∈ Icc 0 W,
        |r ε (u₁, K' ε (cut ε w)) - rbg (u₁, w)| ≤ M ε) := by
  classical
  intro q κ₁ W T cut X D M hCone hEndpoints
  have hChart (ε : ℝ) (hε : ε ∈ Ioo 0 εStar) :=
    COV_ROOT_renormalized_chart huIn₀ hV₀ hu₁ hBg ⟨hε.1, hε.2.le.trans hStarSmall⟩
  have hExists (ε : ℝ) (hε : ε ∈ Ioo 0 εStar) :
      ∃ H : ℝ → ℝ, H 0 = K ε 0 ∧ H W = X ε ∧
        ∀ w ∈ Icc 0 W, H w ∈ Icc (K ε 0) (X ε) ∧
          |r ε (u₁, H w) - rbg (u₁, w)| ≤ M ε := by
    have hW : 0 < W := (hChart ε hε).1
    have hg := background_radius_strictMonoOn hu₁ (show W ≤ V₀ from min_le_right _ _) hBg
    obtain ⟨ha, hCenter, hEnd, hSol, hPos⟩ := hCone ε hε
    have hLine (v : ℝ) (hv : v ∈ Icc (K ε 0) (X ε)) : (u₁, v) ∈ D ε :=
      ⟨le_rfl, ha.le, (ha.trans hCenter).le.trans hv.1, hv.2⟩
    have hReg := hSol.2.2.2.1
    have hR := hReg.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hLine
    have hMono := monotone_radius_slice hLine (hReg.differentiableOn (by norm_num))
      (fun v hv => hPos v ⟨(ha.trans hCenter).le.trans hv.1, hv.2⟩)
    have hInc := (hMono ⟨le_rfl, hEnd.le⟩ ⟨hEnd.le, le_rfl⟩ hEnd).le
    exact radius_interpolate hW hEnd hg hR hInc (hEndpoints ε hε).1 (hEndpoints ε hε).2
  choose H hLeft hRight hBound using hExists
  let K' := fun ε V => if hε : ε ∈ Ioo 0 εStar then H ε hε (T ε V) else K ε V
  have hChartEq (ε : ℝ) (hε : ε ∈ Ioo 0 εStar) (w : ℝ) (hw : w ∈ Icc 0 W) :
      T ε (cut ε w) = w := ((hChart ε hε).2.2.2 w hw).2
  refine ⟨K', ?_, ?_, ?_⟩
  · intro ε
    by_cases hε : ε ∈ Ioo 0 εStar
    · rw [show K' ε 0 = H ε hε (T ε 0) from dite_eq_left hε]
      have hZero : T ε 0 = 0 := by simp [T, bnTildeV]
      rw [hZero, hLeft ε hε]
    · exact dite_eq_right hε
  · intro ε
    by_cases hε : ε ∈ Ioo 0 εStar
    · rw [show K' ε (cut ε W) = H ε hε (T ε (cut ε W)) from dite_eq_left hε,
        hChartEq ε hε W ⟨(hChart ε hε).1.le, le_rfl⟩]
      exact hRight ε hε
    · exact dite_eq_right hε
  · intro ε hε w hw
    rw [show K' ε (cut ε w) = H ε hε (T ε (cut ε w)) from dite_eq_left hε, hChartEq ε hε w hw]
    exact (hBound ε hε w hw).2

/-- A longer backward cone supplies the covering cut as soon as its radius
at the top label is below the background seam radius and its outer radius
reaches the background outer radius. The chosen labels match in radius
exactly, and truncating the cone preserves the datum on the root interval. -/
theorem COV_ROOT_negative_cut_of_radius_brackets
    {n : ℕ} {Λ κ CE CI uIn₀ V₀ u₁ ε b : ℝ}
    (huIn₀ : -1 < uIn₀) (hV₀ : 0 < V₀) (hu₁ : u₁ ∈ Ioo uIn₀ 0)
    {Ωbg rbg φbg : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg)
    (hε : ε ∈ Ioc 0 (min 1 (eps1 u₁)))
    {Ω r φ : ℝ × ℝ → ℝ} (hu : u₁ < uEps ε) (ht : uEps ε < b)
    (hSol : IsDoubleNullSolution 3 Λ (kM u₁ (uEps ε) b) Ω r φ)
    (hCenter : r (u₁, u₁) = 0)
    (hSlope : ∀ v ∈ Icc u₁ b, 0 < partialV (kM u₁ (uEps ε) b) r (u₁, v)) :
    let W := min ((min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))) * V₀ / 2) V₀
    let T := bnTildeV n u₁ V₀ Ωbg rbg ε
    let cut := invFunOn T (Icc 0 V₀)
    r (u₁, uEps ε) < rbg (u₁, 0) →
    rbg (u₁, W) ≤ r (u₁, b) →
    ∃ K : ℝ → ℝ,
      let X := K (cut W)
      let D := kM u₁ (uEps ε) X
      uEps ε < K 0 ∧ K 0 < X ∧ X ≤ b ∧
      IsDoubleNullSolution 3 Λ D Ω r φ ∧
      (∀ v ∈ Icc u₁ X, 0 < partialV D r (u₁, v)) ∧
      (∀ w ∈ Icc 0 W, r (u₁, K (cut w)) = rbg (u₁, w)) ∧
      EqOn (coneDatum u₁ u₁ X r φ) (coneDatum u₁ u₁ b r φ)
        (Icc 0 (rbg (u₁, W / 2))) := by
  intro W T cut hInner hOuter
  obtain ⟨hW, _, hCutZero, hChart⟩ := COV_ROOT_renormalized_chart huIn₀ hV₀ hu₁ hBg hε
  change 0 < W at hW
  let R := fun v => r (u₁, v)
  let g := fun w => rbg (u₁, w)
  let D₀ := kM u₁ (uEps ε) b
  have hLine (v : ℝ) (hv : v ∈ Icc u₁ b) : (u₁, v) ∈ D₀ := ⟨le_rfl, hu.le, hv⟩
  have hDiff := hSol.2.2.2.1.differentiableOn (by norm_num)
  have hR := monotone_radius_slice hLine hDiff hSlope
  have hCont := hSol.2.2.2.1.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) hLine
  have hg := background_radius_strictMonoOn hu₁ (show W ≤ V₀ from min_le_right _ _) hBg
  have hZero : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl, hW.le⟩
  have hEnd : W ∈ Icc 0 W := ⟨hW.le, le_rfl⟩
  have hImage (w : ℝ) (hw : w ∈ Icc 0 W) : g w ∈ R '' Icc u₁ b := by
    apply intermediate_value_Icc (hu.trans ht).le hCont
    exact ⟨(hR.monotoneOn ⟨le_rfl, (hu.trans ht).le⟩ ⟨hu.le, ht.le⟩ hu.le).trans
      (hInner.le.trans (hg.monotoneOn hZero hw hw.1)),
      (hg.monotoneOn hw hEnd hw.2).trans hOuter⟩
  let K := fun V => invFunOn R (Icc u₁ b) (g (T V))
  have hLabel (w : ℝ) (hw : w ∈ Icc 0 W) :
      K (cut w) ∈ Icc u₁ b ∧ R (K (cut w)) = g w := by
    have htEq : T (cut w) = w := (hChart w hw).2
    simpa only [K, htEq] using And.intro (invFunOn_mem (hImage w hw))
      (invFunOn_eq (hImage w hw))
  have hSeam := hLabel 0 hZero
  change cut 0 = 0 at hCutZero
  rw [hCutZero] at hSeam
  obtain ⟨hX, hRadius⟩ := hLabel W hEnd
  have hFirst : uEps ε < K 0 := by
    apply lt_of_not_ge
    intro hle
    exact (hInner.trans_le (le_of_eq hSeam.2.symm)).not_ge
      (hR.monotoneOn hSeam.1 ⟨hu.le, ht.le⟩ hle)
  have hLast : K 0 < K (cut W) := by
    apply lt_of_not_ge
    intro hle
    exact ((hSeam.2.trans_lt (hg hZero hEnd hW)).trans_eq hRadius.symm).not_ge
      (hR.monotoneOn hX hSeam.1 hle)
  let D := kM u₁ (uEps ε) (K (cut W))
  have hSub : D ⊆ D₀ := fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hX.2⟩
  have hUnique : UniqueDiffOn ℝ D := LocRi191.gtContU_uniqueDiff_kM hu (hFirst.trans hLast)
  refine ⟨K, hFirst, hLast, hX.2, Model2.isDoubleNullSolution_mono hSol hSub hUnique,
    ?_, fun w hw => (hLabel w hw).2, ?_⟩
  · intro v hv
    have hp : (u₁, v) ∈ D := ⟨le_rfl, hu.le, hv⟩
    rw [Model2.partialV_subset hSub hUnique hp (hDiff _ (hSub hp))]
    exact hSlope v ⟨hv.1, hv.2.trans hX.2⟩
  · intro ρ hρ
    have hSmall : ρ ∈ R '' Icc u₁ (K (cut W)) := by
      apply intermediate_value_Icc hX.1
        (show ContinuousOn R (Icc u₁ (K (cut W))) from hCont.mono (Icc_subset_Icc le_rfl hX.2))
      have hRZero : R u₁ = 0 := hCenter
      exact ⟨hRZero ▸ hρ.1, hρ.2.trans
        ((hg.monotoneOn ⟨by positivity, by linarith⟩ hEnd (by linarith)).trans_eq hRadius.symm)⟩
    have hBig : ρ ∈ R '' Icc u₁ b :=
      image_mono (Icc_subset_Icc le_rfl hX.2) hSmall
    have hSame : invFunOn R (Icc u₁ (K (cut W))) ρ = invFunOn R (Icc u₁ b) ρ :=
      hR.injOn (Icc_subset_Icc le_rfl hX.2 (invFunOn_mem hSmall)) (invFunOn_mem hBig)
        ((invFunOn_eq hSmall).trans (invFunOn_eq hBig).symm)
    exact congrArg (fun v => φ (u₁, v)) hSame

end CriticalCollapse.Cond
