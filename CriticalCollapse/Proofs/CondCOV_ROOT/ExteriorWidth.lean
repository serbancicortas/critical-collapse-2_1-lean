module

public import CriticalCollapse.Proofs.CondCOV_ROOT.BackgroundCoefficient
public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
import CriticalCollapse.Proofs.CovRootB.IntegralCoordinate

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 BnChainA Elem FrontierBP

set_option autoImplicit false

theorem COV_ROOT_exterior_slope_restrict
    {n : ℕ} {Λ κ CE CI uIn₀ V₀ u₁ : ℝ} (hV₀ : 0 < V₀) (hu₁ : uIn₀ ≤ u₁)
    {Ωbg rbg φbg : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg)
    {p : ℝ × ℝ} (hp : p ∈ regionExt u₁ V₀) :
    partialV (regionExt u₁ V₀) rbg p = partialV (regionExt uIn₀ V₀) rbg p := by
  have hSub : regionExt u₁ V₀ ⊆ regionExt uIn₀ V₀ :=
    fun _ hx => ⟨hu₁.trans hx.1, hx.2⟩
  have hExtSub : regionExt uIn₀ V₀ ⊆ b0P n uIn₀ V₀ := fun _ hx =>
    ⟨hx.1, hx.2.1, (b0Vchart_neg (n := n) hx.2.1).le.trans hx.2.2.1, hx.2.2.2⟩
  have hDiff := (hBg.1.1.2.2.2.1.mono hExtSub).differentiableOn (by norm_num) p (hSub hp)
  exact Model2.partialV_subset hSub (CovRootA.uniqueDiffOn_regionExt hV₀) hp hDiff

/-- The outgoing integral coordinate on the selected cone attains the D6 width.
Its inverse maps the entire closed exterior interval to the physical labels. -/
theorem COV_ROOT_renormalized_chart
    {n : ℕ} {Λ κ CE CI uIn₀ V₀ u₁ ε : ℝ}
    (huIn₀ : -1 < uIn₀) (hV₀ : 0 < V₀) (hu₁ : u₁ ∈ Ioo uIn₀ 0)
    {Ωbg rbg φbg : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg)
    (hε : ε ∈ Ioc 0 (min 1 (eps1 u₁))) :
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
    let VSharp := min (κ₁ * V₀ / 2) V₀
    let T := bnTildeV n u₁ V₀ Ωbg rbg ε
    0 < VSharp ∧ 2 * VSharp ≤ T V₀ ∧
      invFunOn T (Icc 0 V₀) 0 = 0 ∧
      ∀ w ∈ Icc 0 VSharp,
        invFunOn T (Icc 0 V₀) w ∈ Icc 0 V₀ ∧ T (invFunOn T (Icc 0 V₀) w) = w := by
  intro κ₁ VSharp T
  have hCE : 0 < CE := hBg.2.2.2.2.2.2.1
  have hp₀ : (u₁, (0 : ℝ)) ∈ regionExt uIn₀ V₀ := ⟨hu₁.1.le, hu₁.2, le_rfl, hV₀.le⟩
  have hκ : 0 < κ := by
    have h := (hBg.2.2.1 _ hp₀).2
    exact (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mp
      (pos_of_mul_pos_left h (by positivity))
  have hκ₁ : 0 < κ₁ := by dsimp [κ₁]; positivity
  have hSharp : 0 < VSharp := by dsimp [VSharp]; positivity
  have hε₁ := hε.2.trans (min_le_left _ _)
  have ht : uEps ε ∈ Ico u₁ 0 :=
    CovRootB.covKappa_closedCone hu₁.2 (huIn₀.trans hu₁.1) hε.1
      (hε.2.trans (min_le_right _ _))
  have hExtSub : regionExt u₁ V₀ ⊆ b0P n uIn₀ V₀ := fun _ hx =>
    ⟨hu₁.1.le.trans hx.1, hx.2.1, (b0Vchart_neg (n := n) hx.2.1).le.trans hx.2.2.1, hx.2.2.2⟩
  have hMem (V : ℝ) (hV : V ∈ Icc 0 V₀) : (uEps ε, V) ∈ regionExt u₁ V₀ :=
    ⟨ht.1, ht.2, hV⟩
  have hOld (V : ℝ) (hV : V ∈ Icc 0 V₀) : (uEps ε, V) ∈ regionExt uIn₀ V₀ :=
    ⟨hu₁.1.le.trans ht.1, ht.2, hV⟩
  have hDer := bn10i_coordinate_derivative (n := n) hV₀ ht (hBg.1.1.2.2.1.mono hExtSub)
    (hBg.1.1.2.2.2.1.mono hExtSub)
    (fun V hV => hBg.1.1.2.2.2.2.2.1 _ (hExtSub (hMem V hV)))
    (fun V hV => by
      rw [COV_ROOT_exterior_slope_restrict hV₀ hu₁.1.le hBg (hMem V hV)]
      exact (hBg.2.2.1 _ (hOld V hV)).2.trans_le (hBg.2.2.1 _ (hOld V hV)).1)
  have hLower (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      κ₁ ≤ bnTildeJacobian n u₁ V₀ Ωbg rbg ε V := by
    let U := |uEps ε|
    let q := b0c n ^ 2
    have hU : 0 < U := abs_pos.mpr ht.2.ne
    obtain ⟨_, _, _, _, _, _, _, _, _, hRadiusRow, _, _, hLapseLo, hLapseHi, _⟩ :=
      hBg.2.2.2.2.2.2.2.2 _ (hOld V hV)
    have hRupper : partialV (regionExt uIn₀ V₀) rbg (uEps ε, V) ≤ CE * U^(q + 2) := by
      apply (le_abs_self _).trans
      simpa only [U, q, Function.iterate_one, Nat.cast_one, one_mul, add_assoc, one_add_one_eq_two]
        using hRadiusRow 1 (by norm_num)
    have hBase :=
      (bn10i_base_comparison hU hκ hCE hLapseLo hLapseHi (hBg.2.2.1 _ (hOld V hV)).1 hRupper).1
    have hA : 0 < κ / (2 * CE) := by positivity
    have hFactor : 0 ≤ ε * (2 - ε) := mul_nonneg hε.1.le (by linarith)
    have hPow := Real.rpow_le_rpow (by positivity : 0 ≤ (κ / (2 * CE)) * U^(q + 2)) hBase hFactor
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hU.le _),
      ← Real.rpow_mul hU.le, bn10i_cutoff_power hε.1 q] at hPow
    have hNum := (CovRootB.covKappa_powerBounds (CE := CE) hA hε.1 hε₁
      (show 0 ≤ q + 2 by dsimp [q]; positivity) le_rfl
      (show κ / (2 * CE) ≤ 2 * κ * CE by
        have hCE₁ := COV_ROOT_background_exterior_constant (hu₁.1.trans hu₁.2) hV₀ hBg
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hCE₁),
          mul_nonneg (mul_nonneg hκ.le hCE.le) (sub_nonneg.mpr hCE₁)])).1
    unfold bnTildeJacobian
    rw [COV_ROOT_exterior_slope_restrict hV₀ hu₁.1.le hBg (hMem V hV)]
    exact hNum.trans hPow
  have hCont : ContinuousOn T (Icc 0 V₀) := fun V hV =>
    (hDer V hV).1.continuousWithinAt
  have hDerivative (V : ℝ) (hV : V ∈ Ioo 0 V₀) :
      HasDerivAt T (bnTildeJacobian n u₁ V₀ Ωbg rbg ε V) V :=
    (hDer V ⟨hV.1.le, hV.2.le⟩).1.hasDerivAt (Icc_mem_nhds hV.1 hV.2)
  have hT₀ : T 0 = 0 := by simp [T, bnTildeV]
  obtain ⟨V, hV, hMean⟩ := exists_deriv_eq_slope T hV₀ hCont
    (fun x hx => (hDerivative x hx).differentiableAt.differentiableWithinAt)
  rw [(hDerivative V hV).deriv, hT₀, sub_zero, sub_zero] at hMean
  have hWidth : κ₁ * V₀ ≤ T V₀ := by
    apply (le_div_iff₀ hV₀).mp
    rw [← hMean]
    exact hLower V ⟨hV.1.le, hV.2.le⟩
  have hSharp_le : VSharp ≤ κ₁ * V₀ / 2 := min_le_left _ _
  have hMono : StrictMonoOn T (Icc 0 V₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 V₀) hCont
    intro x hx
    rw [interior_Icc] at hx
    rw [(hDerivative x hx).deriv]
    exact hκ₁.trans_le (hLower x ⟨hx.1.le, hx.2.le⟩)
  have hLive : 2 * VSharp ≤ T V₀ := by linarith
  refine ⟨hSharp, hLive, ?_, ?_⟩
  · have hInv := hMono.injOn.leftInvOn_invFunOn
      (show (0 : ℝ) ∈ Icc 0 V₀ from ⟨le_rfl, hV₀.le⟩)
    simpa only [hT₀] using hInv
  · intro w hw
    have hw' : w ∈ Icc (T 0) (T V₀) := ⟨hT₀.symm ▸ hw.1, by linarith [hw.2]⟩
    have hImage := intermediate_value_Icc hV₀.le hCont hw'
    exact ⟨invFunOn_mem hImage, invFunOn_eq hImage⟩

/-- The outgoing integral coordinate attains the D6 width and is normalized
at the exterior seam. -/
theorem COV_ROOT_renormalized_width
    {n : ℕ} {Λ κ CE CI uIn₀ V₀ u₁ ε : ℝ}
    (huIn₀ : -1 < uIn₀) (hV₀ : 0 < V₀) (hu₁ : u₁ ∈ Ioo uIn₀ 0)
    {Ωbg rbg φbg : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg)
    (hε : ε ∈ Ioc 0 (min 1 (eps1 u₁))) :
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
    let VSharp := min (κ₁ * V₀ / 2) V₀
    let T := bnTildeV n u₁ V₀ Ωbg rbg ε
    0 < VSharp ∧ 2 * VSharp ≤ T V₀ ∧ invFunOn T (Icc 0 V₀) 0 = 0 := by
  obtain ⟨hSharp, hLive, hZero, _⟩ := COV_ROOT_renormalized_chart huIn₀ hV₀ hu₁ hBg hε
  exact ⟨hSharp, hLive, hZero⟩

end CriticalCollapse.Cond
