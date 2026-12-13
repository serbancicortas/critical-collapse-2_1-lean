module

public import CriticalCollapse.Proofs.B0ChainA.Ninth.Complete
public import CriticalCollapse.Proofs.B0ChainC.ConsequencesSource
public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.FrontierCut.BackgroundLimit
public import CriticalCollapse.Proofs.FrontierCut.Cutoffs
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace CriticalCollapse.FrontierW85

open Set Filter Topology B0 Elem FrontierBP

set_option autoImplicit false

/-- Graph node COV-GAP: the two radial gaps on a
standing background, with the absolute H7 coefficient and cone threshold
of D6-CUTOFFS. The outgoing endpoints are allowed to lie on either edge. -/
theorem covGap {n : ℕ} (hn : 4 ≤ n) {Λ κ C C_I uIn0 V0 : ℝ}
    (hκ : 0 < κ) {Ω r φ : ℝ × ℝ → ℝ}
    (hBg : IsB0Background n Λ κ C C_I uIn0 V0 Ω r φ) :
    let CE := max C (C * (κ / 2))
    let Uκ := min (1 / 2) ((κ / (4 * CE)) ^ (1 / (2 - b0alpha n)))
    |uIn0| ≤ Uκ →
    ∀ V' V'' : ℝ, 0 ≤ V' → V' < V'' → V'' ≤ V0 → ∀ u ∈ Ico uIn0 0,
      κ / 4 * (V'' - V') * |u| ^ (b0c n ^ 2 + 2) ≤ r (u, V'') - r (u, V') ∧
      r (u, V'') - r (u, V') ≤ κ * (V'' - V') * |u| ^ (b0c n ^ 2 + 2) := by
  intro CE Uκ hSmall V' V'' hV' hVV hV'' u hu
  have hExt : regionExt uIn0 V0 ⊆ b0P n uIn0 V0 := fun p hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hr : ContDiffOn ℝ 4 r (regionExt uIn0 V0) := hBg.1.1.2.2.2.1.mono hExt
  have hPath : MapsTo (fun V : ℝ => (u, V)) (Icc V' V'') (regionExt uIn0 V0) :=
    fun V hV => ⟨hu.1, hu.2, hV'.trans hV.1, hV.2.trans hV''⟩
  have hCont : ContinuousOn (fun V => r (u, V)) (Icc V' V'') :=
    hr.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hPath
  have hDeriv : ∀ V ∈ Ioo V' V'',
      HasDerivAt (fun V => r (u, V)) (partialV (regionExt uIn0 V0) r (u, V)) V := by
    intro V hV
    exact (B0.hasDerivWithinAt_vslice
      (hr.differentiableOn (by norm_num) _ (hPath (Ioo_subset_Icc_self hV)))
      (hPath.mono_left Ioo_subset_Icc_self)).hasDerivAt (isOpen_Ioo.mem_nhds hV)
  obtain ⟨V, hV, hSlope⟩ := exists_deriv_eq_slope (fun V => r (u, V)) hVV hCont
    (fun V hV => (hDeriv V hV).differentiableAt.differentiableWithinAt)
  rw [(hDeriv V hV).deriv] at hSlope
  have hGap : r (u, V'') - r (u, V') =
      partialV (regionExt uIn0 V0) r (u, V) * (V'' - V') := by
    rw [hSlope, div_mul_cancel₀ _ (sub_pos.mpr hVV).ne']
  have hp := hPath (Ioo_subset_Icc_self hV)
  obtain ⟨_, _, _, _, _, _, hC, _, hExterior⟩ := hBg
  have hCE : 0 < CE := hC.trans_le (le_max_left _ _)
  have hAbs : |u| ≤ |uIn0| := by
    rw [abs_of_neg hu.2, abs_of_neg (hu.1.trans_lt hu.2)]
    exact neg_le_neg hu.1
  have hCoeff := B0x287.b0Extpos_threshold hκ hCE (b0Par_two_sub_alpha n hn).2.1
    (abs_nonneg u) (hAbs.trans (hSmall.trans (min_le_right _ _)))
  let w : ℝ := |u| ^ (b0c n ^ 2 + 2)
  have hw : 0 ≤ w := Real.rpow_nonneg (abs_nonneg u) _
  have hLead : 0 ≤ κ / 2 * w := by positivity
  have hH7 := (hExterior (u, V) hp).2.2.2.2.2.2.2.2.1
  change |partialV (regionExt uIn0 V0) r (u, V) - κ / 2 * w| ≤
    C * (|κ / 2 * w| * |u| ^ (2 - b0alpha n)) at hH7
  rw [abs_of_nonneg hLead] at hH7
  have hErr : C * (κ / 2 * w * |u| ^ (2 - b0alpha n)) ≤ κ / 4 * w := by
    calc
      _ = (C * (κ / 2)) * (w * |u| ^ (2 - b0alpha n)) := by ring
      _ ≤ CE * (w * |u| ^ (2 - b0alpha n)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg hw (Real.rpow_nonneg (abs_nonneg u) _))
      _ = (CE * |u| ^ (2 - b0alpha n)) * w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff hw
  have hHi : partialV (regionExt uIn0 V0) r (u, V) ≤ κ * w := by
    linarith only [(abs_le.mp hH7).2, hErr, hLead]
  have hLo : κ / 4 * w ≤ partialV (regionExt uIn0 V0) r (u, V) := by
    linarith only [(abs_le.mp hH7).1, hErr]
  rw [hGap]
  constructor
  · simpa only [w, mul_right_comm (κ / 4)] using
      mul_le_mul_of_nonneg_right hLo (sub_nonneg.mpr hVV.le)
  · simpa only [w, mul_right_comm κ] using
      mul_le_mul_of_nonneg_right hHi (sub_nonneg.mpr hVV.le)

/-- Graph node COV-IVT: once the exterior cutoff and
initial radius are fixed on the background, every smaller positive radius
is attained at a cone strictly between the original cone and zero. -/
theorem covIvt {n : ℕ} {Λ κ C C_I uIn0 V0 : ℝ} (hκ : 0 < κ)
    (huIn0 : uIn0 < 0) (hV0 : 0 < V0) {Ω r φ : ℝ × ℝ → ℝ}
    (hBg : IsB0Background n Λ κ C C_I uIn0 V0 Ω r φ) :
    let CE := max C (C * (κ / 2))
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
    let Vsharp := min (κ₁ * V0 / 2) V0
    let Vflat := Vsharp / 2
    let r₀ := r (uIn0, Vflat)
    ∀ rIn ∈ Ioo 0 r₀, ∃ u₁ ∈ Ioo uIn0 0, r (u₁, Vflat) = rIn := by
  intro CE κ₁ Vsharp Vflat r₀ rIn hrIn
  obtain ⟨hSol, _, _, hPos, _, _, hC, _, hExterior⟩ := hBg
  have hCE : 0 < CE := hC.trans_le (le_max_left _ _)
  obtain ⟨V₆, T, Vf, _, _, _, _, hV₆, hT, _, hVf, hVfMem, _, _, _⟩ :=
    P66ExtA.exteriorLiveCutoff_backgroundData (n := n) (κ := κ) (CE := CE)
      huIn0 hV0 hκ hCE (fun p hp => (hPos.2 p hp).2.1.trans (hPos.2 p hp).1)
  have hVflat : Vflat ∈ Ioo 0 V0 := by
    rw [hV₆] at hT
    rw [hVf, hT] at hVfMem
    exact hVfMem
  have hCont := (B0ChainC.covBgCont_of_inputs hVflat hSol).continuousOn
  have hCollapse := (FrontierCut.covBgLim n huIn0 hVflat r
    (fun p hp => ⟨(hPos.2 p hp).1, (hPos.2 p hp).2.1⟩)
    (fun p hp => (hExterior p hp).2.2.2.2.2.2.1)).2
  have hNear : ∀ᶠ u in 𝓝[<] (0 : ℝ), u ∈ Ioo uIn0 0 := Ioo_mem_nhdsLT huIn0
  obtain ⟨u', hu', hru'⟩ :=
    (hNear.and (hCollapse.eventually (eventually_lt_nhds hrIn.1))).exists
  obtain ⟨u₁, hu₁, heq⟩ := intermediate_value_Icc' hu'.1.le
    (hCont.mono (fun _ hx => ⟨hx.1, hx.2.trans_lt hu'.2⟩))
    (show rIn ∈ Icc (r (u', Vflat)) (r (uIn0, Vflat)) from ⟨hru'.le, hrIn.2.le⟩)
  refine ⟨u₁, ⟨lt_of_le_of_ne hu₁.1 ?_, hu₁.2.trans_lt hu'.2⟩, heq⟩
  intro he
  subst u₁
  exact hrIn.2.ne heq.symm

end CriticalCollapse.FrontierW85
