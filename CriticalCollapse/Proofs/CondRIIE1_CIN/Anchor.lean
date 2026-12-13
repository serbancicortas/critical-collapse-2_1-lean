module

public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.MiscBGB.CurveInclusion
public import CriticalCollapse.Proofs.Riabc272.GlobalRadius
public import CriticalCollapse.Proofs.LocRi191.RegionPast
public import CriticalCollapse.Proofs.Trans.H4Commuted

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData MiscBGB Ri211 Riabc272 LocRi191 GarfExact

set_option autoImplicit false

/-- A uniform radius bound for the curve anchor of any background in the
CIN interface. The enlarged Region I contains the epsilon matching curve. -/
theorem cin_background_anchor_radius (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, E ≤ 1 / 16 ∧
      ∀ u ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n u V₀) Ωb rb φb →
      HasCenterData (b0D u) (phiCenterLog (b0c n)) (paperLapse n Ωb)
        (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo 0 E, u ≤ uEps ε →
        rb (u, b0Vchart n (vCurveEps (b0c n) Λ ε u)) ≤ |u| := by
  let c := b0c n
  let K := (4 : ℝ) ^ (zC c - 1) * |Λ| ^ (1 / c ^ 2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  obtain ⟨hc', hc1⟩ := (b0Par_c_sq_mem n hn).1
  have hc : 3 / 4 ≤ c ^ 2 := (by norm_num : (3 : ℝ) / 4 ≤ 7 / 8).trans hc'
  obtain ⟨U, hU, _, E, hE, hE16, hCurve⟩ := bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  let U₀ := bootstrapThreshold Λ (c ^ 2) K
  have hU₀ : 0 < U₀ := riaBc_threshold_positive hΛ hc hc1 hK
  refine ⟨min U U₀, lt_min hU hU₀, E, hE, hE16, ?_⟩
  intro u hu V₀ hV₀ Ωb rb φb hsol hcenter ε hε huE
  have huAbs : |u| ≤ min U U₀ := by rw [abs_of_neg hu.2]; linarith [hu.1]
  let R := regionK (c ^ 2) K u
  have hsub : R ⊆ b0D u := by
    intro p hp
    exact ⟨hp.1, hp.2.2.1, hp.2.2.2.trans_lt
      (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have hcut : |u| ≤ bootstrapThreshold Λ (c ^ 2) K := huAbs.trans (min_le_right _ _)
  have hR : UniqueDiffOn ℝ R := riaBc_region_uniqueDiff (sq_nonneg c) hK hu.2
    (riaBc_threshold_p1 hΛ hc hc1 hK hu.2 hcut)
  have hPaper := Trans.isDoubleNullSolution_of_le
    (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hsol).1 (by decide : 2 ≤ 2) (by decide)
  have hs := Model2.isDoubleNullSolution_mono hPaper hsub hR
  have hD := hasCenterData_restrict hPaper hcenter hsub hR
  have hpos : ∀ p ∈ R, p.1 < p.2 → 0 < (rb ∘ toUV n) p := by
    intro p hp hlt
    exact lt_of_le_of_ne (hD.1 p hp).1 (fun e => hlt.ne ((hD.1 p hp).2.mp e.symm))
  have hdiag : ∀ t, (t, t) ∈ R →
      (rb ∘ toUV n) (t, t) = 0 ∧ partialV R (rb ∘ toUV n) (t, t) = 1 / 2 ∧
      paperLapse n Ωb (t, t) = 1 ∧ (φb ∘ toUV n) (t, t) = phiCenterLog c t := by
    intro t ht
    have h := hD.2 (t, t) ht rfl
    exact ⟨(hD.1 (t, t) ht).2.mpr rfl, h.1, h.2.2.2.2.1, h.2.1⟩
  have hbound := riaBc_global_radius_errors hΛ hc hc1 hK hu.2 hcut hs hpos hdiag
  let p := (u, vCurveEps c Λ ε u)
  have hp : p ∈ R := hCurve ε u u hε.1 hε.2.le (huAbs.trans (min_le_left _ _)) ⟨le_rfl, huE⟩
  have hrad : (rb ∘ toUV n) p ≤ 3 * (p.2 - p.1) / 4 := (hbound p hp).2.2.2.2.2.1
  change rb (u, b0Vchart n (vCurveEps c Λ ε u)) ≤ |u|
  rw [abs_of_neg hu.2]
  exact hrad.trans (by change 3 * (p.2 - u) / 4 ≤ -u; linarith [(hsub hp).2.2, hu.2])

end CriticalCollapse.Cond
