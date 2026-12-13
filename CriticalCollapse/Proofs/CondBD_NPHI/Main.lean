module

public import CriticalCollapse.Proofs.Skel.BD_NPHI
public import CriticalCollapse.Proofs.Skel.RIIE1_BD
public import CriticalCollapse.Proofs.Abel2.BdMon
public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.BdSmall2.BdSmall
public import CriticalCollapse.Proofs.BdFam.NphiCalculus
public import CriticalCollapse.Proofs.BdFam.SourceRegularity

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Gt36 BdFam

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- Extend the paired seam estimate to the closed second strip by bounding both
outgoing variations. The audited target supplies the instantiated seam row, and
the export retains the global RIIE1-BD parameter for instantiation. -/
theorem BD_NPHI_of_skel (h_RIIE1_BD : Skel.RIIE1_BD) : Skel.BD_NPHI := by
  clear h_RIIE1_BD
  intro n hn Λ _hΛ η hη KV hKV κ₂ hκ₂ C₄ _hC₄ B hB Cr hCr c α C₁₀ C₁₁ C₁₂ E
    ε hε uIn huIn V₀ _hV₀ Ωb rb φb DB Dv φ I vε Vε χ Wε hsol
    D₁ D₂ Ω₂ φ₁ r₂ φ₂ hsol₂ hχ SB S₂ hSB hS₂ hWidth hBackground hStrip hSeam
    u hu V hV
  have hεpos : 0 < ε := hε.1
  have hε16 : ε ≤ (1 / 16 : ℝ) := hε.2.trans (min_le_left _ _)
  have hcut : ε ≤ BdSmall2.epsBarSup (1 / (n : ℝ)) C₁₂ :=
    hε.2.trans (min_le_right _ _)
  have ht := uEps_neg hεpos
  have huNeg : u < 0 := hu.2.trans_lt ht
  have huAbs : 0 < |u| := abs_pos.mpr huNeg.ne
  have huAbsLe : |u| ≤ 1 := by
    rw [abs_of_neg huNeg]
    linarith only [huIn.1, hu.1]
  have htLe : |uEps ε| ≤ |u| := by
    rw [abs_of_neg ht, abs_of_neg huNeg]
    exact neg_le_neg hu.2
  have hw : χ V ∈ Icc Wε 0 := hχ hV
  have hBgMem (z : ℝ) (hz : z ∈ Icc Vε V) : (u, z) ∈ SB :=
    ⟨hu, hz.1, hz.2.trans hV.2⟩
  have hStripMem (z : ℝ) (hz : z ∈ Icc Wε (χ V)) : (u, z) ∈ S₂ :=
    ⟨hu, hz.1, hz.2.trans hw.2⟩
  have hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  have hα : α = c ^ 2 * (c ^ 2 + 1) := rfl
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hCr0 : 0 < Cr := zero_lt_one.trans_le hCr
  have hBsqCr : B ≤ B ^ 2 * Cr := by
    calc
      B ≤ B ^ 2 := by nlinarith
      _ ≤ B ^ 2 * Cr := le_mul_of_one_le_right (sq_nonneg B) hCr
  have hBC₁₀ : B ≤ C₁₀ := by dsimp [C₁₀]; linarith only [hBsqCr]
  have hC₁₀ : 0 ≤ C₁₀ := hB0.trans hBC₁₀
  have hC₁₁ : 1 ≤ C₁₁ := by
    have hC : 1 ≤ 2 * C₁₀ := by linarith only [hB, hBC₁₀]
    have hκ : 1 ≤ 1 + κ₂ := le_add_of_nonneg_right hκ₂
    exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hκ)
  have hPow : 2 * (n : ℝ) - 1 = ((2 * n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    norm_cast
  have hPerturbedSlope (z : ℝ) (hz : z ∈ Icc Wε (χ V)) :
      |partialV D₂ (partialU D₂ φ₂) (u, z)| ≤ C₁₀ *
        (|u| ^ (c ^ 2) + |z| ^ (n - 1) * |u| ^ (-3 / 2 : ℝ) +
          |z| ^ (2 * n - 1) * |u| ^ (-2 : ℝ)) := by
    obtain ⟨hr, _, hru, hφu, hrvPos, hrv, hφv⟩ := hStrip (u, z) (hStripMem z hz)
    obtain ⟨hp, hi⟩ := hS₂ (hStripMem z hz)
    have hrPos : 0 < r₂ (u, z) := (div_pos huAbs hCr0).trans_le hr
    rw [hPow, Real.rpow_natCast] at hrv
    have hslope := nphi_wave_bound (n := n) huAbs (abs_nonneg z) hB0 hCr0 hr hru
      (by rwa [abs_of_pos hrvPos]) hφu (by simpa only [neg_div] using hφv)
      (BdBondi.bdBondi_nullPhi_w hsol₂ hp hi hrPos.ne')
    refine hslope.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp [C₁₀]
    linarith
  have hBackgroundSlope (z : ℝ) (hz : z ∈ Icc Vε V) :
      |partialV DB (partialU DB φb) (u, z)| ≤ C₁₀ *
        (|u| ^ (c ^ 2) + |z| ^ (n - 1) * |u| ^ (-3 / 2 : ℝ) +
          |z| ^ (2 * n - 1) * |u| ^ (-2 : ℝ)) := by
    have hBase : |partialV DB (partialU DB φb) (u, z)| ≤
        B * (|u| ^ (c ^ 2) + |z| ^ (n - 1) * |u| ^ (-3 / 2 : ℝ)) := by
      simpa only [neg_div] using hBackground (u, z) (hBgMem z hz)
    have hExtra : 0 ≤ |z| ^ (2 * n - 1) * |u| ^ (-2 : ℝ) := by positivity
    exact hBase.trans (mul_le_mul hBC₁₀ (le_add_of_nonneg_right hExtra) (by positivity) hC₁₀)
  have hn₁ : 1 ≤ n := by omega
  have hPerturbedIntegral :=
    weighted_slope_integral hn₁ hw.1 hw.2 huAbs hC₁₀ hPerturbedSlope
  have hBackgroundIntegral :=
    weighted_slope_integral hn₁ hV.1 hV.2 huAbs hC₁₀ hBackgroundSlope
  obtain ⟨hWidth₁, hWidth₂, hWidth₃, hWidth₄⟩ := hWidth
  have hVariations := weighted_variations_combine hn₁ (abs_nonneg Vε) (abs_nonneg Wε)
    hκ₂ huAbs hC₁₀ hWidth₄ hPerturbedIntegral hBackgroundIntegral
  have hAbsorb := nphi_variation_absorb hn huAbs huAbsLe htLe hKV hC₁₁ hεpos hη
    hWidth₁ (by simpa only [hc] using hWidth₂) (by simpa only [hc] using hWidth₃) hcut
  rw [hc] at hVariations
  have hVariationsBound := hVariations.trans hAbsorb
  have hBgRegular : ContDiffOn ℝ 1 (partialU DB φb) DB :=
    (Calc.contDiffOn_partialU hsol.2.1 hsol.2.2.2.2.1).of_le (by norm_num)
  have hPerturbedRegular : ContDiffOn ℝ 1 (partialU D₂ φ₂) D₂ :=
    Calc.contDiffOn_partialU hsol₂.2.1 hsol₂.2.2.2.2.1
  have hScale : |1 - ε| ≤ 1 := abs_le.mpr ⟨by linarith only [hε16], by linarith only [hεpos]⟩
  have hDifference := bdDec_of_inputs hw.1 hV.1 hScale
    (Source.chart_slice_REG hw.1 hsol₂.2.1 (fun z hz => (hS₂ (hStripMem z hz)).1)
      hPerturbedRegular)
    (Source.chart_slice_REG hV.1 hsol.2.1 (fun z hz => (hSB (hBgMem z hz)).1)
      hBgRegular)
  obtain ⟨hBgSeam, hPerturbedSeam, hSeamBound⟩ := hSeam u hu
  rw [← hBgSeam, ← hPerturbedSeam] at hSeamBound
  rw [hα, hc] at hSeamBound ⊢
  linarith only [hDifference, hSeamBound, hVariationsBound]

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.BD_NPHI_of_skel
