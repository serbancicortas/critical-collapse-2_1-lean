module

public import CriticalCollapse.Proofs.Skel.BD_GBAR
public import CriticalCollapse.Proofs.Skel.RIIE1_BD
public import CriticalCollapse.Proofs.BdFam.LowRegularity
public import CriticalCollapse.Proofs.Prio10.WholeDifferenceCalculus

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Gt36 NCData Rrx294

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- Transport the incoming gamma-bar comparison along the two closed chart slices.
The audited target already includes the seam comparison supplied by RIIE1-BD in the graph. -/
theorem BD_GBAR_of_skel (h_RIIE1_BD : Skel.RIIE1_BD) : Skel.BD_GBAR := by
  unfold Skel.BD_GBAR
  intro n hn Λ _hΛ η hη KV hKV κ₂ hκ₂ C₄ _hC₄ B hB Cr hCr c C₉ E
    ε hε uIn huIn V₀ _hV₀ Ωb rb φb DB Dv r I vε Vε χ Wε hBg
    D₁ D₂ Ω₂ r₁ r₂ φ₂ hSol hχ SB S₂ hSB hS₂ hWidth hWidth₂ hBgRows hRows hSeam
    u hu V hV
  have hεpos : 0 < ε := hε.1
  have ht : uEps ε < 0 := uEps_neg hεpos
  have hu0 : u < 0 := hu.2.trans_lt ht
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0]
    linarith only [huIn.1, hu.1]
  have htu : |uEps ε| ≤ |u| := by
    simpa only [abs_of_neg ht, abs_of_neg hu0, neg_le_neg_iff] using hu.2
  have hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  have hC : |Λ| * B * Cr ≤ C₉ := by dsimp [C₉]; linarith
  have hC₉ : 1 ≤ C₉ := by
    dsimp [C₉]
    linarith only [mul_nonneg (mul_nonneg (abs_nonneg Λ) (zero_le_one.trans hB))
      (zero_le_one.trans hCr)]
  have hw := hχ hV
  have hBgMem x (hx : x ∈ Icc Vε V) : (u, x) ∈ SB :=
    ⟨hu, hx.1, hx.2.trans hV.2⟩
  have hMem₂ x (hx : x ∈ Icc Wε (χ V)) : (u, x) ∈ S₂ :=
    ⟨hu, hx.1, hx.2.trans hw.2⟩
  obtain ⟨hBgTrace, hTrace₂, hIncoming⟩ := hSeam u hu
  have hData : |bondiGammabar D₂ r₂ (u, Wε) - bondiGammabar DB rb (u, Vε)| ≤
      C₄ * ε * |u| ^ (2 - η) := by
    rw [hTrace₂, hBgTrace]
    exact hIncoming
  have hcut : ε ≤ BdSmall2.epsBarSup (1 / (2 * (n : ℝ))) (C₉ * (κ₂ + 1) * KV) :=
    hε.2.trans (min_le_right _ _)
  refine Prio10.bd_gbar_from_slopes hn hu0 hu1 htu hV hw hεpos hη hKV hκ₂ hC₉ hBg hSol
    (fun x hx => (hSB (hBgMem x hx)).1) (fun x hx => (hS₂ (hMem₂ x hx)).1)
    ?_ ?_ hData hWidth hWidth₂ hcut
  · intro x hx
    have hp := hBgMem x hx
    obtain ⟨hr0, hr, hΩ⟩ := hBgRows _ hp
    have hΩabs : |Ωb (u, x)| ≤ B * |u| ^ (c ^ 2) := by
      rwa [abs_of_pos (hBg.2.2.2.2.2.1 _ (hSB hp).1)]
    rw [← hc]
    exact (BdFam.C2.gbar_slope_bound hBg (hSB hp).1 (hSB hp).2 (abs_pos.mpr hu0.ne)
      (zero_le_one.trans hB) (zero_le_one.trans hCr) hΩabs ⟨hr0, hr⟩).trans
      (mul_le_mul_of_nonneg_right hC (by positivity))
  · intro x hx
    have hp := hMem₂ x hx
    obtain ⟨hr0, hr, hΩ⟩ := hRows _ hp
    have hΩabs : |Ω₂ (u, x)| ≤ B * |u| ^ (c ^ 2) := by
      rwa [abs_of_pos (hSol.2.2.2.2.2.1 _ (hS₂ hp).1)]
    have hr₂ : 0 ≤ r₂ (u, x) := (by positivity : 0 ≤ |u| / Cr).trans hr0
    rw [← hc]
    exact (BdFam.C2.gbar_slope_bound hSol (hS₂ hp).1 (hS₂ hp).2 (abs_pos.mpr hu0.ne)
      (zero_le_one.trans hB) (zero_le_one.trans hCr) hΩabs ⟨hr₂, hr⟩).trans
      (mul_le_mul_of_nonneg_right hC (by positivity))

end CriticalCollapse.Cond
