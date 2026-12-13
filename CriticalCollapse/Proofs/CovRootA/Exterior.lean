module

public import CriticalCollapse.Proofs.B0x287.Positivity
public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.B0.Mono

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set Filter Topology B0 Elem B0x287 DoubleNull

/-- Graph node COV-BG-LIM: the exterior radius is
sandwiched between the stated collapsing bounds and tends to zero from the left.
B0-RPOS supplies the quantitative lower bound (the COV-BG-POS contract exports
only positivity); the complete selected-instance B0-IN51 input is retained. -/
theorem covBgLim_of_inputs {n : ℕ} {Λ κ C_E uIn V0 Vflat : ℝ}
    {Ω2 r φ Ωminus rminus φminus : ℝ × ℝ → ℝ}
    (huIn : uIn < 0) (hVflat : Vflat ∈ Ioo 0 V0)
    (hB0RPOS :
      (∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2)
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) Ω2 r φ ∧
      EqOn Ω2 Ωminus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn φ φminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        C_E⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_E * |Real.log (-p.1)| ∧
        C_E⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C_E * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C_E * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C_E ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C_E⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_E * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C_E * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) :
    (∀ u ∈ Ico uIn 0,
      |u| / 2 ≤ r (u, Vflat) ∧
        r (u, Vflat) ≤ |u| / 2 + C_E * |u| ^ (b0c n ^ 2 + 2)) ∧
    Tendsto (fun u => r (u, Vflat)) (𝓝[<] 0) (𝓝 0) := by
  have hb : ∀ u ∈ Ico uIn 0,
      |u| / 2 ≤ r (u, Vflat) ∧
        r (u, Vflat) ≤ |u| / 2 + C_E * |u| ^ (b0c n ^ 2 + 2) := by
    intro u hu
    have hp : (u, Vflat) ∈ regionExt uIn V0 :=
      ⟨hu.1, hu.2, hVflat.1.le, hVflat.2.le⟩
    have hlo := hB0RPOS.2 (u, Vflat) hp
    have hH5 := (hB0IN51.2.2.2.2 (u, Vflat) hp).2.2.2.2.2.2.1
    refine ⟨hlo.2.1.trans hlo.1, ?_⟩
    have := (abs_le.mp hH5).2
    dsimp only [Prod.fst] at this
    rw [abs_of_neg hu.2] at this ⊢
    linarith
  refine ⟨hb, ?_⟩
  have ha : Tendsto (fun u : ℝ => |u| / 2) (𝓝[<] 0) (𝓝 0) := by
    simpa using (((continuous_abs : Continuous (fun u : ℝ => |u|)).tendsto 0).mono_left nhdsWithin_le_nhds).div_const 2
  have hp : Tendsto (fun u : ℝ => |u| ^ (b0c n ^ 2 + 2)) (𝓝[<] 0) (𝓝 0) := by
    have hc : 0 < b0c n ^ 2 + 2 := by positivity
    simpa [Real.zero_rpow hc.ne'] using
      ((continuous_abs.rpow_const (fun _ => Or.inr hc.le)).tendsto 0).mono_left
        nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha
    (by simpa using ha.add (hp.const_mul C_E))
  · filter_upwards [Ioo_mem_nhdsLT huIn] with u hu using (hb u ⟨hu.1.le, hu.2⟩).1
  · filter_upwards [Ioo_mem_nhdsLT huIn] with u hu using (hb u ⟨hu.1.le, hu.2⟩).2

/-- Graph node COV-GAP (corrected graph U_kappa):
integrating the absolute H7 bounds gives both radial gaps, including exterior
boundary endpoints. Slice derivatives are derived from frozen partialV. -/
theorem covGap_of_inputs {n : ℕ} (hn : 4 ≤ n) {Λ κ C_E uIn V0 : ℝ}
    {Ω2 r φ Ωminus rminus φminus : ℝ × ℝ → ℝ}
    (hκ : 0 < κ) (hCE : 0 < C_E)
    (hsmall : |uIn| ≤ min (1 / 2) ((κ / (4 * C_E)) ^ (1 / (2 - b0alpha n))))
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) Ω2 r φ ∧
      EqOn Ω2 Ωminus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn φ φminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        C_E⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_E * |Real.log (-p.1)| ∧
        C_E⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C_E * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C_E * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C_E ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C_E⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_E * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C_E * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) :
    ∀ V' V'' : ℝ, 0 ≤ V' → V' < V'' → V'' ≤ V0 →
      ∀ u ∈ Ico uIn 0,
        κ / 4 * (V'' - V') * |u| ^ (b0c n ^ 2 + 2) ≤ r (u, V'') - r (u, V') ∧
        r (u, V'') - r (u, V') ≤ κ * (V'' - V') * |u| ^ (b0c n ^ 2 + 2) := by
  intro V' V'' hV' hVV hV'' u hu
  have hmaps : MapsTo (fun V : ℝ => (u, V)) (Icc V' V'') (regionExt uIn V0) :=
    fun V hV => ⟨hu.1, hu.2, hV'.trans hV.1, hV.2.trans hV''⟩
  have hr : ContDiffOn ℝ 4 r (regionExt uIn V0) := hB0IN51.1.2.2.2.1
  have hrd := hr.differentiableOn (by norm_num : (4 : WithTop ℕ∞) ≠ 0)
  have hcont : ContinuousOn (fun V : ℝ => r (u, V)) (Icc V' V'') :=
    hr.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
  have hd : ∀ V ∈ Ioo V' V'',
      HasDerivAt (fun V : ℝ => r (u, V)) (partialV (regionExt uIn V0) r (u, V)) V := by
    intro V hV
    exact (B0.hasDerivWithinAt_vslice (hrd _ (hmaps (Ioo_subset_Icc_self hV)))
      (hmaps.mono_left Ioo_subset_Icc_self)).hasDerivAt (isOpen_Ioo.mem_nhds hV)
  obtain ⟨V, hV, hslope⟩ := exists_deriv_eq_slope (fun V : ℝ => r (u, V)) hVV hcont
    (fun V hV => (hd V hV).differentiableAt.differentiableWithinAt)
  rw [(hd V hV).deriv] at hslope
  have heq : r (u, V'') - r (u, V') =
      partialV (regionExt uIn V0) r (u, V) * (V'' - V') := by
    rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hVV).ne']
  have habs : |u| ≤ |uIn| := by
    rw [abs_of_neg hu.2, abs_of_neg (hu.1.trans_lt hu.2)]
    linarith [hu.1]
  have hcoeff := b0Extpos_threshold hκ hCE (b0Par_two_sub_alpha n hn).2.1
    (abs_nonneg u) (habs.trans (hsmall.trans (min_le_right _ _)))
  have hH7 := (hB0IN51.2.2.2.2 (u, V) (hmaps (Ioo_subset_Icc_self hV))).2.2.2.2.2.2.2.2.1
  have hp : 0 ≤ |u| ^ (b0c n ^ 2 + 2) := Real.rpow_nonneg (abs_nonneg u) _
  have herr : C_E * |u| ^ (b0c n ^ 2 + 2) * |u| ^ (2 - b0alpha n) ≤
      κ / 4 * |u| ^ (b0c n ^ 2 + 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hp]
  have hbound : κ / 4 * |u| ^ (b0c n ^ 2 + 2) ≤
        partialV (regionExt uIn V0) r (u, V) ∧
      partialV (regionExt uIn V0) r (u, V) ≤ κ * |u| ^ (b0c n ^ 2 + 2) := by
    have hh := abs_le.mp hH7
    dsimp only [Prod.fst] at hh
    constructor <;> nlinarith [mul_nonneg hκ.le hp]
  rw [heq]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hbound.1 (sub_pos.mpr hVV).le]
  · nlinarith [mul_le_mul_of_nonneg_right hbound.2 (sub_pos.mpr hVV).le]

end CriticalCollapse.CovRootA
