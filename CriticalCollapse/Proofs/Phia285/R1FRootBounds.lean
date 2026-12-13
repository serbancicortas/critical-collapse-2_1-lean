module

public import CriticalCollapse.Proofs.Phia285.R1FRadius
public import CriticalCollapse.Proofs.Phia285.R1FRoots
public import CriticalCollapse.Proofs.Phia285.R1FRootScale

@[expose] public section
namespace CriticalCollapse.Phia285

open Set DoubleNull

/-- Graph node `R1F-T`, clauses (d) and (e)
( L.259–260): all inverse-square-root
outgoing derivatives through order three and square-root outgoing derivatives
of orders one through three, with constants depending on c, |Λ| and δ. -/
theorem r1fT_rootBounds (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    ∃ C > 0, ∀ uIn ∈ Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω2 r φ → HasCenterData R (phiCenterLog c) Ω2 r φ →
        ∀ p ∈ R, p.2 / p.1 ≤ 1 - δ →
          |(Real.sqrt (r p))⁻¹| ≤ C * |p.1| ^ (-(1 / 2 : ℝ)) ∧
          |partialV R (fun q => (Real.sqrt (r q))⁻¹) p| ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-1 : ℝ)) ∧
          |partialV R (partialV R (fun q => (Real.sqrt (r q))⁻¹)) p| ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-2 : ℝ)) ∧
          |partialV R (partialV R (partialV R (fun q => (Real.sqrt (r q))⁻¹))) p| ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-3 : ℝ)) ∧
          |partialV R (fun q => Real.sqrt (r q)) p| ≤ C * |p.1| ^ (-(1 / 2 : ℝ)) ∧
          |partialV R (partialV R (fun q => Real.sqrt (r q))) p| ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-1 : ℝ)) ∧
          |partialV R (partialV R (partialV R (fun q => Real.sqrt (r q)))) p| ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-2 : ℝ)) := by
  intro U_F
  obtain ⟨Cr, hCr, HR⟩ := r1fT_radiusBounds Λ hΛ c hc₁ hc₂ δ hδ hδ1
  let M := Real.sqrt (Cr / δ)
  have hM : 0 < M := Real.sqrt_pos.2 (div_pos hCr hδ)
  obtain ⟨B, hB, HB⟩ := r1fT_rootScale Cr M hCr.le hM.le
  refine ⟨M + B, by positivity, ?_⟩
  intro uIn huIn R Ω2 r φ hs hdata p hp hx
  obtain ⟨hrlo, _, hrv, hrvv, hrvvv, _⟩ := HR uIn huIn Ω2 r φ hs hdata p hp hx
  obtain ⟨hu, hv, hVU, _, _, _, _⟩ := Ri4293.regionI_fourth_coords hΛ hc₁ hc₂ huIn hp
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hrp : 0 < r p := lt_of_lt_of_le (by positivity) hrlo
  have hplt : p.1 < p.2 := lt_of_le_of_ne hp.2.2.1 (by
    intro he
    exact hrp.ne' ((hdata.1 p hp).2.mpr he))
  have hpos : ∀ q ∈ R, q.1 < q.2 → 0 < r q := by
    intro q hq hlt
    exact lt_of_le_of_ne (hdata.1 q hq).1 (fun he => hlt.ne ((hdata.1 q hq).2.mp he.symm))
  have hgeo := Ria279.mainPropositionRegionI_geometry7 hΛ hc₁ hc₂ huIn.2
    (R1fu287.r1fU_mem_prop31Thresholds hΛ hc₁ hc₂ huIn).2.2.2.1 hs hdata
  have hr3 : ContDiffOn ℝ 3 r R := (hgeo.1 2 (by norm_num)).2.2.2.1
  obtain ⟨ei₁, ei₂, ei₃, es₁, es₂, es₃⟩ := r1fT_rootIdentities hs.2.1 hr3 hpos hp hplt
  have hz : |(Real.sqrt (r p))⁻¹| ≤ M * |p.1| ^ (-(1 / 2 : ℝ)) := by
    have hh := Real.rpow_le_rpow_of_nonpos (show 0 < δ * |p.1| / Cr by positivity) hrlo
      (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
    have hident : (δ * |p.1| / Cr) ^ (-(1 / 2 : ℝ)) = M * |p.1| ^ (-(1 / 2 : ℝ)) := by
      have he : δ * |p.1| / Cr = |p.1| / (Cr / δ) := by field_simp
      have hi : (Cr / δ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (Cr / δ))⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
      rw [he, Real.div_rpow hU.le (by positivity), hi, div_inv_eq_mul]
      dsimp [M]
      ring
    rw [hident] at hh
    simpa only [Real.rpow_neg hrp.le, ← Real.sqrt_eq_rpow, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)] using hh
  obtain ⟨hi₁, hi₂, hi₃, hs₁, hs₂, hs₃⟩ := HB |p.1| |p.2| hU hV hVU
    (partialV R r p) (partialV R (partialV R r) p) (partialV R (partialV R (partialV R r)) p)
    ((Real.sqrt (r p))⁻¹) hrv hrvv hrvvv hz
  rw [ei₁, ei₂, ei₃, es₁, es₂, es₃]
  exact ⟨hz.trans (mul_le_mul_of_nonneg_right (by linarith only [hB]) (by positivity)),
    hi₁.trans (mul_le_mul_of_nonneg_right (by linarith only [hM]) (by positivity)),
    hi₂.trans (mul_le_mul_of_nonneg_right (by linarith only [hM]) (by positivity)),
    hi₃.trans (mul_le_mul_of_nonneg_right (by linarith only [hM]) (by positivity)),
    hs₁.trans (mul_le_mul_of_nonneg_right (by linarith only [hM]) (by positivity)),
    hs₂.trans (mul_le_mul_of_nonneg_right (by linarith only [hM]) (by positivity)),
    hs₃.trans (mul_le_mul_of_nonneg_right (by linarith only [hM]) (by positivity))⟩

end CriticalCollapse.Phia285
