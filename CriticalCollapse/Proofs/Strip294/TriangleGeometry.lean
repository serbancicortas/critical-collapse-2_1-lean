module

public import CriticalCollapse.Proofs.R1fu287.Main
public import CriticalCollapse.Proofs.Loc4Thm171.MainConstants
public import CriticalCollapse.Proofs.C3Gauge.Normalized
public import CriticalCollapse.Proofs.Abel2.Scale
public import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section

/-!
# Rescaled centre triangle geometry (`R1F-STRIP4#triangle-geometry`)

Source:.
-/

namespace CriticalCollapse.Strip294

open Set CentreExt

/-- L.232 (`δ₄ := δ₄(1536)`): the quantitative
LOC4 width cutoff at `K₄ = 1536`. -/
noncomputable def r1fDelta4 : ℝ := Loc4Thm171.mainDelta4 1536

/-- L.232 (`δ_s := δ₄ / 2`): the self-similar strip
width parameter. -/
noncomputable def r1fDeltaS : ℝ := r1fDelta4 / 2

/-- L.236 (`J := [-1 - δ₄/4, -1 + 3 δ₄/4]`): left endpoint
`t₀ = -1 - δ₄/4`. -/
noncomputable def r1fStripT0 : ℝ := -1 - r1fDelta4 / 4

/-- L.236: the centre time interval
`J = [t₀, t₀ + δ₄] = [-1 - δ₄/4, -1 + 3 δ₄/4]`. -/
noncomputable def r1fStripJ : Set ℝ := Set.Icc r1fStripT0 (r1fStripT0 + r1fDelta4)

/-- L.236: the rescaled centre triangle `Δ_J` in `(ū, v̄)`
double-null coordinates, whose `(ρ, t)` image `rhoTDomain r1fStripDeltaJ` equals
`Loc4.deltaJ r1fStripT0 r1fDelta4`. -/
noncomputable def r1fStripDeltaJ : Set (ℝ × ℝ) :=
  centreTriangle r1fStripT0 (r1fStripT0 + r1fDelta4)

/-- Basic positivity and upper bounds for `r1fDelta4` and `r1fDeltaS` (`0 < δ₄ ≤ 1`,
`0 < δ_s ≤ 1/2`). -/
lemma r1fDelta_bounds :
    0 < r1fDelta4 ∧ r1fDelta4 ≤ 1 ∧ 0 < r1fDeltaS ∧ r1fDeltaS ≤ 1 / 2 := by
  have hp := Loc4Thm171.loc4Main_constants_positive 1536
  refine ⟨hp.1, hp.2.2, ?_, ?_⟩
  · unfold r1fDeltaS r1fDelta4; linarith [hp.1]
  · unfold r1fDeltaS r1fDelta4; linarith [hp.2.2]

/-- The interval `J = [-1 - δ₄/4, -1 + 3 δ₄/4]` is contained in `[-5/4, -1/4]`. -/
lemma r1fStripJ_subset :
    r1fStripJ ⊆ Set.Icc (-(5 : ℝ) / 4) (-(1 : ℝ) / 4) := by
  obtain ⟨hδ4_pos, hδ4_le1, _, _⟩ := r1fDelta_bounds
  intro t ht
  dsimp only [r1fStripJ, r1fStripT0] at ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Graph node `R1F-STRIP4#triangle-geometry`
:
for `c² ∈ [3/4, 1)` and `Λ < 0`, with `δ₄ = δ₄(1536)` and `δ_s = δ₄/2`, any point
`p = (u, v) ∈ regionI c Λ uIn` (for `uIn ∈ [-U_F, 0)`) in the strip `x := v/u ≥ 1 - δ_s`
rescales via `λ := |u| ≤ U_F` to `p̄ = (-1, -x)` with `ρ̄ = (1 - x)/2 ∈ [0, δ₄/4]`, satisfies
`J := [-1 - δ₄/4, -1 + 3 δ₄/4] ⊆ [-5/4, -1/4]` and `p̄ ∈ Δ_J`, and the scaled triangle
`λ Δ_J = Δ(-λ(1 + δ₄/4), -λ(1 - 3 δ₄/4))` lies in `regionI c Λ (-U₃)`. -/
theorem r1fStrip4_triangleGeometry (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    let U₃ := R1fu287.r1fU_U3 Λ hΛ c hc₁ hc₂
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    let δ₄ := r1fDelta4
    let δ_s := r1fDeltaS
    let t₀ := r1fStripT0
    let J := r1fStripJ
    0 < δ₄ ∧ δ₄ ≤ 1 ∧ 0 < δ_s ∧ δ_s ≤ 1 / 2 ∧
    J = Set.Icc (-1 - δ₄ / 4) (-1 + 3 * δ₄ / 4) ∧
    J ⊆ Set.Icc (-(5 : ℝ) / 4) (-(1 : ℝ) / 4) ∧
    ∀ uIn ∈ Set.Ico (-U_F) 0, ∀ p ∈ regionI c Λ uIn, 1 - δ_s ≤ p.2 / p.1 →
      let lam := |p.1|
      let x := p.2 / p.1
      let pbar : ℝ × ℝ := (-1, -x)
      let qbar : ℝ × ℝ := rhoTMap pbar
      0 < lam ∧ lam ≤ U_F ∧
      0 < x ∧ x ≤ 1 ∧
      (lam * pbar.1, lam * pbar.2) = p ∧
      qbar = ((1 - x) / 2, -(1 + x) / 2) ∧
      0 ≤ (1 - x) / 2 ∧ (1 - x) / 2 ≤ δ₄ / 4 ∧
      pbar ∈ r1fStripDeltaJ ∧
      qbar ∈ Loc4.deltaJ t₀ δ₄ ∧
      lam * (1 + δ₄ / 4) ≤ (5 / 4 : ℝ) * U_F ∧
      (5 / 4 : ℝ) * U_F = U₃ ∧
      (lam * t₀, lam * (t₀ + δ₄)) ∈ regionI c Λ (-U₃) ∧
      centreTriangle (lam * t₀) (lam * (t₀ + δ₄)) ⊆ regionI c Λ (-U₃) ∧
      r1fStripDeltaJ ⊆ Abel2.scaleDom lam (regionI c Λ (-U₃)) ∧
      Loc4.deltaJ t₀ δ₄ ⊆ rhoTDomain (Abel2.scaleDom lam (regionI c Λ (-U₃))) ∧
      pbar ∈ Abel2.scaleDom lam (regionI c Λ (-U₃)) ∧
      qbar ∈ rhoTDomain (Abel2.scaleDom lam (regionI c Λ (-U₃))) := by
  intro U₃ U_F δ₄ δ_s t₀ J
  obtain ⟨hδ4_pos, hδ4_le1, hδs_pos, hδs_le⟩ := r1fDelta_bounds
  have hJ_eq : J = Set.Icc (-1 - δ₄ / 4) (-1 + 3 * δ₄ / 4) := by
    dsimp only [J, r1fStripJ, δ₄, t₀, r1fStripT0]
    congr 1; ring
  refine ⟨hδ4_pos, hδ4_le1, hδs_pos, hδs_le, hJ_eq, r1fStripJ_subset, ?_⟩
  intro uIn huIn p hp hx lam x pbar qbar
  have hd : 0 < c ^ 2 := by linarith only [hc₁]
  have hU3_spec := R1fu287.r1fU_U3_spec hΛ hc₁ hc₂
  have hUF_props := R1fu287.r1fUFOf_props hU3_spec.1 hU3_spec.2.1
  have hco := R1fu287.regionI_smallness_coords hΛ hd hU3_spec.1 hU3_spec.2.1
    hU3_spec.2.2.2.1 huIn
  have hp_coords := hco.2.2.2 p hp
  have hp1neg : p.1 < 0 := hp_coords.1
  have hp2neg : p.2 < 0 := hp_coords.2.1
  have hlam_pos : 0 < lam := abs_pos.mpr hp1neg.ne
  have hlam_eq : lam = -p.1 := abs_of_neg hp1neg
  have hlam_le_UF : lam ≤ U_F := hp_coords.2.2.2.1.trans hco.2.1
  have hlam_le_U3 : lam ≤ U₃ := hlam_le_UF.trans hUF_props.2.1.le
  have hx_pos : 0 < x := div_pos_of_neg_of_neg hp2neg hp1neg
  have hx_le1 : x ≤ 1 := by
    dsimp only [x]
    rw [← neg_div_neg_eq]
    exact div_le_one_of_le₀ (by linarith [hp.2.2.1]) (by linarith [hp1neg])
  have hscale_p : (lam * pbar.1, lam * pbar.2) = p := by
    dsimp only [pbar, x]
    rw [hlam_eq]
    ext
    · ring
    · field_simp [hp1neg.ne]
  have hqbar_eq : qbar = ((1 - x) / 2, -(1 + x) / 2) := by
    dsimp only [qbar, pbar, rhoTMap]
    ext <;> ring
  have hrho_nonneg : 0 ≤ (1 - x) / 2 := by linarith
  have hrho_le : (1 - x) / 2 ≤ δ₄ / 4 := by
    change 1 - δ₄ / 2 ≤ x at hx
    linarith
  have hpbar_mem : pbar ∈ r1fStripDeltaJ := by
    dsimp only [pbar, r1fStripDeltaJ, r1fStripT0, centreTriangle, mem_ofPred_eq]
    change 1 - δ₄ / 2 ≤ x at hx
    refine ⟨by linarith, by linarith, by linarith⟩
  have hqbar_mem : qbar ∈ Loc4.deltaJ t₀ δ₄ := by
    rw [← C3Gauge.loc4Gauge_deltaJ t₀ δ₄]
    change rhoTInv qbar ∈ r1fStripDeltaJ
    dsimp only [qbar]
    rw [rhoTInv_rhoTMap]
    exact hpbar_mem
  have hlam_five : lam * (1 + δ₄ / 4) ≤ (5 / 4 : ℝ) * U_F := by
    have h1 : 1 + δ₄ / 4 ≤ (5 / 4 : ℝ) := by linarith
    nlinarith
  have hfive_UF : (5 / 4 : ℝ) * U_F = U₃ := hUF_props.2.2.2
  have hcorner : (lam * t₀, lam * (t₀ + δ₄)) ∈ regionI c Λ (-U₃) := by
    have ht0_eq : t₀ = -(1 + δ₄ / 4) := by dsimp only [t₀, r1fStripT0]; ring
    have ht1_eq : t₀ + δ₄ = -(1 - 3 * δ₄ / 4) := by dsimp only [t₀, r1fStripT0]; ring
    have hu_ge : -U₃ ≤ lam * t₀ := by
      rw [ht0_eq]
      linarith
    have hu_lt : lam * t₀ < 0 := by
      have : t₀ < 0 := by dsimp only [t₀, r1fStripT0]; linarith
      exact mul_neg_of_pos_of_neg hlam_pos this
    have huv : lam * t₀ ≤ lam * (t₀ + δ₄) := by
      exact mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
    have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
      rw [alphaC, mul_div_cancel_left₀ _ hd.ne']
      ring
    have habs_u : |lam * t₀| = lam * (1 + δ₄ / 4) := by
      rw [abs_of_neg hu_lt, ht0_eq]
      ring
    have hK_pos : 0 < R1fu287.r1fK c |Λ| := R1fu287.r1fK_pos (abs_pos.mpr hΛ.ne)
    have hpow_lam : lam ^ (c ^ 2 + 1) ≤ U₃ ^ (c ^ 2 + 1) :=
      Real.rpow_le_rpow hlam_pos.le hlam_le_U3 (by positivity)
    have hpow_54 : (1 + δ₄ / 4) ^ (c ^ 2 + 2) ≤ (5 / 4 : ℝ) ^ (c ^ 2 + 2) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    have hK_bound :
        (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |lam * t₀| ^ (1 + alphaC c / c ^ 2) ≤
          (1 / 8 : ℝ) * lam := by
      change R1fu287.r1fK c |Λ| * |lam * t₀| ^ (1 + alphaC c / c ^ 2) ≤ (1 / 8 : ℝ) * lam
      rw [hexp, habs_u, Real.mul_rpow hlam_pos.le (by linarith)]
      have hsplit : lam ^ (c ^ 2 + 2) = lam * lam ^ (c ^ 2 + 1) := by
        rw [show c ^ 2 + 2 = 1 + (c ^ 2 + 1) by ring, Real.rpow_add hlam_pos, Real.rpow_one]
      rw [hsplit]
      calc
        R1fu287.r1fK c |Λ| * (lam * lam ^ (c ^ 2 + 1) * (1 + δ₄ / 4) ^ (c ^ 2 + 2))
            = lam * (R1fu287.r1fK c |Λ| * (1 + δ₄ / 4) ^ (c ^ 2 + 2) * lam ^ (c ^ 2 + 1)) := by
              ring
        _ ≤ lam * (R1fu287.r1fK c |Λ| * (5 / 4 : ℝ) ^ (c ^ 2 + 2) * U₃ ^ (c ^ 2 + 1)) := by
              gcongr
        _ ≤ lam * (1 / 8 : ℝ) := by
              exact mul_le_mul_of_nonneg_left hU3_spec.2.2.2.1 hlam_pos.le
        _ = (1 / 8 : ℝ) * lam := by ring
    have hv_bound : lam * (t₀ + δ₄) ≤ -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) *
        |lam * t₀| ^ (1 + alphaC c / c ^ 2)) := by
      rw [ht1_eq]
      have h18 : (1 / 8 : ℝ) ≤ 1 - 3 * δ₄ / 4 := by linarith
      nlinarith
    exact ⟨hu_ge, hu_lt, huv, hv_bound⟩
  have htri : centreTriangle (lam * t₀) (lam * (t₀ + δ₄)) ⊆ regionI c Λ (-U₃) :=
    LocRi191.improveA3_region_triangle hd hΛ.ne hcorner
  have hscale_sub : r1fStripDeltaJ ⊆ Abel2.scaleDom lam (regionI c Λ (-U₃)) := by
    intro w hw
    apply htri
    exact ⟨mul_le_mul_of_nonneg_left hw.1 hlam_pos.le,
      mul_le_mul_of_nonneg_left hw.2.1 hlam_pos.le,
      mul_le_mul_of_nonneg_left hw.2.2 hlam_pos.le⟩
  have hdeltaJ_sub : Loc4.deltaJ t₀ δ₄ ⊆ rhoTDomain (Abel2.scaleDom lam (regionI c Λ (-U₃))) := by
    rw [← C3Gauge.loc4Gauge_deltaJ t₀ δ₄]
    intro q hq
    exact hscale_sub hq
  exact ⟨hlam_pos, hlam_le_UF, hx_pos, hx_le1, hscale_p, hqbar_eq, hrho_nonneg, hrho_le,
    hpbar_mem, hqbar_mem, hlam_five, hfive_UF, hcorner, htri, hscale_sub, hdeltaJ_sub,
    hscale_sub hpbar_mem, hdeltaJ_sub hqbar_mem⟩

end CriticalCollapse.Strip294
