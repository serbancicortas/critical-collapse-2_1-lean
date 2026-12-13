module

public import CriticalCollapse.Proofs.Ri4293.Main

@[expose] public section
namespace CriticalCollapse.Phia285

open Set DoubleNull Ri211 Riabc272

/-- Graph node `R1F-T`, A2/A3/A6 geometry used in (c)
( L.257–258): first radius partials
are bounded and the mixed radius partial is `O(|v|⁻¹)`. -/
theorem r1fT_basicGeometry (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    ∀ uIn ∈ Ico (-R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂) 0,
      let R := regionI c Λ uIn
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω2 r φ →
        HasCenterData R (phiCenterLog c) Ω2 r φ →
        ∀ p ∈ R, |partialU R r p| ≤ 1 ∧ |partialV R r p| ≤ 1 ∧
          |partialU R (partialV R r) p| ≤ (2 * |Λ|) * |p.2| ^ (-1 : ℝ) := by
  intro uIn huIn R Ω2 r φ hs hdata p hp
  let K := R1fu287.r1fK c |Λ|
  have hK : 0 < K := R1fu287.r1fK_pos (abs_pos.mpr hΛ.ne)
  have hcut := (R1fu287.r1fU_mem_prop31Thresholds hΛ hc₁ hc₂ huIn).2.2.2.1
  have heR : R = regionK (c ^ 2) K uIn := R1fu287.regionI_eq_regionK_r1fK (by linarith only [hc₁])
  rw [heR] at hs hdata hp ⊢
  let G := regionK (c ^ 2) K uIn
  have hpos : ∀ q ∈ G, q.1 < q.2 → 0 < r q := by
    intro q hq hlt
    exact lt_of_le_of_ne (hdata.1 q hq).1 (fun he => hlt.ne ((hdata.1 q hq).2.mp he.symm))
  have hcentre : ∀ t, (t,t) ∈ G → r (t,t) = 0 ∧ partialV G r (t,t) = 1/2 ∧
      Ω2 (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl, hh.1, hh.2.2.2.2.1, hh.2.1⟩
  obtain ⟨hr0, hrU, hU1, hru, hrv, hΩ, _⟩ :=
    Rij276.rr63aC1_source_geometry hΛ hc₁ hc₂ hK huIn.2 hcut hs hpos hcentre p hp
  refine ⟨hru.trans (by norm_num), hrv.trans (by norm_num), ?_⟩
  have hu : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hvneg : p.2 < 0 := (Rij276.regionK_subset_D0 hK hp).2
  have hv : 0 < |p.2| := abs_pos.mpr hvneg.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hvneg, abs_of_neg hp.2.1]; linarith only [hp.2.2.1]
  have hratio : (|p.1| / |p.2|) ^ (c ^ 2) ≤ |p.1| / |p.2| := by
    simpa using Real.rpow_le_rpow_of_exponent_le ((one_le_div hv).2 hVU) hc₂.le
  have hΩr : Ω2 p * r p ≤ 3 / |p.2| := by
    calc
      Ω2 p * r p ≤ (3 * (|p.1| / |p.2|) ^ (c ^ 2)) * r p := mul_le_mul_of_nonneg_right hΩ hr0
      _ ≤ (3 * (|p.1| / |p.2|)) * |p.1| := by gcongr
      _ = 3 * |p.1| ^ 2 / |p.2| := by ring
      _ ≤ 3 / |p.2| := by
        apply div_le_div_of_nonneg_right _ hv.le
        nlinarith only [hU1, hu.le, sq_nonneg (1 - |p.1|)]
  have heq := (hs.2.2.2.2.2.2 p hp).2.1
  have habs := congrArg abs heq
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul,
    abs_of_pos (hs.2.2.2.2.2.1 p hp), abs_of_nonneg hr0] at habs
  have hm := mul_le_mul_of_nonneg_left hΩr (abs_nonneg Λ)
  rw [Real.rpow_neg_one]
  have hΛpos : 0 ≤ |Λ| / |p.2| := by positivity
  have hh : |Λ| * (3 / |p.2|) = 3 * (|Λ| / |p.2|) := by ring
  rw [hh] at hm
  have hf : (2 * |Λ|) * |p.2|⁻¹ = 2 * (|Λ| / |p.2|) := by ring
  rw [hf]
  nlinarith only [habs, hm, hΛpos]

end CriticalCollapse.Phia285
