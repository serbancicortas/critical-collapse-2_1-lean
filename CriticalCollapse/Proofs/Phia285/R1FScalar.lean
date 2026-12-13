module

public import CriticalCollapse.Proofs.Phia285.R1FRadius
public import CriticalCollapse.Proofs.Phia285.R1FScalar0
public import CriticalCollapse.Proofs.Phia285.R1FGeometry
public import CriticalCollapse.Proofs.Phia285.R1FMixedScale
public import CriticalCollapse.Proofs.Ria279.C2Commute
public import CriticalCollapse.Proofs.Riasm275.MetricRegion

@[expose] public section
namespace CriticalCollapse.Phia285

open Set DoubleNull Ri211 Riabc272

/-- Graph node `R1F-T`, clause (c), b=0,1,2
( L.255–258): incoming scalar and its
first two outgoing derivatives at the crude scale, using the wave equation
and its first outgoing commutation and no improved B14 estimate. -/
theorem r1fT_scalarBounds (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    ∃ C > 0, ∀ uIn ∈ Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω2 r φ → HasCenterData R (phiCenterLog c) Ω2 r φ →
        ∀ p ∈ R, p.2 / p.1 ≤ 1 - δ →
          |partialU R φ p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
          |partialV R (partialU R φ) p| ≤ C * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-1 : ℝ)) ∧
          |partialV R (partialV R (partialU R φ)) p| ≤ C * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ)) := by
  intro U_F
  obtain ⟨Cr, hCr, HR⟩ := r1fT_radiusBounds Λ hΛ c hc₁ hc₂ δ hδ hδ1
  obtain ⟨Cf, hCf, HF⟩ := r1fT_phiU Λ hΛ c hc₁ hc₂
  obtain ⟨Cg, hCg, HG⟩ := Ri4293.r1fRi4c_garfinkleSize Λ hΛ c hc₁ hc₂
  let Cb := Cr + 1 + 2 * |Λ|
  have hCb : 0 < Cb := by dsimp [Cb]; positivity
  let δ' := 4 * δ / Cr
  have hδ' : 0 < δ' := by dsimp [δ']; positivity
  obtain ⟨Cm, hCm, HM⟩ := r1fT_mixedScale Cb Cf Cg δ' hCb.le hCf.le hCg.le hδ'
  refine ⟨Cf + Cm, by positivity, ?_⟩
  intro uIn huIn R Ω2 r φ hs hdata p hp hx
  obtain ⟨hrlo, _, _, hrvv, _, _⟩ := HR uIn huIn Ω2 r φ hs hdata p hp hx
  have hfu := HF uIn huIn Ω2 r φ hs hdata p hp
  obtain ⟨hfv, hfvv, _⟩ := HG uIn huIn Ω2 r φ hs hdata p hp
  obtain ⟨hru, hrv, hruv⟩ := r1fT_basicGeometry Λ hΛ c hc₁ hc₂ uIn huIn Ω2 r φ hs hdata p hp
  obtain ⟨hu, hv, hVU, _, _, _, _⟩ := Ri4293.regionI_fourth_coords hΛ hc₁ hc₂ huIn hp
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hmem := R1fu287.r1fU_mem_prop31Thresholds hΛ hc₁ hc₂ huIn
  have hgeo := Ria279.mainPropositionRegionI_geometry7 hΛ hc₁ hc₂ huIn.2 hmem.2.2.2.1 hs hdata
  have hsol3 := hgeo.1 3 (by norm_num)
  have hr3 : ContDiffOn ℝ 3 r R := hsol3.2.2.2.1.of_le (by norm_num)
  have hφ3 : ContDiffOn ℝ 3 φ R := hsol3.2.2.2.2.1
  have hcl : ∀ q ∈ R, q ∈ closure (interior R) := by
    have hreg := Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c)
      (R1fu287.r1fK_pos (c := c) (abs_pos.mpr hΛ.ne)) huIn.2
      (show R1fu287.r1fK c |Λ| * |uIn| ^ (c ^ 2 + 1) < 1 by linarith only [hmem.2.2.1])
    intro q hq
    have heR : R = regionK (c ^ 2) (R1fu287.r1fK c |Λ|) uIn :=
      R1fu287.regionI_eq_regionK_r1fK (by linarith only [hc₁])
    rw [heR] at hq ⊢
    exact hreg hq
  have heq : EqOn (fun q => 2 * r q * partialU R (partialV R φ) q)
      (fun q => (0 : ℝ) - partialU R r q * partialV R φ q - partialV R r q * partialU R φ q) R := by
    intro q hq
    simpa only [zero_sub] using (hs.2.2.2.2.2.2 q hq).1
  have hcomm := partialU_partialV_comm (hφ3.of_le (by norm_num)) hs.2.1 hp (hcl p hp)
  have hw : 2 * r p * partialV R (partialU R φ) p =
      -(partialU R r p * partialV R φ p) - partialV R r p * partialU R φ p := by
    rw [← hcomm]
    exact (hs.2.2.2.2.2.2 p hp).1
  have hh := Ria279.c2phiMain_commutedWave hs.2.1 hr3 hφ3 heq hp (hcl p hp)
    (show DifferentiableWithinAt ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) R p from differentiableWithinAt_const _)
  have hzero : partialV R (fun _ : ℝ × ℝ => (0 : ℝ)) p = 0 := by simp [partialV]
  rw [hzero, zero_sub, hcomm,
    ← Ria279.ribC3lapse_thirdCommute hs.2.1 hφ3 hcl hp] at hh
  have hwv : 2 * r p * partialV R (partialV R (partialU R φ)) p =
      -3 * partialV R r p * partialV R (partialU R φ) p - partialU R r p * partialV R (partialV R φ) p -
      partialU R (partialV R r) p * partialV R φ p - partialV R (partialV R r) p * partialU R φ p := by
    linear_combination hh
  have hlo : δ' * |p.1| / 4 ≤ r p := by
    have he : δ' * |p.1| / 4 = δ * |p.1| / Cr := by dsimp [δ']; ring
    rwa [he]
  have hCrCb : Cr ≤ Cb := by dsimp [Cb]; linarith only [abs_nonneg Λ]
  have h1Cb : 1 ≤ Cb := by dsimp [Cb]; linarith only [hCr, abs_nonneg Λ]
  have hΛCb : 2 * |Λ| ≤ Cb := by dsimp [Cb]; linarith only [hCr]
  obtain ⟨hfirst, hsecond⟩ := HM |p.1| |p.2| hU hV hVU (r p) (partialU R r p)
    (partialV R r p) (partialV R (partialV R r) p) (partialU R (partialV R r) p)
    (partialU R φ p) (partialV R φ p) (partialV R (partialV R φ) p)
    (partialV R (partialU R φ) p) (partialV R (partialV R (partialU R φ)) p)
    hlo (hru.trans h1Cb) (hrv.trans h1Cb)
    (hrvv.trans (mul_le_mul_of_nonneg_right hCrCb (by positivity)))
    (hruv.trans (mul_le_mul_of_nonneg_right hΛCb (by positivity))) hfu hfv hfvv hw hwv
  exact ⟨hfu.trans (mul_le_mul_of_nonneg_right (by linarith only [hCm]) (by positivity)),
    hfirst.trans (mul_le_mul_of_nonneg_right (by linarith only [hCf]) (by positivity)),
    hsecond.trans (mul_le_mul_of_nonneg_right (by linarith only [hCf]) (by positivity))⟩

end CriticalCollapse.Phia285
