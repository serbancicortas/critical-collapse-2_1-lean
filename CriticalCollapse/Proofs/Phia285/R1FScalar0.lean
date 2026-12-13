module

public import CriticalCollapse.Proofs.Ri4293.Main

@[expose] public section
namespace CriticalCollapse.Phia285

open Set DoubleNull GarfExact Ri211 Riabc272

/-- Graph node `R1F-T`, clause (c), `b = 0`
( L.255–256): the incoming scalar derivative
is at most `C/|u|`, by G-B1 and B5, on all Region I. -/
theorem r1fT_phiU (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    ∃ C > 0, ∀ uIn ∈ Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω2 r φ →
        HasCenterData R (phiCenterLog c) Ω2 r φ →
        ∀ p ∈ R, |partialU R φ p| ≤ C * |p.1| ^ (-1 : ℝ) := by
  intro U_F
  let P1 := Ria279.mainPropositionRegionI_c1_phiEstimates c Λ hΛ hc₁ hc₂
  let Q := Classical.choose P1
  have hQ : 0 < Q := (Classical.choose_spec P1).1
  have H := (Classical.choose_spec (Classical.choose_spec P1).2).2
  refine ⟨1 + Q, by positivity, ?_⟩
  intro uIn huIn R Ω2 r φ hs hdata p hp
  have hmem := R1fu287.r1fU_mem_prop31Thresholds hΛ hc₁ hc₂ huIn
  have huB := hmem.2.2.2.1
  have huP : uIn ∈ Ico (-R1fu287.extractThreshold P1) 0 := hmem.2.2.2.2.2.1
  obtain ⟨hu, hv, _, hu1, _, _, _⟩ := Ri4293.regionI_fourth_coords hΛ hc₁ hc₂ huIn hp
  have hu0 : 0 < |p.1| := abs_pos.mpr hu.ne
  have hgar := Ri4293.garfinkle_bounds_on_regionI hΛ hc₁ hc₂ huIn.2 huB
  have hsub := hgar.1
  have hGsol := hgar.2.2.1 2 (by norm_num)
  have hG2 : ContDiffOn ℝ 2 (garfinklePhi c) garfinkleDomain :=
    (GarfProv.garfinkleSolves_proof c).1 2 (by norm_num) |>.2.2.2.2.1
  have hGder : partialU R (garfinklePhi c) p = partialU garfinkleDomain (garfinklePhi c) p :=
    Model2.partialU_subset hsub hs.2.1 hp (hG2.differentiableOn (by norm_num) p (hsub hp))
  have hcabs : |c| ≤ 1 := by nlinarith [sq_abs c, abs_nonneg c]
  have hGB : |partialU R (garfinklePhi c) p| ≤ |p.1| ^ (-1 : ℝ) := by
    rw [hGder]
    exact ((GarfProv.garfinkleBounds_proof c p (hsub hp)).1).trans
      (by simpa using mul_le_mul_of_nonneg_right hcabs (Real.rpow_nonneg (abs_nonneg p.1) (-1)))
  have hδ : 0 < 1 + alphaC c / (2 * c ^ 2) - alphaC c := by
    have he := (Ria279.improveA1_exponent hc₁ hc₂).1
    rw [he]
    have : 0 < 1 - c ^ 2 := sub_pos.mpr hc₂
    positivity
  have hpow : |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c) ≤ |p.1| ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
  have herr := (H uIn huP Ω2 r φ hs hdata p hp).2.2.2.1
  have hsubder := partialU_sub (hs.2.1 p hp)
    (hs.2.2.2.2.1.differentiableOn (by norm_num) p hp)
    (hGsol.2.2.2.2.1.differentiableOn (by norm_num) p hp)
  rw [hsubder] at herr
  calc
    |partialU R φ p| ≤ |partialU R φ p - partialU R (garfinklePhi c) p| +
        |partialU R (garfinklePhi c) p| := by
      simpa only [sub_add_cancel] using (abs_add_le
        (partialU R φ p - partialU R (garfinklePhi c) p) (partialU R (garfinklePhi c) p))
    _ ≤ Q * |p.1| ^ (-1 : ℝ) + |p.1| ^ (-1 : ℝ) :=
      add_le_add (herr.trans (mul_le_mul_of_nonneg_left hpow hQ.le)) hGB
    _ = _ := by ring

end CriticalCollapse.Phia285
