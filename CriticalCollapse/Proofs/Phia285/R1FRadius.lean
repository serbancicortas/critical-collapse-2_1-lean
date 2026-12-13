module

public import CriticalCollapse.Proofs.R1fo298.Ri4c

@[expose] public section
namespace CriticalCollapse.Phia285

open Set DoubleNull Ri211 Riabc272

/-- Graph node `R1F-T`, clauses (a) and (b)
( L.250–254): radius comparison away
from the centre and all four outgoing radius derivative scale bounds.
Uses the crude fourth derivative predecessor, with no B10–B15 input. -/
theorem r1fT_radiusBounds (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) (δ : ℝ) (hδ : 0 < δ) (_hδ1 : δ ≤ 1 / 2) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    ∃ C > 0, ∀ uIn ∈ Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω2 r φ →
        HasCenterData R (phiCenterLog c) Ω2 r φ →
        ∀ p ∈ R, p.2 / p.1 ≤ 1 - δ →
          δ * |p.1| / C ≤ r p ∧ r p ≤ |p.1| ∧
          |partialV R r p| ≤ C ∧
          |partialV R (partialV R r) p| ≤ C * |p.2| ^ (-1 : ℝ) ∧
          |partialV R (partialV R (partialV R r)) p| ≤ C * |p.2| ^ (-2 : ℝ) ∧
          |partialV R (partialV R (partialV R (partialV R r))) p| ≤ C * |p.2| ^ (-3 : ℝ) := by
  intro U_F
  obtain ⟨C4, hC4, H4⟩ := R1fo298.r1fRi4c Λ hΛ c hc₁ hc₂
  let P2 := Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hc₁ hc₂
  let P6 := Ria279.mainPropositionRegionI_c3_rBound5 c Λ hΛ hc₁ hc₂
  let Q2 := Classical.choose P2
  let Q6 := Classical.choose P6
  have hQ2 : 0 < Q2 := (Classical.choose_spec P2).1
  have hQ6 : 0 < Q6 := (Classical.choose_spec P6).1
  have H2 := (Classical.choose_spec (Classical.choose_spec P2).2).2
  have H6 := (Classical.choose_spec (Classical.choose_spec P6).2).2
  let RC := radiusConstant Λ (c ^ 2)
  let K := R1fu287.r1fK c |Λ|
  have hK : 0 < K := R1fu287.r1fK_pos (abs_pos.mpr hΛ.ne)
  have hRC : 0 ≤ RC := (riaBc_constants_positive (Λ := Λ) (d := c ^ 2) hK).1.trans' (by norm_num)
  let CRv := 1 / 2 + RC * K ^ (-c ^ 2)
  have hCRv : 0 < CRv := by dsimp [CRv]; positivity
  let C := 4 + CRv + Q2 * K ^ (-c ^ 2) + Q6 * K ^ (-c ^ 2) + C4
  have hC : 0 < C := by dsimp only [C]; positivity
  have hQ2K : 0 < Q2 * K ^ (-c ^ 2) := by positivity
  have hQ6K : 0 < Q6 * K ^ (-c ^ 2) := by positivity
  have hCge4 : 4 ≤ C := by dsimp only [C]; linarith only [hCRv, hQ2K, hQ6K, hC4]
  refine ⟨C, hC, ?_⟩
  intro uIn huIn R Ω2 r φ hs hdata p hp hx
  have hmem := R1fu287.r1fU_mem_prop31Thresholds hΛ hc₁ hc₂ huIn
  have huB : |uIn| ≤ bootstrapThreshold Λ (c ^ 2) K := hmem.2.2.2.1
  have hu2 : uIn ∈ Ico (-R1fu287.extractThreshold P2) 0 := hmem.2.2.2.2.2.2.1
  have hu6 : uIn ∈ Ico (-R1fu287.extractThreshold P6) 0 := hmem.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hu_neg, hv_neg, hvu, _, _, _, hε⟩ := Ri4293.regionI_fourth_coords hΛ hc₁ hc₂ huIn hp
  have hu_pos : 0 < |p.1| := abs_pos.mpr hu_neg.ne
  have hv_pos : 0 < |p.2| := abs_pos.mpr hv_neg.ne
  have hGeo := Ria279.mainPropositionRegionI_geometry7 hΛ hc₁ hc₂ huIn.2 huB hs hdata
  have h2_est := H2 uIn hu2 Ω2 r φ hs hdata p hp
  have h6_est := H6 uIn hu6 Ω2 r φ hs hdata p hp
  have hr_nonneg : 0 ≤ r p := (hdata.1 p hp).1
  have hr_le_u : r p ≤ |p.1| := by
    have hr1 := (hGeo.2 p hp).2.2.2.2.2.1
    linarith only [hr1, hvu, hv_pos]
  have hx' : |p.2| ≤ (1 - δ) * |p.1| := by
    have hh : |p.2| / |p.1| ≤ 1 - δ := by simpa [abs_of_neg hu_neg, abs_of_neg hv_neg] using hx
    exact (div_le_iff₀ hu_pos).1 hh
  have hr_lower : δ * |p.1| / 4 ≤ r p := by
    have hh := (hGeo.2 p hp).2.2.2.2.1
    nlinarith only [hh, hx']
  have b_rv : |partialV R r p| ≤ CRv := by
    have hg6 : |partialV R r p - 1 / 2| ≤ RC * (r p ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) := by
      dsimp only [RC, R]; simpa only [mul_assoc] using (hGeo.2 p hp).2.2.2.2.2.2.1
    have hr2_u : r p ^ 2 ≤ |p.1| ^ 2 := pow_le_pow_left₀ hr_nonneg hr_le_u 2
    have hdiff : |partialV R r p - 1 / 2| ≤ RC * K ^ (-c ^ 2) := by
      calc
        |partialV R r p - 1 / 2|
            ≤ RC * (r p ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) := hg6
        _ ≤ RC * (|p.1| ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) := by gcongr
        _ ≤ RC * K ^ (-c ^ 2) := by gcongr
    have htri := abs_add_le (partialV R r p - 1 / 2) (1 / 2)
    rw [sub_add_cancel, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    dsimp only [CRv]
    linarith only [htri, hdiff]
  have b_rvv : |partialV R (partialV R r) p| ≤ Q2 * K ^ (-c ^ 2) * |p.2| ^ (-1 : ℝ) := by
    dsimp only [Q2, R]
    have h2' := h2_est.2.2.2.2.2.1
    have hid_pow : |p.1| * (|p.1| / |p.2|) ^ (c ^ 2 + 1) =
        (|p.1| ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) * |p.2| ^ (-1 : ℝ) := by
      rw [Real.rpow_add (div_pos hu_pos hv_pos), Real.rpow_one, Real.rpow_neg hv_pos.le,
        Real.rpow_one]
      field_simp [hu_pos.ne', hv_pos.ne']
    calc
      |partialV R (partialV R r) p|
          ≤ Q2 * r p * (|p.1| / |p.2|) ^ (c ^ 2 + 1) := h2'
      _ ≤ Q2 * |p.1| * (|p.1| / |p.2|) ^ (c ^ 2 + 1) := by gcongr
      _ = Q2 * (|p.1| * (|p.1| / |p.2|) ^ (c ^ 2 + 1)) := by ring
      _ = Q2 * ((|p.1| ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) * |p.2| ^ (-1 : ℝ)) := by rw [hid_pow]
      _ ≤ Q2 * (K ^ (-c ^ 2) * |p.2| ^ (-1 : ℝ)) := by gcongr
      _ = Q2 * K ^ (-c ^ 2) * |p.2| ^ (-1 : ℝ) := by ring
  have b_rvvv : |partialV R (partialV R (partialV R r)) p| ≤
      Q6 * K ^ (-c ^ 2) * |p.2| ^ (-2 : ℝ) := by
    dsimp only [Q6, R]
    have hid_pow : |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2) =
        (|p.1| ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) * |p.2| ^ (-2 : ℝ) := by
      rw [Real.div_rpow hu_pos.le hv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le,
        show (c ^ 2 + 2 : ℝ) = 2 + c ^ 2 by ring, Real.rpow_add hu_pos, Real.rpow_two,
        show (-c ^ 2 - 2 : ℝ) = -c ^ 2 + (-2 : ℝ) by ring, Real.rpow_add hv_pos]
      ring
    calc
      |partialV R (partialV R (partialV R r)) p|
          ≤ Q6 * |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2) := h6_est
      _ = Q6 * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2)) := by ring
      _ = Q6 * ((|p.1| ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) * |p.2| ^ (-2 : ℝ)) := by rw [hid_pow]
      _ ≤ Q6 * (K ^ (-c ^ 2) * |p.2| ^ (-2 : ℝ)) := by gcongr
      _ = Q6 * K ^ (-c ^ 2) * |p.2| ^ (-2 : ℝ) := by ring
  refine ⟨?_, hr_le_u, ?_, ?_, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hCge4).trans hr_lower
  · exact b_rv.trans (by dsimp only [C]; linarith only [hCRv, hQ2K, hQ6K, hC4])
  · exact b_rvv.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hCRv, hQ2K, hQ6K, hC4]) (by positivity))
  · exact b_rvvv.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hCRv, hQ2K, hQ6K, hC4]) (by positivity))
  · exact (H4 uIn huIn Ω2 r φ hs hdata p hp).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hCRv, hQ2K, hQ6K, hC4]) (by positivity))

end CriticalCollapse.Phia285
