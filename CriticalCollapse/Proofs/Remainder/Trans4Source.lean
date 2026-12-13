module

public import CriticalCollapse.Proofs.Remainder.TransportSource

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull Phia285 Ri211

/-- R1F-TRANS4 / R1F-INIT calculus inputs (REGION-I-FOURTH L250–306):
the landed Region I solution is smooth, has positive radius off the
centre, and its closed-domain points are limits of interior points. -/
theorem regionI_calculus {Λ c uIn : ℝ} (hΛ : Λ < 0)
    (hc₁ : 3/4 ≤ c^2) (hc₂ : c^2 < 1)
    (huIn : uIn ∈ Ico (-R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂) 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ)
    (hd : HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ) :
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionI c Λ uIn) Ω r φ) ∧
    (regionI c Λ uIn ⊆ closure (interior (regionI c Λ uIn))) ∧
    (∀ p ∈ regionI c Λ uIn, p.1 < p.2 → 0 < r p) := by
  have hmem := R1fu287.r1fU_mem_prop31Thresholds hΛ hc₁ hc₂ huIn
  have hall := (Ria279.mainPropositionRegionI_geometry7 hΛ hc₁ hc₂ huIn.2
    hmem.2.2.2.1 hs hd).1
  have hK : 0 < R1fu287.r1fK c |Λ| := R1fu287.r1fK_pos (abs_pos.mpr hΛ.ne)
  have heR := R1fu287.regionI_eq_regionK_r1fK (c := c) (Λ := Λ) (uIn := uIn)
    (by linarith only [hc₁])
  refine ⟨hall,?_,?_⟩
  · rw [heR]
    exact Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK huIn.2
      (by linarith only [hmem.2.2.1])
  · intro p hp hpc
    exact lt_of_le_of_ne (hd.1 p hp).1 (fun he => hpc.ne ((hd.1 p hp).2.mp he.symm))

/-- R1F-TRANS4 (REGION-I-FOURTH L289): the third derivative of
Q has the integrable |u|^(-3/2)|v|^(-3) bound on the full transport
region. The constant precedes uIn, the fields and the evaluation point. -/
theorem r1fTrans4_source (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3/4 ≤ c^2) (hc₂ : c^2 < 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    ∃ C > 0, ∀ uIn ∈ Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω r φ → HasCenterData R (phiCenterLog c) Ω r φ →
        ∀ p ∈ R, p.2/p.1 ≤ 1-δ →
          |((partialV R)^[3] (fun q => partialV R r q*partialU R φ q/(2*Real.sqrt (r q)))) p| ≤
            C*(|p.1|^(-(3/2:ℝ))*|p.2|^(-3:ℝ)) := by
  intro U_F
  obtain ⟨Ct,hCt,HT⟩ := r1fT Λ hΛ c hc₁ hc₂ δ hδ hδ1
  obtain ⟨Cm,hCm,HM⟩ := r1fMix3 Λ hΛ c hc₁ hc₂ δ hδ hδ1
  refine ⟨32*Ct*(Ct+Cm)*Ct,by positivity,?_⟩
  intro uIn huIn R Ω r φ hs hd p hp hx
  obtain ⟨hall,hcl,hpos⟩ := regionI_calculus hΛ hc₁ hc₂ huIn hs hd
  have hs4 := hall 4 (by norm_num)
  have hr4 : ContDiffOn ℝ 4 r R := hs4.2.2.2.1.of_le (by norm_num)
  have hf4 : ContDiffOn ℝ 4 φ R := hs4.2.2.2.2.1
  obtain ⟨hu,hv,hVU,_⟩ := Ri4293.regionI_fourth_coords hΛ hc₁ hc₂ huIn hp
  have hpc : p.1 < p.2 := by
    have H := (div_le_iff_of_neg hu).mp hx
    nlinarith only [H,hu,hδ]
  obtain ⟨_,hR,hF,hZ,_⟩ := HT uIn huIn Ω r φ hs hd p hp hx
  apply transport_source_scale hs.2.1 hr4 hf4 hpos hp hpc
    (abs_pos.mpr hu.ne) (abs_pos.mpr hv.ne) hVU hCt.le (by positivity) hCt.le
  · intro i hi
    interval_cases i <;> simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
    · simpa using hR.1
    · simpa using hR.2.1
    · simpa using hR.2.2.1
    · simpa using hR.2.2.2
  · intro i hi
    have hle : Ct ≤ Ct+Cm := by linarith
    interval_cases i
    · have H := hF.1.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (abs_nonneg p.1) (-1)))
      simpa using H
    · simpa using hF.2.1.trans (mul_le_mul_of_nonneg_right hle (by positivity))
    · simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,Nat.cast_ofNat] using hF.2.2.trans (mul_le_mul_of_nonneg_right hle (by positivity))
    · rw [Calc.iterate_partialV_partialU_comm hs.2.1 hcl 3 hf4 hp]
      exact (HM uIn huIn Ω r φ hs hd p hp hx).trans
        (mul_le_mul_of_nonneg_right (show Cm ≤ Ct+Cm by linarith) (by positivity))
  · intro i hi
    interval_cases i <;> simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
    · simpa using hZ.1
    · simpa using hZ.2.1
    · simpa using hZ.2.2.1
    · simpa using hZ.2.2.2

end CriticalCollapse.Remainder
