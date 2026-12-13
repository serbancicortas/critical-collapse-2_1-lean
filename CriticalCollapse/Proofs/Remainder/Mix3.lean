module

public import CriticalCollapse.Proofs.Remainder.MixedAlgebra

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull Ri211 Riabc272 Phia285

/-- Graph node R1F-MIX3 (REGION-I-FOURTH L263–276): the third mixed
scalar estimate on the off-centre transport region. The constant precedes
the initial time and fields and depends only on c, |Λ| and the fixed strip width. -/
theorem r1fMix3 (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3/4 ≤ c^2) (hc₂ : c^2 < 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    ∃ C > 0, ∀ uIn ∈ Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω r φ → HasCenterData R (phiCenterLog c) Ω r φ →
        ∀ p ∈ R, p.2/p.1 ≤ 1-δ →
          |partialU R (partialV R (partialV R (partialV R φ))) p| ≤
            C*(|p.1|^(-1:ℝ)*|p.2|^(-3:ℝ)) := by
  intro U_F
  obtain ⟨Ct,hCt,HT⟩ := r1fT Λ hΛ c hc₁ hc₂ δ hδ hδ1
  obtain ⟨Cg,hCg,HG⟩ := Ri4293.r1fRi4c_garfinkleSize Λ hΛ c hc₁ hc₂
  let P2 := Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hc₁ hc₂
  let Q2 := Classical.choose P2
  have hQ2 : 0 < Q2 := (Classical.choose_spec P2).1
  have H2 := (Classical.choose_spec (Classical.choose_spec P2).2).2
  let K := R1fu287.r1fK c |Λ|
  have hK : 0 < K := R1fu287.r1fK_pos (abs_pos.mpr hΛ.ne)
  let A := Ct+1+2*|Λ|+Q2*K^(-c^2)
  let B := Ct+Cg
  let δ' := 4*δ/Ct
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hδ' : 0 < δ' := by dsimp [δ']; positivity
  obtain ⟨C,hC,HM⟩ := mixedScale A B δ' hA hB hδ'
  refine ⟨C,hC,?_⟩
  intro uIn huIn R Ω r φ hs hd p hp hx
  have hmem := R1fu287.r1fU_mem_prop31Thresholds hΛ hc₁ hc₂ huIn
  obtain ⟨hu,hv,hVU,_,_,_,hε⟩ := Ri4293.regionI_fourth_coords hΛ hc₁ hc₂ huIn hp
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  obtain ⟨hr,hrv,hf,_,_⟩ := HT uIn huIn Ω r φ hs hd p hp hx
  obtain ⟨hfv,hfvv,hfvvv,_,_,_⟩ := HG uIn huIn Ω r φ hs hd p hp
  obtain ⟨hru,_,hruv⟩ := r1fT_basicGeometry Λ hΛ c hc₁ hc₂ uIn huIn Ω r φ hs hd p hp
  have hruvv0 := (H2 uIn hmem.2.2.2.2.2.2.1 Ω r φ hs hd p hp).2.2.2.1
  have hruvv : |partialU R (partialV R (partialV R r)) p| ≤ Q2*K^(-c^2)*|p.2|^(-2:ℝ) := by
    calc
      _ ≤ Q2*(|p.1|/|p.2|)^(c^2+1) := hruvv0
      _ ≤ Q2*(K^(-c^2)*|p.2|^(-2:ℝ)) :=
        mul_le_mul_of_nonneg_left (Ri4293.weight_b20_lapse hU hV hVU hε) hQ2.le
      _ = _ := by ring
  have hs4 := (Ria279.mainPropositionRegionI_geometry7 hΛ hc₁ hc₂ huIn.2
    hmem.2.2.2.1 hs hd).1 4 (by norm_num)
  have hr3 : ContDiffOn ℝ 3 r R := hs4.2.2.2.1.of_le (by norm_num)
  have hf4 : ContDiffOn ℝ 4 φ R := hs4.2.2.2.2.1
  have hcl : ∀ q ∈ R, q ∈ closure (interior R) := by
    have H := Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK huIn.2
      (show K*|uIn|^(c^2+1) < 1 by linarith only [hmem.2.2.1])
    have heR : R = regionK (c^2) K uIn :=
      R1fu287.regionI_eq_regionK_r1fK (by linarith only [hc₁])
    intro q hq
    rw [heR] at hq ⊢
    exact H hq
  have he : EqOn (fun q => 2*r q*partialU R (partialV R φ) q)
      (fun q => (0:ℝ)-partialU R r q*partialV R φ q-partialV R r q*partialU R φ q) R := by
    intro q hq
    simpa only [zero_sub] using (hs.2.2.2.2.2.2 q hq).1
  have hw := Ria279.ribC3phi_commutedWave hs.2.1 hr3 hf4
    (show ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => (0:ℝ)) R from contDiffOn_const) hcl he hp
  have hz : partialV R (partialV R (fun _ : ℝ × ℝ => (0:ℝ))) p = 0 := by
    have he0 : EqOn (partialV R (fun _ : ℝ × ℝ => (0:ℝ))) (fun _ => 0) R := by
      intro q hq
      simp [partialV, fderivWithin_const_apply]
    rw [partialV_congr he0 hp]
    simp [partialV, fderivWithin_const_apply]
  rw [hz] at hw
  rw [← Ria279.ribC3lapse_thirdCommute hs.2.1 (hf4.of_le (by norm_num)) hcl hp,
    partialU_partialV_comm (hf4.of_le (by norm_num)) hs.2.1 hp (hcl p hp)] at hw
  have hCtA : Ct ≤ A := by dsimp [A]; linarith [abs_nonneg Λ, show 0 ≤ Q2*K^(-c^2) by positivity]
  have h1A : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg Λ, show 0 ≤ Q2*K^(-c^2) by positivity]
  have hΛA : 2*|Λ| ≤ A := by dsimp [A]; linarith [abs_nonneg Λ, show 0 ≤ Q2*K^(-c^2) by positivity]
  have hQ2A : Q2*K^(-c^2) ≤ A := by dsimp [A]; linarith [abs_nonneg Λ]
  have hCtB : Ct ≤ B := by dsimp [B]; linarith
  have hCgB : Cg ≤ B := by dsimp [B]; linarith
  apply HM |p.1| |p.2| hU hV hVU (r p) (partialU R r p) (partialV R r p)
    (partialV R (partialV R r) p) (partialV R (partialV R (partialV R r)) p)
    (partialU R (partialV R r) p) (partialU R (partialV R (partialV R r)) p)
    (partialU R φ p) (partialV R φ p) (partialV R (partialV R φ) p)
    (partialV R (partialV R (partialV R φ)) p)
    (partialV R (partialU R φ) p) (partialV R (partialV R (partialU R φ)) p)
  · convert hr.1 using 1 <;> dsimp [δ'] <;> ring
  · exact hru.trans h1A
  · exact hrv.1.trans hCtA
  · exact hrv.2.1.trans (mul_le_mul_of_nonneg_right hCtA (by positivity))
  · exact hrv.2.2.1.trans (mul_le_mul_of_nonneg_right hCtA (by positivity))
  · exact hruv.trans (mul_le_mul_of_nonneg_right hΛA (by positivity))
  · exact hruvv.trans (mul_le_mul_of_nonneg_right hQ2A (by positivity))
  · exact hf.1.trans (mul_le_mul_of_nonneg_right hCtB (by positivity))
  · exact hfv.trans (mul_le_mul_of_nonneg_right hCgB (by positivity))
  · exact hfvv.trans (mul_le_mul_of_nonneg_right hCgB (by positivity))
  · exact hfvvv.trans (mul_le_mul_of_nonneg_right hCgB (by positivity))
  · exact hf.2.1.trans (mul_le_mul_of_nonneg_right hCtB (by positivity))
  · exact hf.2.2.trans (mul_le_mul_of_nonneg_right hCtB (by positivity))
  · linear_combination hw

end CriticalCollapse.Remainder
