module

public import CriticalCollapse.Proofs.Ria279.Closure
public import CriticalCollapse.Proofs.Ria279.Singularity
public import CriticalCollapse.Proofs.Rij276.Jets
public import CriticalCollapse.Proofs.Rij276.SourceGeometry

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node P:main-proposition-region-i (arXiv v1 L.1118–1131,L1118):
preliminary comparisons, improved radius bounds and smoothness of the same
centre-data solution, with the landed explicit parameter constants. -/
theorem mainPropositionRegionI_geometry7 {c Λ uIn : ℝ} (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) ((4:ℝ)^zC c*|Λ|^(1/c^2)))
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ)
    (hdata : HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ) :
    let D := regionI c Λ uIn
    let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
    let γ := fun p => Ω p/partialV D r p
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D Ω r φ) ∧
    (∀ p ∈ D,
      |γ p-garfinkleGamma c p| ≤ |p.1|^((2-alphaC c)/2)*|garfinkleGamma c p| ∧
      (Real.exp 1)⁻¹*|garfinkleGamma c p| ≤ |γ p| ∧
      |γ p| ≤ Real.exp 1*|garfinkleGamma c p| ∧
      |r p-garfinkleR p| ≤ (1/2)*|p.1|^((2-alphaC c)/2)*|p.2-p.1| ∧
      (1/4)*(|p.1|-|p.2|) ≤ r p ∧ r p ≤ (3/4)*(|p.1|-|p.2|) ∧
      |partialV D r p-1/2| ≤ radiusConstant Λ (c^2)*(r p)^2*(|p.1|/|p.2|)^(c^2) ∧
      |partialV D r p-1/2| ≤ radiusConstant Λ (c^2)*K^(-c^2)*|p.1|^(2-alphaC c) ∧
      |partialU D r p+1/2| ≤ radiusConstant Λ (c^2)*
        min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) ∧
      |r p-garfinkleR p| ≤ radiusConstant Λ (c^2)*
        min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) := by
  intro D K γ
  have hd : 0 < c^2 := by linarith only [hc]
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have heD : D = regionK (c^2) K uIn := regionI_eq_regionK hd
  change IsDoubleNullSolution 2 Λ D Ω r φ at hs
  change HasCenterData D (phiCenterLog c) Ω r φ at hdata
  dsimp only [γ]
  rw [heD] at hs hdata ⊢
  let G := regionK (c^2) K uIn
  have hD0 : G ⊆ D0 := regionK_subset_D0 hK
  have hpos : ∀ p ∈ G, p.1 < p.2 → 0 < r p := by
    intro p hp hlt
    exact lt_of_le_of_ne (hdata.1 p hp).1 (fun he => hlt.ne ((hdata.1 p hp).2.mp he.symm))
  have hcentre : ∀ t, (t,t) ∈ G → r (t,t) = 0 ∧ partialV G r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  obtain ⟨hΩ,hr,hφ,_⟩ := regionI_jetsAndSmoothness hΛ hc hc1 hK huIn hcut hs hpos hcentre
  refine ⟨?_,?_⟩
  · intro k hk
    exact ⟨hk,hs.2.1,hΩ.of_le (by simp),hr.of_le (by simp),hφ.of_le (by simp),hs.2.2.2.2.2⟩
  have hRad := riaBc_global_radius_errors hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hComp := riaBc_global_comparisons hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hBoot := riaBc_global_bootstrap hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hCond := riaBc_threshold_conditions hΛ hc hc1 hK (abs_nonneg uIn) hcut
  intro p hp
  have hp0 := hD0 hp
  have hu : p.1 < 0 := hp.2.1
  have hv : p.2 < 0 := hp0.2
  have hR := hRad p hp
  have hC := hComp p hp
  have hγ : 0 < Ω p/partialV G r p := div_pos (hs.2.2.2.2.2.1 p hp) (by linarith [hR.1])
  have hGp : 0 < gamma c p := mul_pos (by norm_num) (garfExact_lapse_pos c p).1
  have hw := (Real.rpow_le_rpow (abs_nonneg p.1)
    (show |p.1| ≤ |uIn| by rw [abs_of_neg hu,abs_of_neg huIn]; linarith only [hp.1])
    (show 0 ≤ (2-c^2*(c^2+1))/2 by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1-c^2) (by positivity : 0 ≤ c^2+2)])).trans hCond.2.1
  have hLog := (hBoot p hp).2.1.trans
    (show (1/2)*|p.1|^((2-c^2*(c^2+1))/2) ≤ 1/2 by linarith only [hw])
  have hGamma := LocexRi184.preliminary_gamma hγ hGp hLog (by norm_num : (1/2:ℝ) ≤ 1)
  rw [abs_of_pos hγ,abs_of_pos hGp] at hGamma
  rw [LocexRi184.garfinkleGamma_eq c hp0,abs_of_pos hGp,abs_of_pos hγ]
  refine ⟨?_,hGamma.2.1,hGamma.2.2,?_,?_,?_,hR.2.2.2.2.2.2.1,?_,hR.2.2.2.2.2.2.2.1,?_⟩
  · simpa only [alphaC] using hC.1
  · change |r p-(p.2-p.1)/2| ≤ _
    simpa only [alphaC,div_eq_mul_inv,one_mul,mul_comm,mul_left_comm,mul_assoc,abs_of_nonneg (sub_nonneg.mpr hp0.1)] using (show |r p-(p.2-p.1)/2| ≤ ((p.2-p.1)/2)*|p.1|^((2-c^2*(c^2+1))/2) from hC.2.2.2.2.2.1)
  · rw [abs_of_neg hu,abs_of_neg hv]
    linarith only [hR.2.2.2.2.1]
  · rw [abs_of_neg hu,abs_of_neg hv]
    linarith only [hR.2.2.2.2.2.1]
  · simpa only [alphaC] using hC.2.2.2.2.2.2
  · exact hR.2.2.2.2.2.2.2.2

end CriticalCollapse.Ria279
