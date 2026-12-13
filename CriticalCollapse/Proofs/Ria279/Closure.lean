module

public import CriticalCollapse.Proofs.Ria279.Region
public import CriticalCollapse.Proofs.Ria279.Bridge

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272

/-- Graph node P:main-proposition-region-i#bootstrap-closure-I
(arXiv v1 L.1168–1174): existence on all of the frozen Region I,
the final scalar energy and log-gamma estimates, and two-sided comparisons
of squared lapse and gamma with |u/v|^(c^2). All constants and the initial
time threshold depend only on c and |Lambda|, before the solution is chosen.
The continuation argument is supplied by the landed RIA-BC theorem. -/
theorem mainPropositionRegionI_bootstrapClosureI (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ C > 0, ∃ m > 0, ∃ M > 0, ∃ U > 0,
      ∀ uIn ∈ Ico (-U) 0, ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ ∧
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ ∧
      ∀ p ∈ regionI c Λ uIn,
        energy (regionI c Λ uIn) (fun q => φ q-garfinklePhi c q) p ≤
          C*r p*|p.1|^(2-alphaC c+alphaC c*(1-c^2)/c^2) ∧
        |Real.log (Ω p/partialV (regionI c Λ uIn) r p)-Real.log (garfinkleGamma c p)| ≤
          C*|p.1|^(2-alphaC c) ∧
        m*(|p.1|/|p.2|)^(c^2) ≤ Ω p/partialV (regionI c Λ uIn) r p ∧
        Ω p/partialV (regionI c Λ uIn) r p ≤ M*(|p.1|/|p.2|)^(c^2) ∧
        m*(|p.1|/|p.2|)^(c^2) ≤ Ω p ∧
        Ω p ≤ M*(|p.1|/|p.2|)^(c^2) := by
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  have hd : 0 < c^2 := by linarith only [hc]
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  let C := max 1 (max (energyConstant Λ (c^2) K) (gammaConstant Λ (c^2) K))
  let m := (1/4)*Real.exp (-(1/2:ℝ))*2*(4:ℝ)^(-2*c^2)
  let M := 2*Real.exp (1/2)
  let U := bootstrapThreshold Λ (c^2) K
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hm : 0 < m := by dsimp [m]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hU : 0 < U := riaBc_threshold_positive hΛ hc hc1 hK
  have hCE : energyConstant Λ (c^2) K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCG : gammaConstant Λ (c^2) K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hC,m,hm,M,hM,U,hU,?_⟩
  intro uIn huIn
  have hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K := by
    rw [abs_of_neg huIn.2]
    linarith only [huIn.1]
  obtain ⟨Ω,r,φ,hs,hpos,hcentre,_⟩ := riaBc_exists_unique hΛ hc hc1 hK huIn.2 hcut
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hE := riaBc_global_bounds hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hG := riaBc_global_gamma hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hComp := riaBc_global_comparisons hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have heR : regionI c Λ uIn = regionK (c^2) K uIn := regionI_eq_regionK hd
  refine ⟨Ω,r,φ,by simpa only [heR] using hs,by simpa only [heR] using hdata,?_⟩
  intro p hp
  rw [heR] at hp ⊢
  have hp0 : p ∈ D0 := ⟨hp.2.2.1,hp.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have hD0 : regionK (c^2) K uIn ⊆ D0 := fun q hq =>
    ⟨hq.2.2.1,hq.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hq.2.1.ne) _)))⟩
  have hr0 := (hdata.1 p hp).1
  have hX : 0 ≤ (|p.1|/|p.2|)^(c^2) := by positivity
  have hE' := (hE p hp).2.1
  rw [regionI_finalEnergyExponent hd] at hE'
  have hCEp := mul_le_mul_of_nonneg_right hCE
    (show 0 ≤ r p*|p.1|^(2-alphaC c+alphaC c*(1-c^2)/c^2) by positivity)
  have hCGp := mul_le_mul_of_nonneg_right hCG (Real.rpow_nonneg (abs_nonneg p.1) (2-alphaC c))
  have hcomp := hComp p hp
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [improveA1_energy_frozen hD0 hp.2.2.1 (riaEs_region_triangle (sq_nonneg c) hK hp)]
    nlinarith only [hE',hCEp]
  · rw [LocexRi184.garfinkleGamma_eq c hp0]
    have hh := hG p hp
    change |Real.log (Ω p/partialV (regionK (c^2) K uIn) r p)-Real.log (gamma c p)| ≤
      C*|p.1|^(2-alphaC c)
    simpa only [alphaC] using hh.trans hCGp
  · have hh := hcomp.2.1
    have hcoef : m ≤ Real.exp (-(1/2:ℝ))*2*(4:ℝ)^(-2*c^2) := by
      dsimp [m]
      have hn : 0 ≤ Real.exp (-(1/2:ℝ))*2*(4:ℝ)^(-2*c^2) := by positivity
      nlinarith only [hn]
    exact (mul_le_mul_of_nonneg_right hcoef hX).trans (by nlinarith only [hh])
  · exact hcomp.2.2.1
  · exact hcomp.2.2.2.1
  · have hh := hcomp.2.2.2.2.1
    have hm := mul_le_mul_of_nonneg_right (Real.exp_pos (1/2)).le hX
    dsimp only [M]
    nlinarith only [hh,hm]

end CriticalCollapse.Ria279
