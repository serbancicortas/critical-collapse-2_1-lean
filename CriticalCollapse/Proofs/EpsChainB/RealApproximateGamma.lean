module

public import CriticalCollapse.Proofs.EpsChainB.Approximate
public import CriticalCollapse.Proofs.Rii153.Estimate
public import CriticalCollapse.Proofs.Mixed204.ExpFactor

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData RiiX2

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.1 (T4), source L.1380–1382: the explicit approximate gamma
has a relative error with one cone cutoff and coefficient chosen before
epsilon, for real n_epsilon and either sign of c_epsilon. -/
theorem firstStrip_approximateGamma_uniform
    (c Λ : ℝ) (hc1 : c^2 < 1) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ eps ∈ Icc (0:ℝ) 1,
      let ce := cEps c eps
      3/4 ≤ ce^2 → ∀ uIn ∈ Ico (-U) 0, ∀ p ∈ regionII ce Λ uIn,
      ∃ e : ℝ, |e| ≤ C*|p.1|^(2-alphaC ce) ∧
        gammaA ce Λ p =
          ((4:ℝ)^(2*ce^2-1/2)*|p.2|^(ce^2)*|p.1|^(-ce^2) +
            |Λ|/(4*(ce^2+2))*|p.1|^2)⁻¹*(1+e) := by
  let b := 2-c^2*(c^2+1)
  let U := min 1 (b^(1/b))
  let C := 2/b+3/2
  have hb : 0 < b := by
    dsimp [b]
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < c^2+2 by positivity)]
  have hU : 0 < U := lt_min one_pos (Real.rpow_pos_of_pos hb _)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U,hU,C,hC,?_⟩
  intro eps heps ce ha uIn huIn p hp
  have hce : |ce| ≤ |c| := by
    change |(1-eps)*c| ≤ |c|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr heps.2)]
    exact mul_le_of_le_one_left (abs_nonneg c) (by linarith [heps.1])
  have hac : ce^2 ≤ c^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ce) (abs_nonneg c)).mpr hce
  have ha0 : 0 < ce^2 := by linarith
  have ha1 := hac.trans_lt hc1
  have hbβ : b ≤ 2-regionAlpha (ce^2) := by
    dsimp [b,regionAlpha]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hac) (show 0 ≤ c^2+ce^2+1 by positivity)]
  have hβ : 0 < 2-regionAlpha (ce^2) := hb.trans_le hbβ
  have hX : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hXU : |p.1| ≤ U := by rw [abs_of_neg hp.2.1]; linarith [hp.1,huIn.1]
  have hX1 := hXU.trans (min_le_left _ _)
  have hsmall : |p.1|^(2-regionAlpha (ce^2)) ≤ 2-regionAlpha (ce^2) := by
    calc
      _ ≤ |p.1|^b := Real.rpow_le_rpow_of_exponent_ge hX hX1 hbβ
      _ ≤ (b^(1/b))^b := Real.rpow_le_rpow hX.le (hXU.trans (min_le_right _ _)) hb.le
      _ = b := by rw [← Real.rpow_mul hb.le,one_div_mul_cancel hb.ne',Real.rpow_one]
      _ ≤ _ := hbβ
  have huc : p.1 ≤ curveU |Λ| (ce^2) p.2 :=
    ((CompRem183.mem_regionII_iff hΛ ha0 hp.2.2.2).mp hp).2
  have hg := Rii153.approxGammaAEstimate_pointwise (abs_pos.mpr hΛ.ne) ha0 ha1
    hp.2.2.2 huc hsmall
  let D := (4:ℝ)^(2*ce^2-1/2)*|p.2|^(ce^2)*|p.1|^(-ce^2) +
    |Λ|/(4*(ce^2+2))*|p.1|^2
  have hV : 0 < |p.2| := abs_pos.mpr hp.2.2.2.ne
  have hD : 0 < D := by dsimp [D]; positivity
  have hD' : Rii153.gammaLeadingDenom |Λ| (ce^2) p.1 p.2 = D := by
    dsimp [Rii153.gammaLeadingDenom,D]
    rw [div_eq_mul_inv,← Real.rpow_neg hX.le]
  have hγ : CriticalCollapse.gammaA ce Λ p = Rii153.gammaA |Λ| (ce^2) p :=
    Mixed204.gammaA_eq_rii hΛ.ne ha0 hp.2.2.2
  have hcoef : 2/(2-regionAlpha (ce^2))+3/(ce^2+2) ≤ C := by
    have h₁ := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num) hb hbβ
    have h₂ : 3/(ce^2+2) ≤ 3/2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith [sq_nonneg ce])
    exact add_le_add h₁ h₂
  rw [hD',← hγ] at hg
  refine ⟨gammaA ce Λ p*D-1,?_,?_⟩
  · exact hg.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
  · change gammaA ce Λ p = D⁻¹*(1+(gammaA ce Λ p*D-1))
    field_simp [hD.ne']
    ring

end CriticalCollapse.EpsChainB
