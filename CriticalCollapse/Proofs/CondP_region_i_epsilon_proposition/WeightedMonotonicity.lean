module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.WeightedNull

@[expose] public section

namespace CriticalCollapse.Cond

/-- The weighted double-null estimates allow an increase of the common positive constant. -/
theorem frozenWeightedNull_mono {c Λ uIn ε C C' : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hC : 0 < C) (hle : C ≤ C') (hε : 0 < ε)
    (hr : ∀ p ∈ regionIEpsSet c Λ uIn ε, 0 ≤ r p)
    (h : FrozenRegionIWeightedNull c Λ uIn ε C Ω r φ) :
    FrozenRegionIWeightedNull c Λ uIn ε C' Ω r φ := by
  intro p hp
  have hr₀ := hr p hp
  have huv : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp.2.2.1
  have hv : p.2 ≤ 0 := hp.2.2.2.trans (by unfold vCurve; exact neg_nonpos.mpr (by positivity))
  have hgap : 0 ≤ |p.1| - |p.2| := by
    rw [abs_of_nonpos (hp.2.2.1.trans hv), abs_of_nonpos hv]
    linarith
  have hInv : C'⁻¹ ≤ C⁻¹ := (inv_le_inv₀ (hC.trans_le hle) hC).mpr hle
  obtain ⟨hGamma, hGammaLo, hGammaHi, hRadius, hRadiusLo, hRadiusHi,
    hRadiusV, hRadiusVCrude, hRadiusU, hRadiusRefined, hEnergyBound,
    hLogGamma, hLapseLo, hLapseHi, hGammaWeightLo, hGammaWeightHi,
    hPhi, hPhiU, hPhiV, hLogLapseV, hLogLapseU, hLapseV, hRadiusUVV,
    hRadiusUUV, hRadiusVV, hRadiusUU, hPhiRefined, hPhiURefined, hPhiVRefined, hPhiUV,
    hLogLapseVRefined, hLapse, hPhiVV, hPhiUVV, hLogLapseUVV, hLogLapseVV, hLapseVV,
    hRadiusVVV, hSqrtRadiusPhi, hPhiVVV, hLogLapseVVV⟩ := h p hp
  refine ⟨hGamma.trans ?_, (mul_le_mul_of_nonneg_right hInv (abs_nonneg _)).trans hGammaLo,
    hGammaHi.trans ?_, hRadius.trans ?_,
    (mul_le_mul_of_nonneg_right hInv hgap).trans hRadiusLo, hRadiusHi.trans ?_,
    hRadiusV.trans ?_, hRadiusVCrude.trans ?_, hRadiusU.trans ?_, hRadiusRefined.trans ?_,
    hEnergyBound.trans ?_, hLogGamma.trans ?_,
    (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hLapseLo, hLapseHi.trans ?_,
    (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hGammaWeightLo, hGammaWeightHi.trans ?_,
    hPhi.trans ?_, hPhiU.trans ?_, hPhiV.trans ?_, hLogLapseV.trans ?_,
    hLogLapseU.trans ?_, hLapseV.trans ?_, hRadiusUVV.trans ?_, hRadiusUUV.trans ?_,
    hRadiusVV.trans ?_, hRadiusUU.trans ?_, hPhiRefined.trans ?_, hPhiURefined.trans ?_,
    hPhiVRefined.trans ?_, hPhiUV.trans ?_, hLogLapseVRefined.trans ?_, hLapse.trans ?_,
    hPhiVV.trans ?_, hPhiUVV.trans ?_, hLogLapseUVV.trans ?_, hLogLapseVV.trans ?_,
    hLapseVV.trans ?_, hRadiusVVV.trans ?_, fun ht => (hSqrtRadiusPhi ht).trans ?_,
    hPhiVVV.trans ?_, hLogLapseVVV.trans ?_⟩
  all_goals
    first
    | exact mul_le_mul_of_nonneg_right hle (by positivity)
    | split_ifs <;> gcongr <;> positivity
    | gcongr <;> positivity

end CriticalCollapse.Cond
