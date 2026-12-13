module

public import CriticalCollapse.Proofs.Prio8.ClippedBootstrapGeometry

@[expose] public section
namespace CriticalCollapse.Prio8
open Set Geom NCData Ria279 Riabc272 CentreExt GarfExact

/-- Graph node R63B-3, continuation geometry (RR-63B-STEPS L129):
the upper epsilon curve increases on the nonpositive incoming axis. -/
theorem r63b3_sourceCurve_mono (c Λ eps : ℝ) {u v : ℝ}
    (huv : u ≤ v) (hv : v ≤ 0) :
    vCurveEps c Λ eps u ≤ vCurveEps c Λ eps v := by
  have hu : u ≤ 0 := huv.trans hv
  have habs : |v| ≤ |u| := by rw [abs_of_nonpos hu,abs_of_nonpos hv]; linarith
  have ha : 0 ≤ alphaEps c eps := by unfold alphaEps; positivity
  have he : 0 ≤ 1+alphaEps c eps/(cEps c eps)^2 := by positivity
  have hpow := Real.rpow_le_rpow (abs_nonneg v) habs he
  have hm := mul_le_mul_of_nonneg_left hpow (show 0 ≤
    Real.rpow 4 (zEps c eps)*Real.rpow |Λ| (1/(cEps c eps)^2) from
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _))
  unfold vCurveEps
  nlinarith only [hm]

/-- Graph node R63B-3, mixed ambient domain (RR-63B-STEPS L129,
L162–166): the actual compact source region fits in a mixed domain with
strictly negative outgoing cap and nondegenerate cone width. Thus all
maximal-development pieces in this ambient domain remain in D0. -/
theorem r63b3_sourceRegion_negativeAmbient {uIn seam c Λ eps : ℝ}
    (hΛ : Λ < 0) (hseam : seam < 0) :
    ∃ X₂, seam < X₂ ∧ X₂ < 0 ∧
      regionIEps uIn seam c Λ eps ⊆ kM uIn seam X₂ ∧
      kM uIn seam X₂ ⊆ D0 ∧
      IsBPast (kM uIn seam X₂) (regionIEps uIn seam c Λ eps) := by
  have hcneg : vCurveEps c Λ eps seam < 0 := by
    have hK : 0 < Real.rpow 4 (zEps c eps)*Real.rpow |Λ| (1/(cEps c eps)^2) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
    have hP : 0 < |seam|^(1+alphaEps c eps/(cEps c eps)^2) :=
      Real.rpow_pos_of_pos (abs_pos.mpr hseam.ne) _
    unfold vCurveEps
    nlinarith only [mul_pos hK hP]
  let X₂ := max seam (vCurveEps c Λ eps seam)/2
  have hm : max seam (vCurveEps c Λ eps seam) < 0 := max_lt hseam hcneg
  have hX₂ : X₂ < 0 := by dsimp [X₂]; linarith only [hm]
  have hcap : max seam (vCurveEps c Λ eps seam) < X₂ := by dsimp [X₂]; linarith only [hm]
  have hsub : regionIEps uIn seam c Λ eps ⊆ kM uIn seam X₂ := by
    intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans
      ((r63b3_sourceCurve_mono c Λ eps hp.2.1 hseam.le).trans
        ((le_max_right _ _).trans hcap.le))⟩
  refine ⟨X₂,(le_max_left _ _).trans_lt hcap,hX₂,hsub,?_,hsub,?_⟩
  · exact fun p hp => ⟨hp.2.2.1,hp.2.2.2.trans_lt hX₂⟩
  · intro p hp q hqK hqp
    exact r63b3srcClipped_epsContainment7 hseam hp
      ⟨hqp.1,le_min hqK.2.2.1 hqK.2.1,hqp.2⟩

/-- Graph node R63B-3, maximal-domain continuity (RR-63B-STEPS
L162–166; F-RIA-2): restriction to the compact source target gives
continuous clipped truncated functionals on every backward-past
partial development in a negative mixed ambient domain. -/
theorem r63b3_continuationFunctionals {D : Set (ℝ × ℝ)} {k : ℕ}
    {Λ c ce uIn seam eps X₂ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hd : HasCenterData D (phiCenterLog ce) Ω r φ)
    (hD : IsBPast (kM uIn seam X₂) D) (hX₂ : X₂ < 0) (hseam : seam < 0) :
    ∀ i, ContinuousOn (clippedBootstrapQ ce seam D Ω r φ i)
      (D ∩ regionIEps uIn seam c Λ eps) := by
  have hD0 : D ⊆ D0 := fun p hp =>
    ⟨(hD.1 hp).2.2.1,(hD.1 hp).2.2.2.trans_lt hX₂⟩
  have hS : IsBPast (kM uIn seam X₂) (D ∩ regionIEps uIn seam c Λ eps) := by
    refine ⟨fun p hp => hD.1 hp.1,?_⟩
    intro p hp q hqK hqp
    exact ⟨hD.2 p hp.1 q hqK hqp,r63b3srcClipped_epsContainment7 hseam hp.2
      ⟨hqp.1,le_min hqK.2.2.1 hqK.2.1,hqp.2⟩⟩
  exact r63b3_clippedFunctionals_continuous_mixedPast hs hd inter_subset_left hD0 hS

end CriticalCollapse.Prio8
