module

public import CriticalCollapse.Proofs.GtCore148.CentreFixed

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set Loc4 GtCt14

/-- Graph node GT-CT-FP: the GT-CT-14
smallness threshold makes the cone radius lie between zero and v, so it
stays in the original datum interval whenever delta does. -/
theorem gtCtFp_coneRadius_mapsTo {Λ δ M R : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hM : 4*(1+|Λ|) ≤ M) (hδ : 0 < δ) (hsmall : δ ≤ delta14 M)
    (hF : ContDiffOn ℝ 2 F (Icc 0 δ))
    (hMF : 4*(1+|Λ|+fC2Norm 0 δ F^2) ≤ M) (hδR : δ ≤ R) :
    MapsTo (centreConeRadius (centreSigma Λ δ F)) (Icc 0 δ) (Icc 0 R) := by
  obtain ⟨S,hS,-⟩ := (GtCt14e.gtCt14 Λ hΛ M hM).2.2 0 δ hδ hsmall
  have hF' : ContDiffOn ℝ 2 F (Icc 0 (0+δ)) := by simpa only [zero_add] using hF
  have hpS := hS F hF' hMF
  have hSigma := gtCtFp_sigma_mem hΛ hM hδ hsmall hF hMF
  have he := (GtCt14.gtCt14_uniqueness hδ hSigma hpS.2.2.1).1
  have hM4 : 4 ≤ M := by nlinarith [abs_nonneg Λ]
  have hmδ := (delta14_properties hM4 hsmall).2.1
  have hδ1 : δ ≤ 1 := by nlinarith
  have hmδ2 : M*δ^2 ≤ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hmδ hδ.le]
  have hfac : 1+M*δ^2/4 ≤ 2 := by linarith
  intro v hv
  have hp : (v/2,v/2) ∈ deltaJ 0 δ :=
    ⟨by linarith [hv.1],by linarith [hv.2],by simp,by linarith [hv.2]⟩
  change 0 ≤ (centreSigma Λ δ F).1 (v/2,v/2) ∧ (centreSigma Λ δ F).1 (v/2,v/2) ≤ R
  rw [he hp]
  have hlo := hpS.2.2.2.2.2 _ hp
  have hhi := ball_radius_abs hδ hpS.1 hp
  constructor
  · linarith [hv.1]
  · calc (S F).1 (v/2,v/2) ≤ |(S F).1 (v/2,v/2)| := le_abs_self _
         _ ≤ (1+M*δ^2/4)*(v/2) := hhi
         _ ≤ 2*(v/2) := mul_le_mul_of_nonneg_right hfac (by linarith [hv.1])
         _ = v := by ring
         _ ≤ R := hv.2.trans hδR

/-- Graph node GT-CT-FP,
source-parent specialization: for the parent's Y datum, every inverse-domain
and radius-image condition is discharged. This is not asserted as the bare
node owner: its explicit Y premise is present in CT L.503 but omitted from
that node block. The clauses are stated directly, in source order. -/
theorem gtCtFp_in_parentSetting {Λ δ M α R : ℝ} {F φd : ℝ → ℝ}
    (hΛ : Λ < 0) (hM : 4*(1+|Λ|) ≤ M) (hδ : 0 < δ) (hsmall : δ ≤ delta14 M)
    (hF : ContDiffOn ℝ 2 F (Icc 0 δ))
    (hMF : 4*(1+|Λ|+fC2Norm 0 δ F^2) ≤ M)
    (hY : YClass.MemY α R φd) (hδR : δ ≤ R) :
    (∀ v ∈ Icc 0 δ, (centreSigma Λ δ F).2.2 (v/2,v/2) =
      Gt13.centreField F (0,v)+centreCorrection δ (centreSigma Λ δ F) v) ∧
    ((∀ v ∈ Icc 0 δ, (centreSigma Λ δ F).2.2 (v/2,v/2) =
      φd (centreConeRadius (centreSigma Λ δ F) v)) ↔ EqOn F (centreTheta Λ δ φd F) (Icc 0 δ)) ∧
    (∀ (G : ℝ → ℝ) (X : Triple), X ∈ classUJ Λ G 0 δ →
      (∀ v ∈ Icc 0 δ, X.2.2 (v/2,v/2) = φd (centreConeRadius X v)) →
      ContDiffOn ℝ 2 G (Icc 0 δ) ∧
      EqOn X.1 (centreSigma Λ δ G).1 (deltaJ 0 δ) ∧
      EqOn X.2.1 (centreSigma Λ δ G).2.1 (deltaJ 0 δ) ∧
      EqOn X.2.2 (centreSigma Λ δ G).2.2 (deltaJ 0 δ) ∧
      EqOn G (centreTheta Λ δ φd G) (Icc 0 δ)) := by
  have hSigma := gtCtFp_sigma_mem hΛ hM hδ hsmall hF hMF
  have himage := gtCtFp_coneRadius_mapsTo hΛ hM hδ hsmall hF hMF hδR
  have hdata := gtCtFp_coneData_regular_of_memY hSigma hY himage
  exact ⟨gtCtFp_coneTrace hδ hSigma,
    gtCtFp_fixed_iff_of_admissibleResidual hδ hSigma (gtCtFp_residual_regular hδ hSigma hdata),
    fun _ _ hX hcone => gtCtFp_converse hδ hX hcone⟩

end CriticalCollapse.GtCore148
