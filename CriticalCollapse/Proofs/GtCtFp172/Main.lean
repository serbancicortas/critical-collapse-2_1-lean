module

public import CriticalCollapse.Proofs.GtCore148.CentreAdmissibility

@[expose] public section
namespace CriticalCollapse.GtCtFp172
open Set Loc4 GtCt14 GtCore148

/-- Graph node GT-CT-FP, as amended by
: with the parent Y datum `phi_d in Y_alpha([0,R])` and the
radius-image condition `rho_F([0,delta]) subset [0,R]` (L.526-529) in place of
`delta <= R`, the cone trace formula holds, the cone data hold iff `F = Theta(F)`,
and every class-UJ competitor with cone data is `Sigma(G)` with `G = Theta(G)`. -/
theorem gtCtFp {Λ δ M α R : ℝ} {F φd : ℝ → ℝ}
    (hΛ : Λ < 0) (hM : 4*(1+|Λ|) ≤ M) (hδ : 0 < δ) (hsmall : δ ≤ delta14 M)
    (hF : ContDiffOn ℝ 2 F (Icc 0 δ))
    (hMF : 4*(1+|Λ|+fC2Norm 0 δ F^2) ≤ M)
    (hY : YClass.MemY α R φd)
    (himage : MapsTo (centreConeRadius (centreSigma Λ δ F)) (Icc 0 δ) (Icc 0 R)) :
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
  have hdata := gtCtFp_coneData_regular_of_memY hSigma hY himage
  exact ⟨gtCtFp_coneTrace hδ hSigma,
    gtCtFp_fixed_iff_of_admissibleResidual hδ hSigma (gtCtFp_residual_regular hδ hSigma hdata),
    fun _ _ hX hcone => gtCtFp_converse hδ hX hcone⟩

end CriticalCollapse.GtCtFp172
