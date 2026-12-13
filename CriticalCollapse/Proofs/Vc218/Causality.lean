module

public import CriticalCollapse.Proofs.C3xCont212.Causality

@[expose] public section
namespace CriticalCollapse.Vc218
open Set Loc4 GtCt14 Abel ReadyD179 C3xCont212

/-- : Sigma at the arbitrary
vertex t₀ on a positive interval, with its existence witness and no default branch. -/
noncomputable def centreSigma (Λ t₀ δ : ℝ) (F : ℝ → ℝ)
    (_hδ : 0 < δ) (h : ∃ X : Triple, X ∈ classUJ Λ F t₀ δ) : Triple :=
  Classical.choose h

/--: Theta on a positive interval at vertex t₀ is the translated
Abel inverse of cone datum composed with the radius, minus the scalar correction trace. -/
noncomputable def centreTheta (Λ t₀ δ : ℝ) (φc F : ℝ → ℝ)
    (hδ : 0 < δ) (h : ∃ X : Triple, X ∈ classUJ Λ F t₀ δ) : ℝ → ℝ :=
  Flat.flatConeInverse t₀ δ (fun v =>
    φc (coneRadius t₀ (centreSigma Λ t₀ δ F hδ h) v) -
      coneCorrection t₀ δ (centreSigma Λ t₀ δ F hδ h) v)

/-- Graph node CTX-VC#causality: every pinned
ball datum has its centre solution at the arbitrary vertex t₀. -/
theorem ctxVc_sigmaExists {Λ t₀ η δ : ℝ} {F G : ℝ → ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hηδ : η ≤ δ)
    (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    (hGnorm : fC2Norm t₀ δ G ≤ kappa2 t₀ η F + 1)
    (hwidth : δ ≤ delta14 (bigM2 Λ (kappa2 t₀ η F + 1))) :
    ∃ Y : Triple, Y ∈ classUJ Λ G t₀ δ := by
  have hκ : 1 ≤ kappa2 t₀ η F := le_max_left _ _
  have hG0 := fC2Norm_nonneg t₀ δ G
  have hMF : 4*(1+|Λ|+fC2Norm t₀ δ G^2) ≤ bigM2 Λ (kappa2 t₀ η F + 1) := by
    have hsq : fC2Norm t₀ δ G^2 ≤ (kappa2 t₀ η F + 1)^2 := by gcongr
    dsimp [bigM2]; linarith
  obtain ⟨⟨Y,_,_,hY,_⟩,_⟩ := Uc196.ggUcr hΛ (hη.trans_le hηδ) hG _ hMF hwidth
  exact ⟨Y,hY⟩

/-- Graph node CTX-VC#causality (SWEEP2 section 6): at
any vertex t₀, the pinned solution has the old radius and correction traces,
agrees with X on the closed old triangle, X equals Sigma(F), and Theta(G)=F
on the closed old interval. Sigma and Theta carry their existence witnesses. -/
theorem ctxVc_causality_theta {Λ t₀ η δ : ℝ} {F G φc : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hη : 0 < η) (hηδ : η ≤ δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+η)))
    (hX : X ∈ classUJ Λ F t₀ η)
    (hcone : ∀ v ∈ Icc t₀ (t₀+η),
      X.2.2 ((v-t₀)/2,(t₀+v)/2) = φc (coneRadius t₀ X v))
    (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    (hGnorm : fC2Norm t₀ δ G ≤ kappa2 t₀ η F + 1)
    (hpin : EqOn G F (Icc t₀ (t₀+η)))
    (hwidth : δ ≤ delta14 (bigM2 Λ (kappa2 t₀ η F + 1))) :
    EqOn (coneRadius t₀
        (centreSigma Λ t₀ δ G (hη.trans_le hηδ)
          (ctxVc_sigmaExists hΛ hη hηδ hG hGnorm hwidth)))
      (coneRadius t₀ X) (Icc t₀ (t₀+η)) ∧
    EqOn (coneCorrection t₀ δ
        (centreSigma Λ t₀ δ G (hη.trans_le hηδ)
          (ctxVc_sigmaExists hΛ hη hηδ hG hGnorm hwidth)))
      (coneCorrection t₀ η X) (Icc t₀ (t₀+η)) ∧
    (EqOn (centreSigma Λ t₀ δ G (hη.trans_le hηδ)
        (ctxVc_sigmaExists hΛ hη hηδ hG hGnorm hwidth)).1
        X.1 (deltaJ t₀ η) ∧
      EqOn (centreSigma Λ t₀ δ G (hη.trans_le hηδ)
        (ctxVc_sigmaExists hΛ hη hηδ hG hGnorm hwidth)).2.1
        X.2.1 (deltaJ t₀ η) ∧
      EqOn (centreSigma Λ t₀ δ G (hη.trans_le hηδ)
        (ctxVc_sigmaExists hΛ hη hηδ hG hGnorm hwidth)).2.2
        X.2.2 (deltaJ t₀ η)) ∧
    (EqOn X.1 (centreSigma Λ t₀ η F hη ⟨X,hX⟩).1 (deltaJ t₀ η) ∧
      EqOn X.2.1 (centreSigma Λ t₀ η F hη ⟨X,hX⟩).2.1 (deltaJ t₀ η) ∧
      EqOn X.2.2 (centreSigma Λ t₀ η F hη ⟨X,hX⟩).2.2 (deltaJ t₀ η)) ∧
    EqOn (centreTheta Λ t₀ δ φc G (hη.trans_le hηδ)
      (ctxVc_sigmaExists hΛ hη hηδ hG hGnorm hwidth)) F
      (Icc t₀ (t₀+η)) := by
  let h := ctxVc_sigmaExists hΛ hη hηδ hG hGnorm hwidth
  have hY : centreSigma Λ t₀ δ G (hη.trans_le hηδ) h ∈ classUJ Λ G t₀ δ :=
    Classical.choose_spec h
  obtain ⟨hr,hK,heq,hθ⟩ := C3xCont212.ctxVc_causality
    hΛ hη hηδ hF hpin hwidth hX hY hcone
  have hSF : centreSigma Λ t₀ η F hη ⟨X,hX⟩ ∈ classUJ Λ F t₀ η :=
    Classical.choose_spec ⟨X,hX⟩
  have hXS := C3xCont212.ctxVc_restriction hΛ hη le_rfl hF
    (fun _ _ => rfl) (hηδ.trans hwidth) hX hSF
  exact ⟨hr,hK,heq,⟨hXS.1.symm,hXS.2.1.symm,hXS.2.2.symm⟩,hθ⟩

end CriticalCollapse.Vc218
