module

public import CriticalCollapse.Proofs.GtCtFp172.Main

@[expose] public section
namespace CriticalCollapse.GtCtFp175
open Set Loc4 GtCt14 GtCore148

/--: Sigma(F), the centre-data solution, defined only on
its existence domain: the witness `h : ∃ X, X ∈ classUJ Λ F 0 δ` is an argument and
there is no default branch ( representation fix for `GtCore148.centreSigma`). -/
noncomputable def centreSigma' (Λ δ : ℝ) (F : ℝ → ℝ)
    (h : ∃ X : Triple, X ∈ classUJ Λ F 0 δ) : Triple :=
  Classical.choose h

/--: the map Theta, built from `centreSigma'` with its
existence witness (same body as `GtCore148.centreTheta`, no default branch). -/
noncomputable def centreTheta' (Λ δ : ℝ) (φd F : ℝ → ℝ)
    (h : ∃ X : Triple, X ∈ classUJ Λ F 0 δ) : ℝ → ℝ :=
  Abel.abelInverse δ (fun v => φd (centreConeRadius (centreSigma' Λ δ F h) v) -
    centreCorrection δ (centreSigma' Λ δ F h) v)

theorem centreSigma_eq_centreSigma' {Λ δ : ℝ} {F : ℝ → ℝ}
    (h : ∃ X : Triple, X ∈ classUJ Λ F 0 δ) :
    centreSigma Λ δ F = centreSigma' Λ δ F h := by
  classical
  simp only [centreSigma, centreSigma', dite_eq_left h]

theorem centreTheta_eq_centreTheta' {Λ δ : ℝ} {φd F : ℝ → ℝ}
    (h : ∃ X : Triple, X ∈ classUJ Λ F 0 δ) :
    centreTheta Λ δ φd F = centreTheta' Λ δ φd F h := by
  simp only [centreTheta, centreTheta', centreSigma_eq_centreSigma' h]

/-- Existence of Sigma(F) on the GT-CT-14 domain. -/
theorem sigmaExists {Λ δ M : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hM : 4*(1+|Λ|) ≤ M) (hδ : 0 < δ) (hsmall : δ ≤ delta14 M)
    (hF : ContDiffOn ℝ 2 F (Icc 0 δ))
    (hMF : 4*(1+|Λ|+fC2Norm 0 δ F^2) ≤ M) :
    ∃ X : Triple, X ∈ classUJ Λ F 0 δ :=
  ⟨centreSigma Λ δ F, gtCtFp_sigma_mem hΛ hM hδ hsmall hF hMF⟩

/-- Graph node GT-CT-FP, as amended by
; same hypotheses as `GtCtFp172.gtCtFp`, but every occurrence of
Sigma and Theta passes its existence witness (no zero default): with the parent Y datum
`phi_d in Y_alpha([0,R])` and the radius-image condition `rho_F([0,delta]) subset [0,R]`,
the cone trace formula holds, the cone data hold iff `F = Theta(F)`, and every class-UJ
competitor with cone data is `Sigma(G)` with `G = Theta(G)`. -/
theorem gtCtFp {Λ δ M α R : ℝ} {F φd : ℝ → ℝ}
    (hΛ : Λ < 0) (hM : 4*(1+|Λ|) ≤ M) (hδ : 0 < δ) (hsmall : δ ≤ delta14 M)
    (hF : ContDiffOn ℝ 2 F (Icc 0 δ))
    (hMF : 4*(1+|Λ|+fC2Norm 0 δ F^2) ≤ M)
    (hY : YClass.MemY α R φd)
    (himage : MapsTo
      (centreConeRadius (centreSigma' Λ δ F (sigmaExists hΛ hM hδ hsmall hF hMF)))
      (Icc 0 δ) (Icc 0 R)) :
    (∀ v ∈ Icc 0 δ,
      (centreSigma' Λ δ F (sigmaExists hΛ hM hδ hsmall hF hMF)).2.2 (v/2,v/2) =
      Gt13.centreField F (0,v) +
        centreCorrection δ (centreSigma' Λ δ F (sigmaExists hΛ hM hδ hsmall hF hMF)) v) ∧
    ((∀ v ∈ Icc 0 δ,
      (centreSigma' Λ δ F (sigmaExists hΛ hM hδ hsmall hF hMF)).2.2 (v/2,v/2) =
      φd (centreConeRadius (centreSigma' Λ δ F (sigmaExists hΛ hM hδ hsmall hF hMF)) v)) ↔
      EqOn F (centreTheta' Λ δ φd F (sigmaExists hΛ hM hδ hsmall hF hMF)) (Icc 0 δ)) ∧
    (∀ (G : ℝ → ℝ) (X : Triple) (hX : X ∈ classUJ Λ G 0 δ),
      (∀ v ∈ Icc 0 δ, X.2.2 (v/2,v/2) = φd (centreConeRadius X v)) →
      ContDiffOn ℝ 2 G (Icc 0 δ) ∧
      EqOn X.1 (centreSigma' Λ δ G ⟨X, hX⟩).1 (deltaJ 0 δ) ∧
      EqOn X.2.1 (centreSigma' Λ δ G ⟨X, hX⟩).2.1 (deltaJ 0 δ) ∧
      EqOn X.2.2 (centreSigma' Λ δ G ⟨X, hX⟩).2.2 (deltaJ 0 δ) ∧
      EqOn G (centreTheta' Λ δ φd G ⟨X, hX⟩) (Icc 0 δ)) := by
  have hex := sigmaExists hΛ hM hδ hsmall hF hMF
  have hs := centreSigma_eq_centreSigma' hex
  have ht := centreTheta_eq_centreTheta' (φd := φd) hex
  rw [← hs] at himage
  obtain ⟨h1, h2, h3⟩ := GtCtFp172.gtCtFp hΛ hM hδ hsmall hF hMF hY himage
  refine ⟨?_, ?_, ?_⟩
  · rw [← hs]; exact h1
  · rw [← hs, ← ht]; exact h2
  · intro G X hX hcone
    obtain ⟨a, b, c, d, e⟩ := h3 G X hX hcone
    rw [centreSigma_eq_centreSigma' ⟨X, hX⟩] at b c d
    rw [centreTheta_eq_centreTheta' (φd := φd) ⟨X, hX⟩] at e
    exact ⟨a, b, c, d, e⟩

end CriticalCollapse.GtCtFp175
