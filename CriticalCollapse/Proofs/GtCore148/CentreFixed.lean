module

public import CriticalCollapse.Proofs.GtCore148.CentreObjects
public import CriticalCollapse.Proofs.YClass.Defs

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set Loc4 GtCt14 Gt13 Abel

/-- Graph node GT-CT-FP: the Abel algebra
identifies prescribed cone data with fixed points, whenever the argument of
the source inverse is in its C1 domain. That domain condition is explicit in
this intermediate theorem, rather than silently treating the total inverse
formula as a right inverse on arbitrary functions. -/
theorem gtCtFp_fixed_iff_of_admissibleResidual {Λ δ : ℝ} {F φd : ℝ → ℝ}
    (hδ : 0 < δ) (hSigma : centreSigma Λ δ F ∈ classUJ Λ F 0 δ)
    (hres : ContDiffOn ℝ 1 (fun v =>
      φd (centreConeRadius (centreSigma Λ δ F) v)-centreCorrection δ (centreSigma Λ δ F) v)
      (Icc 0 δ)) :
    (∀ v ∈ Icc 0 δ, (centreSigma Λ δ F).2.2 (v/2,v/2) =
      φd (centreConeRadius (centreSigma Λ δ F) v)) ↔
    EqOn F (centreTheta Λ δ φd F) (Icc 0 δ) := by
  let g := fun v => φd (centreConeRadius (centreSigma Λ δ F) v)-
    centreCorrection δ (centreSigma Λ δ F) v
  have hinv := gt13_abelInversion hδ hres
  have hF := gtCtFp_centreTrace_regular hSigma
  constructor
  · intro hd
    apply hinv.2.2.2.2 F hF.continuousOn
    intro v hv
    have he := gtCtFp_coneTrace hδ hSigma v hv
    have hdata := hd v hv
    change centreField F (0,v) = g v
    dsimp [g]
    linarith only [he,hdata]
  · intro hfix v hv
    have he := gtCtFp_coneTrace hδ hSigma v hv
    have hp : (0,v) ∈ domainOfDependence (δ/2) :=
      ⟨le_rfl,hv.1,by linarith [hv.2]⟩
    have hAF := gt13_centreField_congr hfix hp
    have hi := hinv.2.2.2.1 hv
    change centreField (centreTheta Λ δ φd F) (0,v) = g v at hi
    have hg : centreField F (0,v) = g v := hAF.trans hi
    dsimp only [g] at hg
    linarith only [he,hg]

/-- Graph node GT-CT-FP: attaining the
cone data always implies the fixed-point equation. The inverse-domain
regularity is derived from the cone equation, even for an arbitrary datum. -/
theorem gtCtFp_attains_implies_fixed {Λ δ : ℝ} {F φd : ℝ → ℝ}
    (hδ : 0 < δ) (hSigma : centreSigma Λ δ F ∈ classUJ Λ F 0 δ)
    (hcone : ∀ v ∈ Icc 0 δ, (centreSigma Λ δ F).2.2 (v/2,v/2) =
      φd (centreConeRadius (centreSigma Λ δ F) v)) :
    EqOn F (centreTheta Λ δ φd F) (Icc 0 δ) := by
  have hF := gtCtFp_centreTrace_regular hSigma
  have hres : ContDiffOn ℝ 1 (fun v =>
      φd (centreConeRadius (centreSigma Λ δ F) v)-centreCorrection δ (centreSigma Λ δ F) v)
      (Icc 0 δ) :=
    ((gtCtFp_flatCone_regular hδ hF).of_le (by norm_num)).congr (fun v hv => by
      have ht := gtCtFp_coneTrace hδ hSigma v hv
      have hd := hcone v hv
      linarith only [ht,hd])
  exact (gtCtFp_fixed_iff_of_admissibleResidual hδ hSigma hres).mp hcone

/-- Graph node GT-CT-FP: the
inverse-domain condition follows from C1 prescribed cone data and the proved
C2 correction. This isolates the source data-typing obligation. -/
theorem gtCtFp_residual_regular {Λ δ : ℝ} {F φd : ℝ → ℝ}
    (hδ : 0 < δ) (hSigma : centreSigma Λ δ F ∈ classUJ Λ F 0 δ)
    (hdata : ContDiffOn ℝ 1 (fun v => φd (centreConeRadius (centreSigma Λ δ F) v)) (Icc 0 δ)) :
    ContDiffOn ℝ 1 (fun v => φd (centreConeRadius (centreSigma Λ δ F) v)-
      centreCorrection δ (centreSigma Λ δ F) v) (Icc 0 δ) :=
  hdata.sub ((gtCtFp_correction_regular hδ hSigma).of_le (by norm_num))

/-- Graph node GT-CT-FP: the parent
source's Y datum is C1 after pullback by the C3 cone radius, provided that
radius stays in the datum's interval. No global differentiability is assumed. -/
theorem gtCtFp_coneData_regular_of_memY {Λ δ α R : ℝ} {F φd : ℝ → ℝ}
    (hSigma : centreSigma Λ δ F ∈ classUJ Λ F 0 δ)
    (hY : YClass.MemY α R φd)
    (himage : MapsTo (centreConeRadius (centreSigma Λ δ F)) (Icc 0 δ) (Icc 0 R)) :
    ContDiffOn ℝ 1 (fun v => φd (centreConeRadius (centreSigma Λ δ F) v)) (Icc 0 δ) := by
  have hm : MapsTo (fun v : ℝ => (v/2,v/2)) (Icc 0 δ) (deltaJ 0 δ) := by
    intro v hv
    exact ⟨by linarith [hv.1],by linarith [hv.2],by simp,by linarith [hv.2]⟩
  have hr : ContDiffOn ℝ 3 (centreConeRadius (centreSigma Λ δ F)) (Icc 0 δ) :=
    hSigma.1.comp ((contDiffOn_id.div_const 2).prodMk (contDiffOn_id.div_const 2)) hm
  exact (hY.1.of_le (by norm_num)).comp (hr.of_le (by norm_num)) himage

/-- Graph node GT-CT-FP: a classical
competitor with prescribed cone data has C2 centre trace F,
equals Sigma(F), and F is a fixed point of Theta. No extra data regularity is needed for this direction. -/
theorem gtCtFp_converse {Λ δ : ℝ} {F φd : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hX : X ∈ classUJ Λ F 0 δ)
    (hcone : ∀ v ∈ Icc 0 δ, X.2.2 (v/2,v/2) = φd (centreConeRadius X v)) :
    ContDiffOn ℝ 2 F (Icc 0 δ) ∧
    EqOn X.1 (centreSigma Λ δ F).1 (deltaJ 0 δ) ∧
    EqOn X.2.1 (centreSigma Λ δ F).2.1 (deltaJ 0 δ) ∧
    EqOn X.2.2 (centreSigma Λ δ F).2.2 (deltaJ 0 δ) ∧
    EqOn F (centreTheta Λ δ φd F) (Icc 0 δ) := by
  obtain ⟨hF,hr,hw,hφ⟩ := gtCtFp_converse_identification hδ hX
  have hSigma := gtCtFp_sigma_mem_of_exists ⟨X,hX⟩
  have hpoint : ∀ v ∈ Icc 0 δ, (v/2,v/2) ∈ deltaJ 0 δ := by
    intro v hv
    exact ⟨by linarith [hv.1],by linarith [hv.2],by simp,by linarith [hv.2]⟩
  have hrad : EqOn (centreConeRadius X) (centreConeRadius (centreSigma Λ δ F)) (Icc 0 δ) :=
    fun v hv => hr (hpoint v hv)
  refine ⟨hF,hr,hw,hφ,gtCtFp_attains_implies_fixed hδ hSigma ?_⟩
  intro v hv
  rw [← hφ (hpoint v hv),hcone v hv,hrad hv]

end CriticalCollapse.GtCore148
