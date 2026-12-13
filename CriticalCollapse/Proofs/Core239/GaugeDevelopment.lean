module

public import CriticalCollapse.Proofs.Core239.GaugeModel
public import CriticalCollapse.Model.IsDevelopment

@[expose] public section
namespace CriticalCollapse.Core239
open Set CentreExt DoubleNull Gt05b GAb1 C3Gauge

/-- Graph node CTX-VC, uniqueness bridge (653,
791): cone-radius normalization turns a C² regular-centre solution
with area-radius scalar datum into the frozen model development
required by GT-19, on its entire closed triangle. -/
theorem ctxVc_modelDevelopment {Λ b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    {ψ : ℝ → ℝ} (hΛ : Λ < 0) (hb : 0 < b)
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle 0 b) Ω r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle 0 b) centerLine Ω r)
    (hcone : ∀ v ∈ Icc 0 b, φ (0, v) = ψ (r (0, v))) :
    let h := fun s => 2 * r (0, s)
    let hi := Function.invFunOn h (Icc 0 b)
    let Dm := (fun p : ℝ × ℝ => (h p.1, h p.2)) '' centreTriangle 0 b
    let rm := fun p : ℝ × ℝ => r (hi p.1, hi p.2)
    let φm := fun p : ℝ × ℝ => φ (hi p.1, hi p.2)
    let Ωm := fun p : ℝ × ℝ => Ω (hi p.1, hi p.2) /
      (derivWithin h (Icc 0 b) (hi p.1) * derivWithin h (Icc 0 b) (hi p.2))
    IsDevelopment 2 Λ (h b / 2) ψ Dm Ωm rm φm := by
  dsimp only
  let h : ℝ → ℝ := fun s => 2 * r (0, s)
  let hi := Function.invFunOn h (Icc 0 b)
  let Dm := (fun p : ℝ × ℝ => (h p.1, h p.2)) '' centreTriangle 0 b
  let rm := fun p : ℝ × ℝ => r (hi p.1, hi p.2)
  let φm := fun p : ℝ × ℝ => φ (hi p.1, hi p.2)
  let Ωm := fun p : ℝ × ℝ => Ω (hi p.1, hi p.2) /
    (derivWithin h (Icc 0 b) (hi p.1) * derivWithin h (Icc 0 b) (hi p.2))
  change IsDevelopment 2 Λ (h b / 2) ψ Dm Ωm rm φm
  obtain ⟨_, _, hdif, h0, hD, hsol, hRC, hrcone⟩ := ctxVc_modelGauge hΛ hb hs hc
  change IsIncrDiffeoOn 3 h hi (Icc 0 b) (h '' Icc 0 b) at hdif
  change h 0 = 0 at h0
  change Dm = centreTriangle 0 (h b) at hD
  change IsDoubleNullSolution 2 Λ Dm Ωm rm φm at hsol
  change HasRegularCentreOn Λ Dm centerLine Ωm rm at hRC
  change ∀ v ∈ h '' Icc 0 b, rm (0, v) = v / 2 at hrcone
  have hh : 0 < h b := by
    rw [← h0]
    exact hdif.strictMonoOn ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb
  have hDom : Dm = domainOfDependence (h b / 2) := by
    rw [hD]
    ext p
    simp only [centreTriangle, domainOfDependence, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨ha, hab, hb'⟩ <;> exact ⟨ha, hab, by linarith⟩
  have hi0 : hi 0 = 0 := by
    simpa only [h0] using hdif.leftInvOn (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb.le⟩)
  refine ⟨by positivity, by rw [hDom], ⟨univ, isOpen_univ, by simp [hDom]⟩,
    ?_, ?_, hsol, ?_, ?_, ?_⟩
  · intro p hp q hq _ _
    rwa [hDom]
  · intro p hp
    rw [hDom]
    exact ⟨by rw [hp.1], by rw [hp.1]; exact hp.2.1, hp.2.2⟩
  · intro p hp
    by_cases he : p ∈ centerLine
    · exact ⟨(hRC.1 p ⟨hp, he⟩).ge, ⟨fun _ => he, fun _ => hRC.1 p ⟨hp, he⟩⟩⟩
    · have hrp := hRC.2.1 p ⟨hp, he⟩
      exact ⟨hrp.le, ⟨fun hz => False.elim (hrp.ne' hz), fun hh => False.elim (he hh)⟩⟩
  · intro p hp he
    exact hRC.2.2 p ⟨hp, he⟩
  · intro p hp
    have hv : p.2 ∈ h '' Icc 0 b := by
      have him := hdif.contDiffOn.continuousOn.image_Icc_of_monotoneOn hb.le hdif.strictMonoOn.monotoneOn
      rw [h0] at him
      rw [him]
      exact ⟨hp.2.1, by linarith [hp.2.2]⟩
    have hhi := hdif.mapsTo_inv hv
    have hrad := hrcone p.2 hv
    have hscalar := hcone (hi p.2) hhi
    have hep : p = (0, p.2) := Prod.ext hp.1 rfl
    rw [hep]
    refine ⟨hrad, ?_⟩
    change φ (hi 0, hi p.2) = ψ (p.2 / 2)
    rw [hi0, hscalar]
    change r (hi 0, hi p.2) = p.2 / 2 at hrad
    exact congrArg ψ (by simpa only [hi0] using hrad)

end CriticalCollapse.Core239
