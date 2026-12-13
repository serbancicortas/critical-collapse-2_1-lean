module

public import CriticalCollapse.Proofs.Bpx292.ConeMatch
public import CriticalCollapse.Proofs.C3xCont212.RectangleData
public import CriticalCollapse.Proofs.Slab266.Edges

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology GtCore148

/-- BP-EXIST-lam, steps 1-2: the landed
thin-strip theorem, applied to the background trace and the constructed
outgoing data, supplies a positive-width classical C³ Goursat solution for
every real perturbation parameter. The width may depend on that parameter. -/
theorem bpExistLam_strip {Λ R vStar : ℝ} (hv : 0 < vStar) (hvr : vStar < 2 * R)
    {φ₀ : ℝ → ℝ} (hφ₀ : ContDiffOn ℝ 3 φ₀ (Icc 0 R))
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀ : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar}) (lam : ℝ) :
    ∃ v0 ∈ Ioo (vStar / 2) vStar, ∃ η ∈ Ioo 0 v0,
      ∃ ΩS rS φS : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (Icc 0 η ×ˢ Icc v0 (2 * R)) ΩS rS φS ∧
        (∀ p ∈ Icc 0 η ×ˢ Icc v0 (2 * R), v0 / 4 ≤ rS p) ∧
        (∀ v ∈ Icc v0 (2 * R), ΩS (0, v) = Real.exp (coneLogLapse R (phiLam φ₀ vStar lam) v) ∧
          rS (0, v) = v / 2 ∧ φS (0, v) = phiLam φ₀ vStar lam (v / 2)) ∧
        (∀ u ∈ Icc 0 η, ΩS (u, v0) = Ω0 (u, v0) ∧ rS (u, v0) = r0 (u, v0) ∧
          φS (u, v0) = φ0Dev (u, v0)) := by
  let v0 := 3 * vStar / 4
  let η0 := vStar / 4
  have hv0 : 0 < v0 := by dsimp [v0]; linarith
  have hη0 : 0 < η0 := by dsimp [η0]; linarith
  have hsep : η0 < v0 := by dsimp [η0, v0]; linarith
  have hv0v : v0 < vStar := by dsimp [v0]; linarith
  have hv0top : v0 < 2 * R := hv0v.trans hvr
  have hline : ∀ u ∈ Icc 0 η0, (u, v0) ∈ D₀ := by
    intro u hu
    rw [hD₀Dom]
    exact ⟨⟨hu.1, hu.2.trans hsep.le, hv0top.le⟩, hu.2.trans_lt (hsep.trans hv0v)⟩
  let XB : ℝ → ℝ × ℝ × ℝ := fun u => (r0 (u, v0), Real.log (Ω0 (u, v0)), φ0Dev (u, v0))
  let XL := coneGoursatData R (phiLam φ₀ vStar lam)
  obtain ⟨hXB, hrB, hRayB⟩ := Slab266.gtContSlab_edgeDataU hD₀.2.2.2.2.2.1
    (uniqueDiffOn_Icc hη0) hline
  obtain ⟨hXL, hrL, hRayL⟩ := bpExistLam_coneData hD₀.1
    (bpReg_members_of_inputs hv hvr hφ₀ lam)
  have hsub : Icc v0 (2 * R) ⊆ Icc 0 (2 * R) := Icc_subset_Icc_left hv0.le
  have hRayLs : ∀ v ∈ Icc v0 (2 * R), edgeRay (Icc v0 (2 * R)) XL v = 0 := by
    intro v hvI
    exact (C3xCont212.gtContR0_edgeRay_restrict hsub (uniqueDiffOn_Icc hv0top)
      (uniqueDiffOn_Icc (by linarith : 0 < 2 * R)) (hXL.of_le (by norm_num)) hvI).trans
      (hRayL v (hsub hvI))
  have hcorner : XB 0 = XL v0 :=
    (bpExistLam_coneData_agrees hv hvr hφ₀ hD₀ lam ⟨hv0.le, hv0v.le⟩).symm
  have hrad : ∀ v ∈ Icc v0 (2 * R), 2 * (v0 / 4) ≤ (XL v).1 := by
    intro v hvI
    dsimp [XL, coneGoursatData]
    linarith [hvI.1]
  have huI : uIcc 0 η0 = Icc 0 η0 := uIcc_of_le hη0.le
  have hvI : uIcc v0 (2 * R) = Icc v0 (2 * R) := uIcc_of_le hv0top.le
  obtain ⟨η, hηI, hηne, Y, hY, hYpos, hYL, hYB⟩ :=
    C3xCont212.gtContR0_orientedStrip (Λ := Λ) (r₀ := v0 / 4)
      (u₀ := 0) (u₁ := η0) (v₀ := v0) (v₁ := 2 * R) hη0.ne hv0top.ne
      (by norm_num : 2 ≤ 3) (by positivity)
      (huI ▸ hXB) (hvI ▸ hXL.mono hsub) (huI ▸ hrB) (hvI ▸ hrL.mono hsub)
      (huI ▸ hRayB) (hvI ▸ hRayLs) hcorner (hvI ▸ hrad)
  rw [huI] at hηI
  have hη : 0 < η := lt_of_le_of_ne hηI.1 (Ne.symm hηne)
  have hηsep : η < v0 := hηI.2.trans_lt hsep
  have hηUI : uIcc 0 η = Icc 0 η := uIcc_of_le hη.le
  simp only [hηUI, hvI] at hY hYpos hYL hYB
  refine ⟨v0, ⟨by dsimp [v0]; linarith, hv0v⟩, η, ⟨hη, hηsep⟩,
    (fun p => Real.exp (Y p).2.1), (fun p => (Y p).1), (fun p => (Y p).2.2),
    hY, hYpos, ?_, ?_⟩
  · intro v hvI'
    simp [hYL v hvI', XL, coneGoursatData]
  · intro u hu
    have hup : (u, v0) ∈ D₀ := hline u ⟨hu.1, hu.2.trans hηI.2⟩
    have hΩ := hD₀.2.2.2.2.2.1.2.2.2.2.2.1 _ hup
    simp [hYB u hu, XB, Real.exp_log hΩ]

end CriticalCollapse.Bpx292
