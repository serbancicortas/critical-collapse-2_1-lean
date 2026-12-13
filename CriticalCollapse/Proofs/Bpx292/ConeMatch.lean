module

public import CriticalCollapse.Proofs.Bpx292.ConeData
public import CriticalCollapse.Proofs.Gt06b.GT06

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology

/-- BP-EXIST-lam, steps 1 and 3: the
within-domain derivatives of the unchanged data agree up to the cutoff,
including the cutoff itself. -/
theorem bpExistLam_dataDerivative_agrees {R vStar : ℝ} (hv : 0 < vStar)
    (hvr : vStar < 2 * R) {φ₀ : ℝ → ℝ}
    (hφ₀ : ContDiffOn ℝ 3 φ₀ (Icc 0 R)) (lam : ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 (vStar / 2)) :
    derivWithin (phiLam φ₀ vStar lam) (Icc 0 R) x = derivWithin φ₀ (Icc 0 R) x := by
  have hR : 0 < R := by linarith
  have hρ : 0 < vStar / 2 := by linarith
  have hsub : Icc 0 (vStar / 2) ⊆ Icc 0 R := Icc_subset_Icc_right (by linarith)
  have hdata : EqOn (phiLam φ₀ vStar lam) φ₀ (Icc 0 (vStar / 2)) := by
    intro y hy
    simp [phiLam, Chi.profile_eq_zero_of_le 5 hy.2]
  have hφ := bpReg_members_of_inputs hv hvr hφ₀ lam
  rw [← derivWithin_subset hsub (uniqueDiffOn_Icc hρ x hx)
      (hφ.differentiableOn (by norm_num) x (hsub hx)),
    derivWithin_congr hdata (hdata hx),
    derivWithin_subset hsub (uniqueDiffOn_Icc hρ x hx)
      (hφ₀.differentiableOn (by norm_num) x (hsub hx))]

/-- BP-EXIST-lam, steps 1 and 3: the
outgoing Goursat data coincide with the background's characteristic trace
through `vStar`, with the lapse equality proved from the landed cone formula. -/
theorem bpExistLam_coneData_agrees {Λ R vStar : ℝ} (hv : 0 < vStar)
    (hvr : vStar < 2 * R) {φ₀ : ℝ → ℝ}
    (hφ₀ : ContDiffOn ℝ 3 φ₀ (Icc 0 R))
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (lam : ℝ) {v : ℝ} (hvI : v ∈ Icc 0 vStar) :
    coneGoursatData R (phiLam φ₀ vStar lam) v =
      (r0 (0, v), Real.log (Ω0 (0, v)), φ0Dev (0, v)) := by
  have hvT : v ∈ Icc 0 (2 * R) := ⟨hvI.1, hvI.2.trans hvr.le⟩
  have hx : v / 2 ∈ Icc 0 (vStar / 2) := ⟨by linarith [hvI.1], by linarith [hvI.2]⟩
  have hcone : (0, v) ∈ initialCone R := ⟨rfl, hvT⟩
  have hval := hd0.2.2.2.2.2.2.2.2 _ hcone
  have hlapse := Gt06b.gt06_coneOmegaFormula hd0 hvT
  have hint : coneLogLapse R (phiLam φ₀ vStar lam) v = coneLogLapse R φ₀ v := by
    unfold coneLogLapse
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hx.1] at hs
    dsimp only
    rw [bpExistLam_dataDerivative_agrees hv hvr hφ₀ lam ⟨hs.1, hs.2.trans hx.2⟩]
  apply Prod.ext
  · exact hval.1.symm
  · apply Prod.ext
    · dsimp only [coneGoursatData]
      rw [hint, hlapse, Real.log_exp]
      rfl
    · dsimp only [coneGoursatData]
      rw [hval.2]
      simp [phiLam, Chi.profile_eq_zero_of_le 5 hx.2]

end CriticalCollapse.Bpx292
