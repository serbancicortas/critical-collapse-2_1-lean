module

public import CriticalCollapse.Proofs.Bnc293.GermJets
public import CriticalCollapse.Proofs.Bnc293.Mismatch

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Finset LocexLean LocexJet2 Loc4 Loc4b
open scoped ContDiff

/-- Graph node BN-06, local analytic calculation (arXiv v1 L.2367–2376): for smooth physical centre germs of a_0
and (1-epsilon)a_0 and the prescribed actual cone data, all four source
jet conclusions hold, including the nonzero fifth-radius mismatch.
The two Raychaudhuri equations here are the source equations of the
centre solution and the cone data, not hypotheses about their jets. -/
theorem bn06_corner_compatibility_of_germs
    {D₀ D₁ : Set (ℝ × ℝ)} {I J : Set ℝ}
    (hd₀ : JetDomain D₀ I) (hd₁ : JetDomain D₁ I) (hJ : UniqueDiffOn ℝ J)
    {Λ ε q c : ℝ} (hΛ : Λ < 0) (hε0 : 0 < ε) (hε2 : ε < 2) (hq : q ≠ 0)
    (hcI : c ∈ I) (hcJ : c ∈ J) (hc0 : c < 0)
    {r₀ W₀ φ₀ r₁ W₁ φ₁ : ℝ × ℝ → ℝ}
    (h₀ : CentreJetEquations D₀ I Λ r₀ W₀ φ₀ (fun t => -q * Real.log (-t)))
    (h₁ : CentreJetEquations D₁ I Λ r₁ W₁ φ₁
      (fun t => (1-ε) * (-q * Real.log (-t))))
    (hr₀ : ContDiffOn ℝ ∞ r₀ D₀) (hW₀ : ContDiffOn ℝ ∞ W₀ D₀)
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ D₀)
    (hr₁ : ContDiffOn ℝ ∞ r₁ D₁) (hW₁ : ContDiffOn ℝ ∞ W₁ D₁)
    (hφ₁ : ContDiffOn ℝ ∞ φ₁ D₁)
    (hm₀ : MapsTo (outgoingPhysicalLine c) J D₀)
    (hm₁ : MapsTo (outgoingPhysicalLine c) J D₁)
    {rCone φCone ωCone : ℝ → ℝ}
    (hrCone : EqOn rCone (fun v => r₀ (outgoingPhysicalLine c v)) J)
    (hφCone : EqOn φCone (fun v => (1-ε)*φ₀ (outgoingPhysicalLine c v)) J)
    (hωCone : ContDiffOn ℝ 3 ωCone J) (hωVertex : ωCone c = 0)
    (hRayCone : ∀ v ∈ J, derivWithin ωCone J v * derivWithin rCone J v =
      iteratedDerivWithin 2 rCone J v + rCone v *
        (derivWithin φCone J v * derivWithin φCone J v))
    (hRayCentre : ∀ v ∈ J,
      derivWithin (fun s => Real.log (W₁ (outgoingPhysicalLine c s))) J v *
        derivWithin (fun s => r₁ (outgoingPhysicalLine c s)) J v =
      iteratedDerivWithin 2 (fun s => r₁ (outgoingPhysicalLine c s)) J v +
        r₁ (outgoingPhysicalLine c v) *
          (derivWithin (fun s => φ₁ (outgoingPhysicalLine c s)) J v *
            derivWithin (fun s => φ₁ (outgoingPhysicalLine c s)) J v)) :
    (∀ j ≤ 5, iteratedDerivWithin j φCone J c =
      iteratedDerivWithin j (fun v => φ₁ (outgoingPhysicalLine c v)) J c) ∧
    (∀ j ≤ 4, iteratedDerivWithin j rCone J c =
      iteratedDerivWithin j (fun v => r₁ (outgoingPhysicalLine c v)) J c) ∧
    (∀ j ≤ 3, iteratedDerivWithin j ωCone J c =
      iteratedDerivWithin j (fun v => Real.log (W₁ (outgoingPhysicalLine c v))) J c) ∧
    (iteratedDerivWithin 5 rCone J c -
        iteratedDerivWithin 5 (fun v => r₁ (outgoingPhysicalLine c v)) J c =
      (3*|Λ|/16)*ε*(2-ε)*q^2/c^2 ∧
      iteratedDerivWithin 5 rCone J c ≠
        iteratedDerivWithin 5 (fun v => r₁ (outgoingPhysicalLine c v)) J c) := by
  let s₀ := centreJetSystemOfDomain hd₀ h₀ hr₀ hW₀ hφ₀
  let s₁ := centreJetSystemOfDomain hd₁ h₁ hr₁ hW₁ hφ₁
  have cp : ∀ j ≤ 5, iteratedDerivWithin j φCone J c =
      iteratedDerivWithin j (fun v => φ₁ (outgoingPhysicalLine c v)) J c := by
    intro j hj
    rw [iteratedDerivWithin_congr hφCone hcJ, iteratedDerivWithin_const_mul_field]
    exact (bn06_germ_scalar_scaling hd₀ hd₁ hJ h₀ h₁ hr₀ hW₀ hφ₀ hr₁ hW₁ hφ₁
      hcI hcJ hm₀ hm₁ j hj).symm
  have cr : ∀ j ≤ 4, iteratedDerivWithin j rCone J c =
      iteratedDerivWithin j (fun v => r₁ (outgoingPhysicalLine c v)) J c := by
    intro j hj
    rw [iteratedDerivWithin_congr hrCone hcJ]
    exact (bn06_germ_radius_agreement hd₀ hd₁ hJ h₀ h₁ hr₀ hW₀ hφ₀ hr₁ hW₁ hφ₁
      hcI hcJ hm₀ hm₁ j hj).symm
  have hline : ContDiffOn ℝ ∞ (outgoingPhysicalLine c) J := by
    unfold outgoingPhysicalLine
    fun_prop
  have cfBg : ContDiffOn ℝ 3 (fun v => φ₀ (outgoingPhysicalLine c v)) J :=
    (hφ₀.of_le (by simp)).comp (hline.of_le (by simp)) hm₀
  have cfCone : ContDiffOn ℝ 3 φCone J :=
    (contDiffOn_const.mul cfBg).congr hφCone
  have crCone : ContDiffOn ℝ 4 rCone J :=
    ((hr₀.of_le (by simp)).comp (hline.of_le (by simp)) hm₀).congr hrCone
  have cfCentre : ContDiffOn ℝ 3 (fun v => φ₁ (outgoingPhysicalLine c v)) J :=
    (hφ₁.of_le (by simp)).comp (hline.of_le (by simp)) hm₁
  have crCentre : ContDiffOn ℝ 4 (fun v => r₁ (outgoingPhysicalLine c v)) J :=
    (hr₁.of_le (by simp)).comp (hline.of_le (by simp)) hm₁
  have cwCentre : ContDiffOn ℝ 3 (fun v => Real.log (W₁ (outgoingPhysicalLine c v))) J :=
    ((hW₁.of_le (by simp)).log (fun p hp => (h₁.lapse_positive p hp).ne')).comp
      (hline.of_le (by simp)) hm₁
  have slope : derivWithin (fun v => r₁ (outgoingPhysicalLine c v)) J c = 1/2 := by
    rw [← iteratedDerivWithin_one,
      bn06_coneJet_eq_centreJet hd₁.unique_diff hd₁.dense_interior hd₁.unique_interval
        hJ hd₁.centre_mem hcI hcJ hm₁ 1 (hr₁.of_le (by simp))]
    change outgoingCentreJet I s₁.R 1 c = 1/2
    simp only [outgoingCentreJet, sum_range_succ]
    rw [iteratedDerivWithin_congr (n := 1)
      (show EqOn (s₁.R 0) (fun _ => 0) I from s₁.radius_zero) hcI]
    norm_num [iteratedDerivWithin_const, s₁.radius_one hcI]
  have zero : ωCone c = Real.log (W₁ (outgoingPhysicalLine c c)) := by
    have he := (h₁.centre_data c hcI).2.2.1
    simpa [outgoingPhysicalLine, he] using hωVertex
  refine ⟨cp,cr,?_,?_⟩
  · exact bn06_logLapse_agreement hJ cwCentre crCentre cfCentre hωCone crCone cfCone
      hRayCentre hRayCone hcJ cr (fun k hk => cp k (by omega)) slope zero
  · rw [iteratedDerivWithin_congr hrCone hcJ,
      bn06_coneJet_eq_centreJet hd₀.unique_diff hd₀.dense_interior hd₀.unique_interval
        hJ hd₀.centre_mem hcI hcJ hm₀ 5 (hr₀.of_le (by simp)),
      bn06_coneJet_eq_centreJet hd₁.unique_diff hd₁.dense_interior hd₁.unique_interval
        hJ hd₁.centre_mem hcI hcJ hm₁ 5 (hr₁.of_le (by simp))]
    exact bn06_radius_mismatch s₀ s₁ rfl rfl (fun _ _ => rfl) hcI hc0
      (bn06_centreDatum_deriv hd₀.unique_interval hcI hc0) hΛ hε0 hε2 hq

end CriticalCollapse.Bnc293
