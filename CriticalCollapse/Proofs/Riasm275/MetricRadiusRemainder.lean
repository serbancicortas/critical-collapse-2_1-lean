module

public import CriticalCollapse.Proofs.Riasm275.MetricRadiusThirdJet
public import CriticalCollapse.Proofs.Riasm275.MetricRadialPolynomial

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): subtracting C³ source fields subtracts their first three
actual within-domain differentials. -/
theorem source_sub_three_jets {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D) (hg : ContDiffOn ℝ 3 g D) :
    EqOn (fderivWithin ℝ (fun q => f q-g q) D)
      (fun q => fderivWithin ℝ f D q-fderivWithin ℝ g D q) D ∧
    EqOn (fderivWithin ℝ (fderivWithin ℝ (fun q => f q-g q) D) D)
      (fun q => fderivWithin ℝ (fderivWithin ℝ f D) D q-
        fderivWithin ℝ (fderivWithin ℝ g D) D q) D ∧
    (∀ q ∈ D, ∀ e d v : ℝ × ℝ,
      fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ (fun q => f q-g q) D) D) D q e d v =
        fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ f D) D) D q e d v-
          fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ g D) D) D q e d v) := by
  have h1 : EqOn (fderivWithin ℝ (fun q => f q-g q) D)
      (fun q => fderivWithin ℝ f D q-fderivWithin ℝ g D q) D := by
    intro q hq
    exact fderivWithin_fun_sub (hD q hq) (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq)
  have hdf := hf.fderivWithin hD (m := 2) (by norm_num)
  have hdg := hg.fderivWithin hD (m := 2) (by norm_num)
  have h2 : EqOn (fderivWithin ℝ (fderivWithin ℝ (fun q => f q-g q) D) D)
      (fun q => fderivWithin ℝ (fderivWithin ℝ f D) D q-
        fderivWithin ℝ (fderivWithin ℝ g D) D q) D := by
    intro q hq
    rw [fderivWithin_congr h1 (h1 hq)]
    exact fderivWithin_fun_sub (hD q hq) (hdf.differentiableOn (by norm_num) q hq)
      (hdg.differentiableOn (by norm_num) q hq)
  refine ⟨h1,h2,?_⟩
  intro q hq e d v
  rw [fderivWithin_congr h2 (h2 hq)]
  have H := fderivWithin_fun_sub (hD q hq)
    ((hdf.fderivWithin hD (m := 1) (by norm_num)).differentiableOn one_ne_zero q hq)
    ((hdg.fderivWithin hD (m := 1) (by norm_num)).differentiableOn one_ne_zero q hq)
  rw [H]
  rfl

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): equality of the full cubic source jets cancels the third
jet of their difference. -/
theorem thirdSource_remainder_zero {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D) (hg : ContDiffOn ℝ 3 g D)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (he : fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ f D) D) D p =
      fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ g D) D) D p) :
    fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ (fun q => f q-g q) D) D) D p = 0 := by
  have H := (source_sub_three_jets hD hf hg).2.2
  apply ContinuousLinearMap.ext
  intro e
  apply ContinuousLinearMap.ext
  intro d
  apply ContinuousLinearMap.ext
  intro v
  rw [H p hp e d v,he]
  simp


/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): subtracting rho-Lambda rho³/3 leaves zero source jets
through order three at every centre point, including the initial centre.
These identities are proved from the original solution and gauge. -/
theorem radius_residual_jets_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    let D := regionK (c^2) K uIn
    let F := fun q => r q-(radialCoordinate q+(-Λ/3)*radialCoordinate q^3)
    F (t,t) = 0 ∧ fderivWithin ℝ F D (t,t) = 0 ∧
      fderivWithin ℝ (fderivWithin ℝ F D) D (t,t) = 0 ∧
      fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ F D) D) D (t,t) = 0 := by
  let D := regionK (c^2) K uIn
  let P := fun q => radialCoordinate q+(-Λ/3)*radialCoordinate q^3
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hdiag : {z : ℝ | (z,z) ∈ D} = Ico uIn 0 := by
    ext z
    exact ⟨fun hz => ⟨hz.1,hz.2.1⟩,
      fun hz => riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 hz⟩
  have hu := CentreExt.partialU_eq_neg_half_of_centre
    (hs.2.2.2.1.differentiableOn (by norm_num) _ hp)
    (fun s hsd => (hcentre s hsd).1) hp
    (by rw [hdiag]; exact uniqueDiffOn_Ico uIn 0 t ht) (hcentre t hp).2.1
  have hr1 : fderivWithin ℝ r D (t,t) = radialCovector := by
    rw [Calc.fderivWithin_eq_partials,hu,(hcentre t hp).2.1]
    apply ContinuousLinearMap.ext
    intro e
    simp [radialCovector]
    ring
  obtain ⟨huu,huv,hvu,hvv⟩ := radius_second_region hΛ hc hc1 hK huIn hcut hs hcentre ht
  have hr2 := second_derivative_zero hs.2.1 (hs.2.2.2.1.of_le (by norm_num)) hp huu huv hvu hvv
  have hr3 := radius_third_tensor_region hΛ hc hc1 hK huIn hcut hs hcentre ht
  have hP : ContDiff ℝ 3 P := by unfold P radialCoordinate; fun_prop
  obtain ⟨he1,he2,_⟩ := source_sub_three_jets hs.2.1 hs.2.2.2.1 hP.contDiffOn
  obtain ⟨hp1,hp2,hp3⟩ := radialCubic_within_jets hs.2.1 (-Λ/3) hp
  have hρ : radialCoordinate (t,t) = 0 := by simp [radialCoordinate]
  change r (t,t)-P (t,t) = 0 ∧ fderivWithin ℝ (fun q => r q-P q) D (t,t) = 0 ∧
    fderivWithin ℝ (fderivWithin ℝ (fun q => r q-P q) D) D (t,t) = 0 ∧
    fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ (fun q => r q-P q) D) D) D (t,t) = 0
  refine ⟨by simp [P,hρ,(hcentre t hp).1],?_,?_,?_⟩
  · rw [he1 hp]
    dsimp only
    rw [hr1,hp1]
    simp [hρ]
  · rw [he2 hp]
    dsimp only
    rw [hr2,hp2]
    simp only [hρ,mul_zero]
    apply ContinuousLinearMap.ext
    intro d
    apply ContinuousLinearMap.ext
    intro v
    simp
  · apply thirdSource_remainder_zero hs.2.1 hs.2.2.2.1 hP.contDiffOn hp
    rw [hr3,hp3,show (6 : ℝ)*(-Λ/3) = -2*Λ by ring]

end CriticalCollapse.Riasm275.MetricBridge
