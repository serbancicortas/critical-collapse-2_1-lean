module

public import CriticalCollapse.Proofs.Ria279.OwnerGeometrySeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Rij276 Ri211

/-- Graph node P:main-proposition-region-i, notation conversion
(arXiv v1 L.1203–1204,L1164): within-domain differentiation of the literal
logarithmic lapse difference equals the difference of the derivatives. -/
theorem mainPropositionRegionI_logError7 {c Λ uIn : ℝ} (hc : 0 < c^2)
    (hΛ : Λ < 0) {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ) :
    let D := regionI c Λ uIn
    ∀ p ∈ D,
      partialU D (fun q => Real.log (Ω q)-Real.log (garfinkleOmega2 c q)) p =
        partialU D (fun q => Real.log (Ω q)) p-partialU D (fun q => Real.log (garfinkleOmega2 c q)) p ∧
      partialV D (fun q => Real.log (Ω q)-Real.log (garfinkleOmega2 c q)) p =
        partialV D (fun q => Real.log (Ω q)) p-partialV D (fun q => Real.log (garfinkleOmega2 c q)) p ∧
      partialU D garfinkleR p = -(1/2) ∧ partialV D garfinkleR p = 1/2 := by
  intro D p hp
  have hK : 0 < (4:ℝ)^zC c*|Λ|^(1/c^2) := mul_pos
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hsub : D ⊆ D0 := by
    change regionI c Λ uIn ⊆ D0
    rw [regionI_eq_regionK hc]
    exact regionK_subset_D0 hK
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hsub hs.2.1
  have hlogG : ContDiffOn ℝ 2 (fun q => Real.log (garfinkleOmega2 c q)) D :=
    (hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')).congr
      (fun q hq => congrArg Real.log (GarfProv.lapse_eq c (hsub hq)))
  have hrp := (garfExact_radius_jet p).partials (hsub hp)
  have eu := Model2.partialU_subset hsub hs.2.1 hp
    ((garfExact_radius_jet p).differentiableAt.differentiableWithinAt)
  have ev := Model2.partialV_subset hsub hs.2.1 hp
    ((garfExact_radius_jet p).differentiableAt.differentiableWithinAt)
  exact ⟨partialU_sub (hs.2.1 p hp) (hlog.differentiableOn (by norm_num) p hp)
    (hlogG.differentiableOn (by norm_num) p hp),
    partialV_sub (hs.2.1 p hp) (hlog.differentiableOn (by norm_num) p hp)
    (hlogG.differentiableOn (by norm_num) p hp),eu.trans hrp.1,ev.trans hrp.2⟩

/-- Graph node P:main-proposition-region-i, weight notation
(arXiv v1 L.1220–1221): the second minimum weight absorbs one factor |v|. -/
theorem mainPropositionRegionI_weightShift7 {v d : ℝ} (hv : 0 < |v|) :
    |v|^(-d-1/2)*|v| = |v|^(-d+1/2) := by
  calc
    _ = |v|^(-d-1/2)*|v|^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hv]; congr 1; ring

end CriticalCollapse.Ria279
