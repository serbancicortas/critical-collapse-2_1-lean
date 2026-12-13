module

public import CriticalCollapse.Proofs.MgEndB.MassGap
public import CriticalCollapse.Proofs.GtChain176.Union

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set GtChain176 GtCore148

/-- The missing maximality/restriction argument of the alternative
endpoint route: every development of extended data restricts inside the
given maximal development. No comparison of off-domain fields is used. -/
theorem extension_development_restricts {k : ℕ} {Λ R Re : ℝ} {d de : ℝ → ℝ}
    {D De : Set (ℝ×ℝ)} {Ω r φ Ωe re φe : ℝ×ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R d D Ω r φ)
    (he : IsDevelopment k Λ Re de De Ωe re φe)
    (hRRe : R ≤ Re) (hed : EqOn de d (Icc 0 R)) :
    De ∩ domainOfDependence R ⊆ D ∧
      EqOn (GtMisc.fieldTuple Ωe re φe) (GtMisc.fieldTuple Ω r φ)
        (De ∩ domainOfDependence R) := by
  have hr := gt19_restrict he hmax.1.1 hRRe hed
  have H := gt21 ⟨D,Ω,r,φ,hmax.1⟩
  have hD := (H.2.1.2 D Ω r φ hmax).1
  have hsub := (H.2.2 _ Ωe re φe hr).1
  rw [← hD] at hsub
  refine ⟨hsub,?_⟩
  intro p hp
  exact gt19_sameData hr hmax.1 ⟨hp,hsub hp⟩

/-- Actual extension-route application after one extended development is
constructed. GT-21 supplies its maximal development, the interior theorem
includes T_R there, and the proved restriction relation returns to D. -/
theorem endpoint_of_extended_development {Λ R Re : ℝ} {d de : ℝ → ℝ}
    {D De : Set (ℝ×ℝ)} {Ω r φ Ωe re φe : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (he : IsDevelopment 2 Λ Re de De Ωe re φe)
    (hRRe : R < Re) (hed : EqOn de d (Icc 0 R))
    (hfe : ContDiffOn ℝ 3 de (Icc 0 Re))
    (hme : Elem.dataMass Λ Re de R < 1) : domainOfDependence R ⊆ D := by
  have H := gt21 ⟨De,Ωe,re,φe,he⟩
  have hmaxe := H.2.1.1
  have hin := mgThm_interior hΛ hfe ⟨hmax.1.1,hRRe.le⟩ hme hmaxe hRRe
  have hr := extension_development_restricts hmax hmaxe.1 hRRe.le hed
  intro p hp
  exact hr.1 ⟨hin ⟨⟨hp.1,hp.2.1,by linarith only [hp.2.2,hRRe]⟩,hp.2.2⟩,hp⟩

end CriticalCollapse.MgEndB
