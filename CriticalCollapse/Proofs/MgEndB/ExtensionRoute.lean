module

public import CriticalCollapse.Proofs.MgEndB.ExtensionMass
public import CriticalCollapse.Proofs.MgEndB.ExtensionRestriction
public import CriticalCollapse.Proofs.Ap263.Forward

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set

/-- MG-THM/route-extension: the endpoint follows by extending the datum
as a cubic Taylor polynomial, constructing an extended development,
passing to its maximal development, applying the interior theorem, and
restricting back to the original maximal development. -/
theorem mgThm_route_extension {Λ R : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hm : Elem.dataMass Λ R d R < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ) : domainOfDependence R ⊆ D := by
  let de := cubicExtension R d
  have hR : 0 < R := hmax.1.1
  have hRe : 0 < R+1 := by linarith only [hR]
  have hfe : ContDiffOn ℝ 3 de (Icc 0 (R+1)) := (cubicExtension_contDiff hR hf).contDiffOn
  obtain ⟨De,Ωe,re,φe,he⟩ := Ap263.gtLeOpen_c3_exists hΛ hRe hfe
  have hme : Elem.dataMass Λ (R+1) de R < 1 := by
    rw [cubicExtension_dataMass hR (by linarith) hf ⟨hR.le,le_rfl⟩]
    exact hm
  exact endpoint_of_extended_development hΛ hmax he (by linarith)
    (cubicExtension_eqOn hR hf) hfe hme

end CriticalCollapse.MgEndB
