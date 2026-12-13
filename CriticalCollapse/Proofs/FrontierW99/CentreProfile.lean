module

public import CriticalCollapse.Proofs.Skel.COV_ROOT_centre_profile
public import CriticalCollapse.Proofs.CondCOV_ROOT_centre_profile.Main
public import CriticalCollapse.Proofs.FrontierS2.CovGauge
public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.B0ChainC.Boundary
public import CriticalCollapse.Proofs.FrontierW75.RestrictedDerived
public import CriticalCollapse.Proofs.B0Univ.Wiring

@[expose] public section

namespace CriticalCollapse.FrontierW99

set_option autoImplicit false

/-- Graph node COV-GAUGE: the landed gauge on the
standing background supplies the audited interface, with the fourth radius
derivative supplied by the landed B0 gauge on the restricted solution. -/
private theorem covGaugeSkeleton : CriticalCollapse.Skel.COV_GAUGE := by
  intro n hn Λ hΛ κ C C_I uIn V0 Ω r φ hBG Vflat hVflat u1 hu1
  obtain ⟨hDiffeos, hImages, ⟨hLapse, _, hScalar⟩, hProfile⟩ :=
    FrontierS2.covGauge hn hΛ hBG hVflat hu1
  have hV0 := hVflat.1.trans hVflat.2
  have hSol := CovRootA.covRestrictDerived_sol_of_inputs hn hu1 hV0 hBG.1
  have hExt := B0Univ.b0Extpos_restrict hV0 hBG.1 hBG.2.2.1 hu1
  obtain ⟨_, _, _, ⟨_, hRadius, _, _, _⟩⟩ :=
    B0ChainB.b0Gauge_fromSolution_of_inputs hn hΛ hu1.2 ⟨hVflat.1, hVflat.2.le⟩ hSol hExt
  exact ⟨hDiffeos, hImages, ⟨hLapse, hRadius, hScalar⟩, hProfile⟩

/-- Graph node COV-ROOT#centre-profile: every maximal
zero-branch development has the stated scalar profile in centre proper time. -/
theorem covRootCentreProfile : CriticalCollapse.Skel.COV_ROOT_centre_profile :=
  Cond.COV_ROOT_centre_profile_of_skel covGaugeSkeleton

end CriticalCollapse.FrontierW99
