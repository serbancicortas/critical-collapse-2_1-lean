module

public import CriticalCollapse.Proofs.Skel.BP_BG_improve_A1
public import CriticalCollapse.Proofs.Skel.BP_BG_bg4_energy_bound
import CriticalCollapse.Proofs.CondBP_BG_improve_A1.ImproveA1
import CriticalCollapse.Proofs.CondBP_BG_bg4_energy_bound.EnergyBound
import CriticalCollapse.Proofs.Skel.BP_BG_geometry_improve_A2
import CriticalCollapse.Proofs.FrontierS3.GeometryImproveA2
import CriticalCollapse.Proofs.FrontierW76.Blueshift
import CriticalCollapse.Proofs.BPIds2.Identities

@[expose] public section

namespace CriticalCollapse.FrontierW79

open Set Bpx292 BpChainA

set_option autoImplicit false

/-- Graph node BP-BG#geometry-improve-A2:
the landed geometry theorem applies on the past rectangle of each point of
the localized bootstrap region. -/
private theorem geometryImproveA2Skel : Skel.BP_BG_geometry_improve_A2 := by
  intro n hn Λ hΛ κ C C_I uIn V₀ huIn Ωb rb φb hBg Vflat hVflat
    R vStar D₀ Ω₀ r₀ E u₀ v₁ Ω r L γ s a₀ eps₅ vΓ hvΓ hEdge v₀ b θ U V P
    hA1 hA2 _hEta hGeometry q hq
  obtain ⟨_, _, _, _, _, _, _, hsMono, _, _⟩ := FrontierW76.bpBs hn hΛ huIn hBg hVflat
  have hsStart : s u₀ = 0 := by simp [s, u₀, barS]
  have hsNonneg (u : ℝ) (hu : u ∈ Ico u₀ 0) : 0 ≤ s u := by
    rw [← hsStart]
    exact hsMono ⟨le_rfl, hu.1.trans_lt hu.2⟩ hu hu.1
  have hqRegion : q ∈ backgroundRegion u₀ v₀ eps₅ s := ⟨hq.1, hq.2.1, hq.2.2.1⟩
  have hPast (p : ℝ × ℝ) (hp : p ∈ Icc u₀ q.1 ×ˢ Icc 0 q.2) : p ∈ P :=
    bg_local_region_past hsMono hsNonneg hq
      ⟨⟨hp.1.1, hp.1.2.trans_lt hq.1.2⟩, hp.2.1, hp.2.2.trans hq.2.1.2⟩
      ⟨hp.1.2, hp.2.2⟩
  exact FrontierS3.bpBgGeometryImproveA2 hn hΛ huIn hBg hVflat vΓ hvΓ hEdge q hqRegion
    (fun p hp => hA1 p (hPast p hp)) (fun p hp => hA2 p (hPast p hp))
    (fun p hp => (hGeometry p (hPast p hp)).1) (fun p hp => (hGeometry p (hPast p hp)).2)

/-- Graph node BP-BG#improve-A1:
the blueshift increment bound gives the improved outgoing radius derivative bounds. -/
theorem bpBgImproveA1 : CriticalCollapse.Skel.BP_BG_improve_A1 :=
  Cond.BP_BG_improve_A1_of_skel geometryImproveA2Skel

/-- Graph node BP-BG#bg4-energy-bound:
the incoming scalar energy on a background slice is bounded by `50 * L * q.1 ^ 2`. -/
theorem bpBgBg4EnergyBound : CriticalCollapse.Skel.BP_BG_bg4_energy_bound :=
  Cond.BP_BG_bg4_energy_bound_of_skel geometryImproveA2Skel

end CriticalCollapse.FrontierW79
