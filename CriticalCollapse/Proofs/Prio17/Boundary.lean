module

public import CriticalCollapse.Proofs.BpChainB.ConeMatching
public import CriticalCollapse.Proofs.BpChainC.BarDomain
public import CriticalCollapse.Proofs.BpChainC.GeneralCones
public import CriticalCollapse.Proofs.BpChainC.GeneralTransport

@[expose] public section
namespace CriticalCollapse.Prio17
open Set Model2 Bpx292

/-- Graph node BP-PERT-LOC#exact-representations: positivity of the radius on the actual exterior bar domain follows
from the development's regular-centre condition and the exterior coordinates. -/
theorem bar_radius_pos {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ datum : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hd : IsDevelopment 3 Λ R datum D O r phi)
    (hDu : ∀ q ∈ D, q.1 < vStar) {q : ℝ × ℝ}
    (hq : q ∈ barD r0 vStar D) : 0 < barPull r0 vStar r q := by
  obtain ⟨hf,-⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  obtain ⟨z,⟨hz,hzv⟩,rfl⟩ := hq
  have hzu : z.1 ∈ Ico 0 vStar := ⟨(hd.2.1 hz).1,hDu z hz⟩
  have hr := hd.2.2.2.2.2.2.1 z hz
  have hrpos : 0 < r z := lt_of_le_of_ne hr.1 (by
    intro he
    have hc := hr.2.mp he.symm
    change z.1 = z.2 at hc
    change vStar ≤ z.2 at hzv
    linarith [hzu.2])
  simpa only [barPull,barMap,hf.leftInvOn hzu,sub_add_cancel,Prod.mk.eta] using hrpos

end CriticalCollapse.Prio17
