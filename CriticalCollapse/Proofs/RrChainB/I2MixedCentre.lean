module

public import CriticalCollapse.Proofs.Rm267.RootM
public import CriticalCollapse.Proofs.Riabc272.CentreData

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull Ri211

/-- RR-63-DC2-I2, full standing centre data (RR-63D-C2 §2.1 and
GT-CONT-C): a maximal mixed development of the prescribed logarithmic
centre datum satisfies all centre scalar and lapse jet identities.
The landed collar and maximal uniqueness supply the outward tube
required by the landed centre-data theorem. -/
theorem rr63Dc2I2_mixedFullCentre {k : ℕ} {L c uIn a X eta : ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {O r phi : ℝ × ℝ → ℝ}
    (hL : L < 0) (ha : a < 0)
    (hdata : Gcc258.MixedData k L uIn a X eta (phiCenterLog c) XL O r phi)
    (m : LocRi191.BackwardDevelopment k L (Geom.kM uIn a X) (Geom.dataM uIn a X)
      centerLine (phiCenterLog c)
      (fun p => Real.exp (Gcc258.mixedDatum a (phiCenterLog c) XL p).2.1)
      (fun p => (Gcc258.mixedDatum a (phiCenterLog c) XL p).1)
      (fun p => (Gcc258.mixedDatum a (phiCenterLog c) XL p).2.2))
    (hmax : LocRi191.IsMaximalBackwardDevelopment m) :
    HasCenterData m.domain (phiCenterLog c) m.lapse m.radius m.scalar := by
  obtain ⟨delta,hdelta,_,aN,haN,_,e,he,_⟩ := Gcc258.gtContC hL hdata
  obtain ⟨_,m0,_,_,hmAll,hmUnique⟩ := LocRi191.gtContU_mixed_of_nonempty hL m
  have hdom : m.domain = m0.domain := (hmUnique m hmax).1
  have hcol : Gcc258.mixedCollar uIn a X delta aN ⊆ m.domain := by
    rw [← he]
    intro p hp
    rw [hdom]
    exact (hmAll e).1 hp
  have haX : a < X := by linarith only [hdata.eta_right,hdata.eta_pos]
  let h := min (delta/2) ((X-a)/2)
  have hh : 0 < h := lt_min (by linarith only [hdelta]) (by linarith only [haX])
  apply Riabc272.riaBc_hasCenterData m hdata.u_lt ha hh
  intro t ht z hz
  apply hcol
  have hzD : z ≤ delta/2 := hz.2.trans (min_le_left _ _)
  have hzX : z ≤ (X-a)/2 := hz.2.trans (min_le_right _ _)
  exact ⟨⟨ht.1,ht.2,by linarith only [hz.1],by linarith only [ht.2,hzX,haX]⟩,
    Or.inl (by linarith only [hzD,hdelta])⟩

end CriticalCollapse.RrChainB
