module

public import CriticalCollapse.Proofs.Riabc272.Artificial
public import CriticalCollapse.Proofs.LocexRi184.Lapse
public import CriticalCollapse.Proofs.J0c.SecondJet

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set LocRi191 CentreExt DoubleNull

/-- Graph node RIA-BC, centre jets: a mixed
backward development with an outward centre tube satisfies the full frozen
centre-data predicate. Scalar and lapse derivative conditions are derived
from the wave/Ray equations, never added as premises. -/
theorem riaBc_hasCenterData {k : ℕ} {Λ c uIn s X₂ h : ℝ}
    {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uIn s X₂) (Geom.dataM uIn s X₂)
      centerLine (phiCenterLog c) Ωd rd φd)
    (hus : uIn < s) (hs : s < 0) (hh : 0 < h)
    (htube : ∀ t ∈ Icc uIn s, ∀ z ∈ Icc 0 h, (t,t+z) ∈ d.domain) :
    HasCenterData d.domain (phiCenterLog c) d.lapse d.radius d.scalar := by
  have hdiag (t : ℝ) (ht : t ∈ Icc uIn s) : (t,t) ∈ d.domain := by
    simpa using htube t ht 0 ⟨le_rfl,hh.le⟩
  have hcentre (t : ℝ) (ht : t ∈ Icc uIn s) := d.centre (t,t) ⟨hdiag t ht,rfl⟩
  let C : J0c.RegularCentre := {
    D := d.domain, a := uIn, b := s, h := h, Λ := Λ,
    radius := d.radius, scalar := d.scalar, lapse := d.lapse,
    hab := hus, hb := hs, hh := hh, unique := d.solution.2.1,
    radiusC2 := d.solution.2.2.2.1.of_le (by exact_mod_cast (by have := d.solution.1; omega : 2 ≤ k+1)),
    scalarC2 := d.solution.2.2.2.2.1.of_le (by exact_mod_cast d.solution.1),
    segment := htube,
    radiusZero := fun t ht => (hcentre t ht).1,
    radiusV := fun t ht => (hcentre t ht).2.1,
    waveScalar := fun p hp => (d.solution.2.2.2.2.2.2 p hp).1,
    waveRadius := fun p hp => (d.solution.2.2.2.2.2.2 p hp).2.1 }
  have hlapse : ContDiffOn ℝ 1 d.lapse d.domain := d.solution.2.2.1.of_le
    (by exact_mod_cast (by have := d.solution.1; omega : 1 ≤ k))
  have htrace (t : ℝ) (ht : t ∈ Icc uIn s) : C.trace t = phiCenterLog c t :=
    (hcentre t ht).2.2.2
  have hone : ∀ t ∈ Icc C.a C.b, C.lapse (t,t) = 1 := fun t ht => (hcentre t ht).2.2.1
  refine ⟨?_,?_⟩
  · intro p hp
    by_cases he : p.1 = p.2
    · have hc := d.centre p ⟨hp,he⟩
      exact ⟨hc.1.ge,fun _ => he,fun _ => hc.1⟩
    · have hpos := d.positive p hp he
      exact ⟨hpos.le,fun hz => (hpos.ne' hz).elim,fun h => (he h).elim⟩
  · intro p hp he
    let t := p.1
    have ep : p = (t,t) := Prod.ext rfl he.symm
    have ht : t ∈ Icc uIn s := ⟨(d.sub hp).1,(d.sub hp).2.1⟩
    rw [ep]
    have hcs := hcentre t ht
    have hF : DifferentiableAt ℝ (phiCenterLog c) t := by
      unfold phiCenterLog
      have ht0 : t < 0 := ht.2.trans_lt hs
      have htnz : -t ≠ 0 := (neg_pos.mpr ht0).ne'
      fun_prop (disch := assumption)
    have hder : derivWithin C.trace (Icc uIn s) t = deriv (phiCenterLog c) t := by
      exact (hF.hasDerivAt.hasDerivWithinAt.congr htrace (htrace t ht)).derivWithin
        (uniqueDiffOn_Icc hus t ht)
    have hsum := J0c.rr63Dc2J0_traceFirst C ht
    have heq := J0c.rr63Dc2J0_scalarFirst C ht
    rw [hder] at hsum
    have hlog := LocexRi184.riaJet_lapseC1 C hlapse hone
      (fun p hp => (d.solution.2.2.2.2.2.2 p hp).2.2.2.2) ht
    have hdu := GT03.partialU_log (d.solution.2.1 _ (hdiag t ht))
      (hlapse.differentiableOn (by norm_num) _ (hdiag t ht)) (by rw [hcs.2.2.1]; norm_num)
    have hdv := GT03.partialV_log (d.solution.2.1 _ (hdiag t ht))
      (hlapse.differentiableOn (by norm_num) _ (hdiag t ht)) (by rw [hcs.2.2.1]; norm_num)
    change Real.log (d.lapse (t,t)) = 0 ∧
      partialU d.domain (fun q => Real.log (d.lapse q)) (t,t) = 0 ∧
      partialV d.domain (fun q => Real.log (d.lapse q)) (t,t) = 0 at hlog
    rw [hcs.2.2.1,inv_one,one_mul] at hdu hdv
    refine ⟨hcs.2.1,hcs.2.2.2,?_,?_,hcs.2.2.1,?_,?_⟩
    · change partialU C.D C.scalar (t,t) = _
      linarith
    · change partialV C.D C.scalar (t,t) = _
      linarith
    · linarith only [hdu,hlog.2.1]
    · linarith only [hdv,hlog.2.2]

/-- Graph node RIA-BC, centre-trace geometry:
every mixed development contains the entire nondegenerate prescribed centre
interval, including its endpoints, so differentiation within that trace is unique. -/
theorem riaBc_centreTrace_uniqueDiff {k : ℕ} {Λ c uIn s X₂ : ℝ}
    {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uIn s X₂) (Geom.dataM uIn s X₂)
      centerLine (phiCenterLog c) Ωd rd φd) (hus : uIn < s)
    (t : ℝ) (ht : (t,t) ∈ d.domain) :
    UniqueDiffWithinAt ℝ {z : ℝ | (z,z) ∈ d.domain} t := by
  apply (uniqueDiffOn_Icc hus t ⟨(d.sub ht).1,(d.sub ht).2.1⟩).mono
  intro z hz
  exact d.contains (Or.inl ⟨rfl,hz.1,hz.2⟩)

end CriticalCollapse.Riabc272
