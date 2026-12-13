module

public import CriticalCollapse.Proofs.RrChainB.I2CoveredDevelopment

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- RR-63-DC2-I2 (RR-63D-C2 §2.4) and the prescribed cone of
Definition 6.1: once the backward development covers a truncated incoming slice,
its restriction provides the standing source fields on that slice. Cone normalization,
tangential data and all centre data are inherited from the same fields. -/
theorem rr63Dc2I2_restrictMixedSlice {uIn t a b X c L eps : ℝ}
    (hu : t < a) (ha : a < 0) (hL : L < 0) (hc : cEps c eps ≠ 0)
    (hb : b = vCurveEps c L eps a) (hab : a < b) (hbX : b ≤ X)
    {BG : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    (hB : IsDoubleNullSolution 3 L BG O r phi)
    (hdB : HasCenterData BG (phiCenterLog c) O r phi)
    (hcone : ∀ v ∈ Icc a b, (a,v) ∈ BG ∧ 0 < partialV BG r (a,v))
    {XL : ℝ → ℝ × ℝ × ℝ}
    (htrace : ∀ v ∈ Icc a b, (XL v).1 = r (a,v) ∧ (XL v).2.2 = (1-eps)*phi (a,v))
    (d : LocRi191.BackwardDevelopment 3 L (Geom.kM uIn a X) (Geom.dataM uIn a X)
      centerLine (phiCenterLog (cEps c eps))
      (fun p => Real.exp (Gcc258.mixedDatum a (phiCenterLog (cEps c eps)) XL p).2.1)
      (fun p => (Gcc258.mixedDatum a (phiCenterLog (cEps c eps)) XL p).1)
      (fun p => (Gcc258.mixedDatum a (phiCenterLog (cEps c eps)) XL p).2.2))
    (hd : HasCenterData d.domain (phiCenterLog (cEps c eps)) d.lapse d.radius d.scalar)
    (hcover : regionIEps t a c L eps ⊆ d.domain) :
    ∃ S : NonCollapsingSolutionData a b eps L,
      S.domain = BG ∧ S.domainEps = regionIEps t a c L eps ∧
      S.OmegaSq = O ∧ S.radius = r ∧ S.phi = phi ∧
      S.OmegaEpsSq = d.lapse ∧ S.radiusEps = d.radius ∧ S.phiEps = d.scalar ∧
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c))
        S.OmegaEpsSq S.radiusEps S.phiEps := by
  let D := regionIEps t a c L eps
  have hD : UniqueDiffOn ℝ D := rr63Dc2I2_regionUniqueDiff hu ha hL hc (hb ▸ hab)
  have hs := Model2.isDoubleNullSolution_mono d.solution hcover hD
  have hs2 : IsDoubleNullSolution 2 L d.domain d.lapse d.radius d.scalar :=
    ⟨le_rfl,d.solution.2.1,d.solution.2.2.1.of_le (by norm_num),
      d.solution.2.2.2.1.of_le (by norm_num),d.solution.2.2.2.2.1.of_le (by norm_num),
      d.solution.2.2.2.2.2⟩
  have hdD := LocRi191.hasCenterData_restrict hs2 hd hcover hD
  have hline (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ D :=
    ⟨hu.le,le_rfl,hv.1,hv.2.trans_eq hb⟩
  have hlineM (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ Geom.dataM uIn a X :=
    Or.inr ⟨rfl,hv.1,hv.2.trans hbX⟩
  have haa : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hvertex := hdB.2 (a,a) (hcone a haa).1 rfl
  let S : NonCollapsingSolutionData a b eps L :=
    { domain := BG
      domainEps := D
      OmegaSq := O
      OmegaEpsSq := d.lapse
      radius := r
      radiusEps := d.radius
      phi := phi
      phiEps := d.scalar
      hab := hab
      solution := hB
      solutionEps := hs
      cone := fun v hv => (hcone v hv).1
      coneEps := hline
      radius_data := fun v hv =>
        (by simpa only [Gcc258.mixedDatum,Prod.fst,ite_true] using d.data.2.1 (hlineM v hv) :
          d.radius (a,v) = (XL v).1).trans (htrace v hv).1
      scalar_data := fun v hv =>
        (by simpa only [Gcc258.mixedDatum,Prod.fst,Prod.snd,ite_true] using d.data.2.2 (hlineM v hv) :
          d.scalar (a,v) = (XL v).2.2).trans (htrace v hv).2
      dRadius_pos := fun v hv => (hcone v hv).2
      Omega_vertex := hvertex.2.2.2.2.1
      OmegaEps_vertex := (hdD.2 (a,a) (hline a haa) rfl).2.2.2.2.1
      dRadius_vertex := hvertex.1 }
  exact ⟨S,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hdB,hdD⟩


end CriticalCollapse.RrChainB
