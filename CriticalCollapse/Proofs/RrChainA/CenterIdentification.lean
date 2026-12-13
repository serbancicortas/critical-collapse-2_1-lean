module

public import CriticalCollapse.Proofs.Rrx294.CenterReference
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Proofs.RrChainA.CurveComparison
public import CriticalCollapse.Proofs.Gcc258.Agreement

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set NCData Elem Rrx294 Ri211 Gcc258 CentreExt

/-- Graph node RR-63-A, source-domain geometry (RR-63A-CLOSE L81–142):
the full centre triangle of any point below the epsilon seam stays in the
actual closed epsilon region. -/
theorem rr63a_centerTriangle {c Λ eps uIn a : ℝ} (hΛ : Λ < 0)
    (hc : cEps c eps ≠ 0) (ha : a < 0) {p : ℝ × ℝ}
    (hp : p ∈ regionIEps uIn a c Λ eps) (hvp : p.2 ≤ a) :
    centreTriangle p.1 p.2 ⊆ regionIEps uIn a c Λ eps := by
  have hK := rrP_curveCoefficient_pos (c := c) (eps := eps) hΛ
  have hreg := Ria279.r63b3srcClipped_epsRegion8 hc ha hp
  have htri := riaEs_region_triangle (sq_nonneg (cEps c eps)) hK hreg
  intro q hq
  have hqreg := htri hq
  refine ⟨hqreg.1,hq.2.1.trans (hq.2.2.trans hvp),hqreg.2.2.1,?_⟩
  rw [rrP_curveFormula hc]
  exact hqreg.2.2.2

/-- Graph node RR-63-A, actual identification (RR-63A-CLOSE L81–142):
the actual epsilon solution equals its centre-data reference on v<=u_epsilon.
Both domains, both source solutions and both full HasCenterData predicates
are retained. Centre-triangle containment and uniqueness are proved here. -/
theorem rr63a_actualIdentification {c Λ eps uIn a : ℝ} (hΛ : Λ < 0)
    (hc : cEps c eps ≠ 0) (ha : a < 0)
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ
      (regionK ((cEps c eps)^2) (curveCoeffEps c Λ eps) uIn) Ω r φ)
    (hd : HasCenterData
      (regionK ((cEps c eps)^2) (curveCoeffEps c Λ eps) uIn)
      (phiCenterLog (cEps c eps)) Ω r φ)
    (hsE : IsDoubleNullSolution 2 Λ (regionIEps uIn a c Λ eps) ΩE rE φE)
    (hdE : HasCenterData (regionIEps uIn a c Λ eps)
      (phiCenterLog (cEps c eps)) ΩE rE φE) :
    EqOn ΩE Ω (regionIEps uIn a c Λ eps ∩ {p | p.2 ≤ a}) ∧
    EqOn rE r (regionIEps uIn a c Λ eps ∩ {p | p.2 ≤ a}) ∧
    EqOn φE φ (regionIEps uIn a c Λ eps ∩ {p | p.2 ≤ a}) := by
  have H (p : ℝ × ℝ) (hp : p ∈ regionIEps uIn a c Λ eps) (hvp : p.2 ≤ a) :
      ΩE p = Ω p ∧ rE p = r p ∧ φE p = φ p := by
    have htri := rr63a_centerTriangle hΛ hc ha hp hvp
    have hreg := Ria279.r63b3srcClipped_epsRegion8 hc ha hp
    have htriR := riaEs_region_triangle (sq_nonneg (cEps c eps))
      (rrP_curveCoefficient_pos (c := c) (eps := eps) hΛ) hreg
    apply gtContC_compareAt hΛ hsE hs hp.2.2.1 htri htriR
    · intro q hq hlt
      exact lt_of_le_of_ne (hdE.1 q hq).1 (fun he => hlt.ne ((hdE.1 q hq).2.mp he.symm))
    · intro q hq hlt
      exact lt_of_le_of_ne (hd.1 q hq).1 (fun he => hlt.ne ((hd.1 q hq).2.mp he.symm))
    · intro t ht
      have hm := htri (show (t,t) ∈ centreTriangle p.1 p.2 from ⟨ht.1,le_rfl,ht.2⟩)
      have hh := hdE.2 (t,t) hm rfl
      exact ⟨(hdE.1 (t,t) hm).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
    · intro t ht
      have hm := htriR (show (t,t) ∈ centreTriangle p.1 p.2 from ⟨ht.1,le_rfl,ht.2⟩)
      have hh := hd.2 (t,t) hm rfl
      exact ⟨(hd.1 (t,t) hm).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  exact ⟨fun p hp => (H p hp.1 hp.2).1,fun p hp => (H p hp.1 hp.2).2.1,
    fun p hp => (H p hp.1 hp.2).2.2⟩

end CriticalCollapse.RrChainA
