module

public import CriticalCollapse.Proofs.RrChainB.CurveScalarTraceIdentity
public import CriticalCollapse.Proofs.Prio12.FirstStripClosedWaveTraces
public import CriticalCollapse.Proofs.Riixi300.RiiXi

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set Riixi300

/-- RR-64-A (B2). Construct the approximate scalar on the literal closed
first strip using only the closed Region I curve data. Its derivatives
agree with those from the trace extension even at the top corner. -/
theorem rr64A_closedCurveScalar {c L a b : ℝ} {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ}
    (hc : c ≠ 0) (hc1 : c^2 < 1) (hL : L < 0) (hab : a < b) (hb : b < 0)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hcurve : ∀ u ∈ Icc a b, (u,vCurve c L u) ∈ D ∧
      0 < r (u,vCurve c L u) ∧ 0 < partialV D r (u,vCurve c L u)) :
    let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (vCurve c L p.1) (vCurve c L b)}
    let θC := fun v => Real.sqrt (r (uCurve c L v,v))*partialV D φ (uCurve c L v,v) /
      partialV D r (uCurve c L v,v)
    let F := phiA c L θC (fun u => φ (u,vCurve c L u))
    UniqueDiffOn ℝ S ∧ ContDiffOn ℝ 2 F S ∧
    ∀ u ∈ Icc a b,
      let p := (u,vCurve c L u)
      let k := Riid288.curveK c L*(c^2+2)*|u|^(c^2+1)
      F p = φ p ∧
      partialV S F p = (Real.sqrt (r p)*partialV D φ p/partialV D r p) *
        dvRA c L p / Real.sqrt (|u|/2) ∧
      partialU D φ p-partialU S F p = -k*(partialV D φ p-partialV S F p) := by
  intro S θC F
  let R := regionII c L a
  have hvc (u : ℝ) (hu : u < 0) := xi_vCurve_neg_of_neg hc hL hu
  have hInv := Riid288.uCurve_vCurve (sq_pos_of_ne_zero hc) hL hb
  have hUpper {u : ℝ} (hu : u ≤ b) : vCurve c L u ≤ vCurve c L b := by
    exact (xi_vCurve_le_iff_le_uCurve hc hL (hu.trans_lt hb) (hvc b hb)).2
      (hInv.symm ▸ hu)
  have hSub : S ⊆ R := fun p hp => ⟨hp.1.1,hp.1.2.trans_lt hb,hp.2.1,
    hp.2.2.trans_lt (hvc b hb)⟩
  have heq : S = regionIIBootXi c L a a (vCurve c L b) := by
    ext p
    constructor
    · intro hp
      exact ⟨hSub hp,hp.1.1,hInv.symm ▸ hp.1.2,hp.2.2⟩
    · intro hp
      exact ⟨⟨hp.2.1,hInv ▸ hp.2.2.1⟩,hp.1.2.2.1,hp.2.2.2⟩
  have ha : a < 0 := hab.trans hb
  have hBase : (a,vCurve c L b) ∈ R := ⟨le_rfl,ha,hUpper hab.le,hvc b hb⟩
  have hS : UniqueDiffOn ℝ S := by
    rw [heq]
    exact (regionIIBootXi_calculus hc hL hBase (hInv.symm ▸ hab)).1
  obtain ⟨θE,φE,hθE,hφE,hθEq,hφEq,hReg,hEq⟩ :=
    Prio12.rr64A_closedWaveTraces hc hc1 hL hab hb hD hr hφ hcurve
  let FE := phiA c L θE φE
  have htr : ∀ u ∈ Icc a b, θE (vCurve c L u) =
      Real.sqrt (r (u,vCurve c L u))*partialV D φ (u,vCurve c L u) /
        partialV D r (u,vCurve c L u) := by
    intro u hu
    have hmem : vCurve c L u ∈ Icc (vCurve c L a) (vCurve c L b) := by
      refine ⟨?_,hUpper hu.2⟩
      exact (xi_vCurve_le_iff_le_uCurve hc hL ha (hvc u (hu.2.trans_lt hb))).2
        ((Riid288.uCurve_vCurve (sq_pos_of_ne_zero hc) hL (hu.2.trans_lt hb)).symm ▸ hu.1)
    rw [hθEq hmem]
    simp only [Riid288.uCurve_vCurve (sq_pos_of_ne_zero hc) hL (hu.2.trans_lt hb)]
  have H := rr64A_curveScalarTraceIdentity hc hc1 hL hab hb (hφ.differentiableOn (by norm_num))
    (fun _ hu => (hcurve _ hu).1) hθE (hφE.of_le (by norm_num)) htr (fun _ hu => hφEq hu)
  refine ⟨hS,(hReg.mono hSub).congr (fun _ hp => (hEq hp).symm),?_⟩
  intro u hu p k
  have hp : p ∈ S := ⟨hu,le_rfl,hUpper hu.2⟩
  have hDF := hReg.differentiableOn (by norm_num) p (hSub hp)
  have hDeriv : fderivWithin ℝ F S p = fderivWithin ℝ FE R p :=
    (fderivWithin_congr (fun q hq => (hEq hq).symm) (hEq hp).symm).trans
      (fderivWithin_subset hSub (hS p hp) hDF)
  have hU : partialU S F p = partialU R FE p := by rw [partialU,partialU,hDeriv]
  have hV : partialV S F p = partialV R FE p := by rw [partialV,partialV,hDeriv]
  obtain ⟨hval,hout,hin⟩ := H u hu
  exact ⟨(hEq hp).symm.trans hval,hV.trans hout,by rw [hU,hV]; exact hin⟩

end CriticalCollapse.RrChainB
