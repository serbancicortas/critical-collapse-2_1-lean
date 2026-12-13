module

public import Mathlib
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.ThetaA
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section

namespace CriticalCollapse.Rii295

open Set MeasureTheory

/-- Curve data have exactly the source carrier (arXiv v1 L.1395–1398). -/
abbrev CurvePoint (uIn : ℝ) := {u : ℝ // uIn ≤ u ∧ u < 0}

/-- Approximate fields have exactly the source Region II carrier (arXiv v1 L.1402–1416,
L.1427–1438); the cone `v = 0` is excluded. -/
abbrev RegionPoint (c Λ uIn : ℝ) := {p : ℝ × ℝ // p ∈ regionII c Λ uIn}

/-- The matching-curve point in Region II (arXiv v1 L.1395–1398). -/
noncomputable def curvePoint (c Λ uIn : ℝ) (hΛ : Λ < 0) (u : CurvePoint uIn) :
    RegionPoint c Λ uIn :=
  ⟨(u.val, vCurve c Λ u.val), u.property.1, u.property.2, le_rfl, by
    unfold vCurve
    exact neg_neg_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _))
        (Real.rpow_pos_of_pos (abs_pos.mpr u.property.2.ne) _))⟩

/-- The curve lapse of L.1338, restricted to the source curve interval. -/
noncomputable def gammaCa (c Λ uIn : ℝ) (u : CurvePoint uIn) : ℝ :=
  4 * |Λ|⁻¹ * |u.val| ^ (-alphaC c)

/-- The curve datum of L.1339, with the within-`u < 0` curve derivative. -/
noncomputable def theta2DvRaOnC (c Λ uIn : ℝ) (u : CurvePoint uIn) : ℝ :=
  (c ^ 2 + alphaC c) / (|u.val| * derivWithin (vCurve c Λ) (Iio 0) u.val)

/-- The source radius of L.1345, defined only on Region II. -/
noncomputable def rA (c Λ uIn : ℝ) (p : RegionPoint c Λ uIn) : ℝ :=
  -p.val.1 / 2

/-- The source incoming radial derivative of L.1345, only on Region II. -/
noncomputable def duRA (c Λ uIn : ℝ) (_ : RegionPoint c Λ uIn) : ℝ :=
  -(1 / 2)

/-- The exact frozen L.1373–1375 formula, restricted to Region II. The frozen
`CriticalCollapse.gammaA` keeps its approved ambient carrier unchanged. -/
noncomputable def gammaA (c Λ uIn : ℝ) (p : RegionPoint c Λ uIn) : ℝ :=
  CriticalCollapse.gammaA c Λ p.val

/-- Normalization of an arbitrary lapse on the same Region II carrier (L.1350). -/
noncomputable def xiAOf (c Λ uIn : ℝ) (γa : RegionPoint c Λ uIn → ℝ)
    (p : RegionPoint c Λ uIn) : ℝ :=
  γa p / gammaCa c Λ uIn ⟨p.val.1, p.property.1, p.property.2.1⟩

/-- The normalized explicit lapse of L.1350 and L.1373–1375, only on Region II. -/
noncomputable def xiA (c Λ uIn : ℝ) (p : RegionPoint c Λ uIn) : ℝ :=
  xiAOf c Λ uIn (gammaA c Λ uIn) p

/-- The second approximate unknown of L.1355: the within-Region-II logarithmic
v derivative of the same explicit normalized lapse. -/
noncomputable def theta2DvRA (c Λ uIn : ℝ) (p : RegionPoint c Λ uIn) : ℝ :=
  partialV (regionII c Λ uIn)
    (fun q => Real.log (CriticalCollapse.gammaA c Λ q /
      (4 * |Λ|⁻¹ * |q.1| ^ (-alphaC c)))) p.val

/-- The exact frozen outgoing radial formula of L.1404–1406, only on Region II. -/
noncomputable def dvRA (c Λ uIn : ℝ) (p : RegionPoint c Λ uIn) : ℝ :=
  CriticalCollapse.dvRA c Λ p.val

/-- The exact transport integral of L.1427–1429, restricted to Region II. -/
noncomputable def thetaA (c Λ uIn : ℝ) (θC : ℝ → ℝ)
    (p : RegionPoint c Λ uIn) : ℝ :=
  CriticalCollapse.thetaA c Λ θC p.val

/-- The exact frozen integrated formula of L.1431–1433, restricted to Region II.
Its ambient formula and carrier match the pending frozen anchor exactly; the
characterization is proved in `ScalarApprox.lean` as part of this semantic unit. -/
noncomputable def phiA (c Λ uIn : ℝ) (θC φC : ℝ → ℝ)
    (p : RegionPoint c Λ uIn) : ℝ :=
  CriticalCollapse.phiA c Λ θC φC p.val

/-- L.1437: the outgoing derivative is within the actual source Region II. -/
noncomputable def dvPhiA (c Λ uIn : ℝ) (θC φC : ℝ → ℝ)
    (p : RegionPoint c Λ uIn) : ℝ :=
  partialV (regionII c Λ uIn) (CriticalCollapse.phiA c Λ θC φC) p.val

/-- L.1437: the incoming derivative is within the actual source Region II. -/
noncomputable def duPhiA (c Λ uIn : ℝ) (θC φC : ℝ → ℝ)
    (p : RegionPoint c Λ uIn) : ℝ :=
  partialU (regionII c Λ uIn) (CriticalCollapse.phiA c Λ θC φC) p.val

end CriticalCollapse.Rii295
