module

public import CriticalCollapse.Proofs.RrChainC.WeightUniform
public import CriticalCollapse.Proofs.RrChainB.Chart
public import CriticalCollapse.Section4.PhiA

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set NCData Elem Rrx294 RrChainA

/-- Source RR-64-B §1.3: the actual first strip in the original (u,v)
coordinates, including the matching curve and both null edges. -/
noncomputable def firstStrip (c Λ uIn eps : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ regionIIEps uIn (uEps eps) c Λ eps ∧ p.2 ≤ epsilonSeam c Λ eps}

/-- Source RR-64-B §1.3: the real similarity index of the epsilon
solution. No integral restriction is imposed on this index. -/
noncomputable def firstStripIndex (c eps : ℝ) : ℝ :=
  1/(2*(1-(cEps c eps)^2))

/-- Source RR-64-B §1.3: the negative outgoing power coordinate. -/
noncomputable def firstStripPowerV (c eps v : ℝ) : ℝ :=
  -|v|^(1/(2*firstStripIndex c eps))

/-- Source RR-64-B §1.3 and §3.5: the original power coordinate
(false) or its corrected integral-defined coordinate (true), pulled back
along the same physical outgoing ray. -/
noncomputable def firstStripChart (c Λ eps : ℝ) (H : ℝ → ℝ)
    (corrected : Bool) (v : ℝ) : ℝ :=
  if corrected then RrChainB.renormalizedV H
    (firstStripPowerV c eps (epsilonSeam c Λ eps)) (firstStripPowerV c eps v)
  else firstStripPowerV c eps v

/-- Source RR-64-B §1.3 and RR-F1-DOWNSTREAM (3.2): the coefficient
of partial_v in the outgoing derivative, pulled back from either chart. -/
noncomputable def firstStripJacobian (c eps : ℝ) (H : ℝ → ℝ)
    (corrected : Bool) (v : ℝ) : ℝ :=
  2*firstStripIndex c eps*|v|^((cEps c eps)^2)*
    (if corrected then Real.exp (-H (firstStripPowerV c eps v)) else 1)

/-- Source RR-64-B §1.3: the outgoing derivative in either chart,
using the frozen within-domain partial_v in the physical coordinates. -/
noncomputable def firstStripDerivative (S : Set (ℝ × ℝ)) (c eps : ℝ)
    (H : ℝ → ℝ) (corrected : Bool) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  firstStripJacobian c eps H corrected p.2*partialV S f p

/-- Source RR-64-B §1.3 and §3.5: the corrected lapse logarithm,
equal to log Omega-hat squared and to log Omega-bar squared minus H
when both are pulled back to the physical coordinates. -/
noncomputable def firstStripLogLapse (c eps : ℝ)
    (H : ℝ → ℝ) (Omega : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.log (firstStripJacobian c eps H false p.2*Omega p)-H (firstStripPowerV c eps p.2)

/-- Source RR-64-B §1.3, E8, and source L.1431--1433: the actual
scalar error against the first-strip approximation with the epsilon
solution's own scalar and theta traces on the matching curve. -/
noncomputable def firstStripPsi (S : Set (ℝ × ℝ)) (c Λ eps : ℝ)
    (r phi : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  phi p-phiA (cEps c eps) Λ
    (fun v => let q := (inverseEpsilonCurve c Λ eps v,v)
      Real.sqrt (r q)*partialV S phi q/partialV S r q)
    (fun u => phi (u,vCurveEps c Λ eps u)) p

/-- Graph node RR-64-B-W (RR-64-B §1.3): the exact real-parameter
power-chart weight identity used when projecting the full B1 conclusion. -/
theorem rr64bW_powerChartWeight {c eps v : ℝ}
    (ha : (cEps c eps)^2 < 1) :
    |firstStripPowerV c eps v|^(2*firstStripIndex c eps-1) = |v|^((cEps c eps)^2) := by
  have hd : 0 < 2*(1-(cEps c eps)^2) := by linarith
  have hm : 0 < firstStripIndex c eps := one_div_pos.mpr hd
  have he : (1/(2*firstStripIndex c eps))*(2*firstStripIndex c eps-1) = (cEps c eps)^2 := by
    unfold firstStripIndex
    field_simp [(sub_pos.mpr ha).ne']
    ring
  unfold firstStripPowerV
  rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg v),he]

end CriticalCollapse.RrChainC
