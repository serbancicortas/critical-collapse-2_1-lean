module

public import CriticalCollapse.Proofs.Rij276.LapseIdentity
public import CriticalCollapse.Proofs.RrChainB.CurvePhysicalChartJets
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set RrChainB

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM T2, L.1714–1719).
In the outgoing power chart, the corrected logarithmic lapse
splits into the normalized Garfinkle lapse and the signed Region I
error. The actual cone anomaly is extended by its seam value. -/
theorem rrF1T2_curveLapseNormalization {D : Set (ℝ × ℝ)}
    {Ω : ℝ × ℝ → ℝ} {H : ℝ → ℝ} {u s c m : ℝ}
    (hm : 0 < m) (hD : D ⊆ GarfExact.D0) (hΩ : ∀ p ∈ D, 0 < Ω p) :
    let v := outgoingPowerInverse m
    let A := fun z => if s < z then H z else H s
    let E := fun p : ℝ × ℝ => Rij276.logLapseError Ω c p - A p.2
    let G := fun w => Real.log (2*m*|w|^(2*m-1)*garfinkleOmega2 c (u,-|w|^(2*m)))
    EqOn (fun w => Real.log ((2*m*|w|^(2*m-1)*Ω (u,v w))*Real.exp (-A (v w))))
      (fun w => G w+E (u,v w)) {w | w < 0 ∧ (u,v w) ∈ D} := by
  intro v A E G w hw
  have hw' : w < 0 := hw.1
  have hp : (u,v w) ∈ D := hw.2
  have hp' := hD hp
  have hv : v w = -|w|^(2*m) := by
    simp only [v,outgoingPowerInverse,abs_of_neg hw']
  have hJ : 0 < 2*m*|w|^(2*m-1) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hw'.ne) _)
  have hΩG : 0 < GarfExact.lapse c (u,v w) :=
    ((GarfExact.garfExact_solution c 2 le_rfl).2.2.2.2.2.1 _ hp')
  have hG : garfinkleOmega2 c (u,-|w|^(2*m)) = GarfExact.lapse c (u,v w) := by
    rw [← hv]
    exact GarfProv.lapse_eq c hp'
  change Real.log ((2*m*|w|^(2*m-1)*Ω (u,v w))*Real.exp (-A (v w))) = G w+E (u,v w)
  dsimp only [G,E,Rij276.logLapseError]
  rw [hG, Real.log_mul (mul_pos hJ (hΩ _ hp)).ne' (Real.exp_pos _).ne',
    Real.log_mul hJ.ne' (hΩ _ hp).ne', Real.log_mul hJ.ne' hΩG.ne', Real.log_exp]
  ring

end CriticalCollapse.RrChainC
