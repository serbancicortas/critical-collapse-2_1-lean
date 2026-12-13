module

public import CriticalCollapse.Proofs.AxcK3.Geometry

@[expose] public section

namespace CriticalCollapse.AxcK3Verified

open Set Real

/-- The supremum `sup(A/B)` in Lemma K (K1), CTMAIN-ORDER §B.3 L.263. -/
noncomputable def ratioQSup (η : ℝ) (r : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun z => radiusA η r z / radiusB η r z) '' quadrant η)

/-- The supremum `sup(B/A)` in Lemma K (K1)-(K2), CTMAIN-ORDER §B.3 L.263-L.264. -/
noncomputable def ratioPSup (η : ℝ) (r : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun z => radiusB η r z / radiusA η r z) '' quadrant η)

/-- The horizontal section supremum in Lemma K (K1), CTMAIN-ORDER §B.3 L.263. -/
noncomputable def sectionQSup (p : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  sSup ((fun t => |p (t, y)|) '' Icc 0 x)

/-- The vertical section supremum in Lemma K (K1), CTMAIN-ORDER §B.3 L.263. -/
noncomputable def sectionPSup (p : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  sSup ((fun t => |p (x, t)|) '' Icc 0 y)

namespace Radius

variable {η a b κ : ℝ} (R : Radius η a b κ)

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.263):
each horizontal coefficient ratio is bounded by its supremum. -/
theorem le_ratioQSup {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    radiusA η R.r z / radiusB η R.r z ≤ ratioQSup η R.r := by
  exact le_csSup ⟨AxcK.axcRho κ * a / b, by
    rintro v ⟨w, hw, rfl⟩
    exact (R.ratios_le hw).1⟩ ⟨z, hz, rfl⟩

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.263):
each vertical coefficient ratio is bounded by its supremum. -/
theorem le_ratioPSup {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    radiusB η R.r z / radiusA η R.r z ≤ ratioPSup η R.r := by
  exact le_csSup ⟨AxcK.axcRho κ * b / a, by
    rintro v ⟨w, hw, rfl⟩
    exact (R.ratios_le hw).2⟩ ⟨z, hz, rfl⟩

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K3), L.276):
the horizontal ratio supremum obeys (G4). -/
theorem ratioQSup_le : ratioQSup η R.r ≤ AxcK.axcRho κ * a / b := by
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨⟨le_rfl, R.eta_pos.le⟩, ⟨le_rfl, R.eta_pos.le⟩⟩, rfl⟩⟩
  · rintro v ⟨w, hw, rfl⟩
    exact (R.ratios_le hw).1

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K3), L.276):
the vertical ratio supremum obeys (G4). -/
theorem ratioPSup_le : ratioPSup η R.r ≤ AxcK.axcRho κ * b / a := by
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨⟨le_rfl, R.eta_pos.le⟩, ⟨le_rfl, R.eta_pos.le⟩⟩, rfl⟩⟩
  · rintro v ⟨w, hw, rfl⟩
    exact (R.ratios_le hw).2

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K3), L.276):
both coefficient-ratio suprema are nonnegative. -/
theorem ratioSup_nonneg : 0 ≤ ratioQSup η R.r ∧ 0 ≤ ratioPSup η R.r := by
  have h0 : (0, 0) ∈ quadrant η := ⟨⟨le_rfl, R.eta_pos.le⟩, ⟨le_rfl, R.eta_pos.le⟩⟩
  have hp := R.coefficients_pos h0
  exact ⟨(div_pos hp.1 hp.2).le.trans (R.le_ratioQSup h0),
    (div_pos hp.2 hp.1).le.trans (R.le_ratioPSup h0)⟩

end Radius

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.263):
the horizontal section supremum bounds every point of the section. -/
theorem gtAxc_le_sectionQSup {η x y : ℝ} {p : ℝ × ℝ → ℝ}
    (hp : IsTransportField η p) (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η)
    {t : ℝ} (ht : t ∈ Icc 0 x) : |p (t, y)| ≤ sectionQSup p x y := by
  rcases hp.2 with ⟨S, hS⟩
  exact le_csSup ⟨S, by
    rintro v ⟨w, hw, rfl⟩
    exact hS (w, y) ⟨⟨hw.1, hw.2.trans hx.2⟩, hy⟩⟩ ⟨t, ht, rfl⟩

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.263):
the vertical section supremum bounds every point of the section. -/
theorem gtAxc_le_sectionPSup {η x y : ℝ} {p : ℝ × ℝ → ℝ}
    (hp : IsTransportField η p) (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η)
    {t : ℝ} (ht : t ∈ Icc 0 y) : |p (x, t)| ≤ sectionPSup p x y := by
  rcases hp.2 with ⟨S, hS⟩
  exact le_csSup ⟨S, by
    rintro v ⟨w, hw, rfl⟩
    exact hS (x, w) ⟨hx, ⟨hw.1, hw.2.trans hy.2⟩⟩⟩ ⟨t, ht, rfl⟩

end CriticalCollapse.AxcK3Verified
