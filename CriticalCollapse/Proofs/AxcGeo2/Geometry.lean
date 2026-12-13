module

public import CriticalCollapse.Proofs.AxcK3.Geometry
public import CriticalCollapse.Proofs.AxcK.LemmaK

@[expose] public section

namespace CriticalCollapse.AxcGeo2

open Set MeasureTheory AxcK3Verified

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3, (G3), L.255):
the radius is strictly increasing along every horizontal section. -/
theorem gtAxcGeometry_strictMono_x {η a b κ : ℝ} (R : Radius η a b κ)
    {y : ℝ} (hy : y ∈ Icc 0 η) : StrictMonoOn (fun x => R.r (x, y)) (Icc 0 η) := by
  intro l hl u hu hlu
  have h := (R.increment_x hl hu hlu.le hy).1
  have hp : 0 < (1 - κ) * b * (u - l) :=
    mul_pos (mul_pos (by linarith [R.kappa_le_half]) R.b_pos) (sub_pos.mpr hlu)
  linarith

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3, (G3), L.255):
the radius is strictly increasing along every vertical section. -/
theorem gtAxcGeometry_strictMono_y {η a b κ : ℝ} (R : Radius η a b κ)
    {x : ℝ} (hx : x ∈ Icc 0 η) : StrictMonoOn (fun y => R.r (x, y)) (Icc 0 η) := by
  intro l hl u hu hlu
  have h := (R.increment_y hl hu hlu.le hx).1
  have hp : 0 < (1 - κ) * a * (u - l) :=
    mul_pos (mul_pos (by linarith [R.kappa_le_half]) R.a_pos) (sub_pos.mpr hlu)
  linarith

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3, (G4), L.256):
the two coefficient ratio suprema have the stated unequal-slope bounds. -/
theorem gtAxcGeometry_sup_ratios {η a b κ : ℝ} (R : Radius η a b κ) :
    sSup ((fun z => radiusA η R.r z / radiusB η R.r z) '' quadrant η) ≤
        AxcK.axcRho κ * a / b ∧
    sSup ((fun z => radiusB η R.r z / radiusA η R.r z) '' quadrant η) ≤
        AxcK.axcRho κ * b / a := by
  have h0 : (0, 0) ∈ quadrant η := ⟨⟨le_rfl, R.eta_pos.le⟩, ⟨le_rfl, R.eta_pos.le⟩⟩
  constructor
  · apply csSup_le ((show (quadrant η).Nonempty from ⟨(0, 0), h0⟩).image _)
    rintro _ ⟨z, hz, rfl⟩
    exact (R.ratios_le hz).1
  · apply csSup_le ((show (quadrant η).Nonempty from ⟨(0, 0), h0⟩).image _)
    rintro _ ⟨z, hz, rfl⟩
    exact (R.ratios_le hz).2

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3, Lemma G, L.250-L.258):
all conclusions (G1)-(G4), from precisely the radius and slope hypotheses,
including increments, strict monotonicity, edge comparisons and ratio suprema. -/
theorem gtAxcGeometry {η a b κ : ℝ} (R : Radius η a b κ) :
    (∀ z ∈ quadrant η, (1 - κ) * (b * z.1 + a * z.2) ≤ R.r z ∧
      R.r z ≤ (1 + κ) * (b * z.1 + a * z.2)) ∧
    (∀ z ∈ quadrant η, z ≠ (0, 0) → 0 < R.r z) ∧
    (∀ x ∈ Icc 0 η, ∀ y ∈ Icc 0 η,
      ((1 - κ) * b * x ≤ R.r (x, y) - R.r (0, y) ∧
        R.r (x, y) - R.r (0, y) ≤ (1 + κ) * b * x) ∧
      ((1 - κ) * a * y ≤ R.r (x, y) - R.r (x, 0) ∧
        R.r (x, y) - R.r (x, 0) ≤ (1 + κ) * a * y)) ∧
    (∀ y ∈ Icc 0 η, StrictMonoOn (fun x => R.r (x, y)) (Icc 0 η)) ∧
    (∀ x ∈ Icc 0 η, StrictMonoOn (fun y => R.r (x, y)) (Icc 0 η)) ∧
    (∀ x ∈ Icc 0 η, ∀ y ∈ Icc 0 η, R.r (0, y) ≤ R.r (x, y) ∧
      R.r (x, 0) ≤ R.r (x, y)) ∧
    (sSup ((fun z => radiusA η R.r z / radiusB η R.r z) '' quadrant η) ≤
      AxcK.axcRho κ * a / b ∧
    sSup ((fun z => radiusB η R.r z / radiusA η R.r z) '' quadrant η) ≤
      AxcK.axcRho κ * b / a) := by
  have h0 : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, R.eta_pos.le⟩
  refine ⟨fun z hz => R.linear_bounds hz.1 hz.2, fun _ hz hn => R.pos hz hn,
    ?_, fun _ hy => gtAxcGeometry_strictMono_x R hy,
    fun _ hx => gtAxcGeometry_strictMono_y R hx,
    fun _ hx _ hy => R.edge_le hx hy, gtAxcGeometry_sup_ratios R⟩
  intro x hx y hy
  simpa only [sub_zero] using
    And.intro (R.increment_x h0 hx hx.1 hy) (R.increment_y h0 hy hy.1 hx)

end CriticalCollapse.AxcGeo2
