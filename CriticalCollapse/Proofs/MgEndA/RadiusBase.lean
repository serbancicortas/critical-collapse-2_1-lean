module

public import CriticalCollapse.Proofs.MgEndA.PaperChart
public import CriticalCollapse.Proofs.Mgapp295.RadiusDatum

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology B0 DoubleNull Elem CextO

section
variable {n : ℕ} {Λ κ uIn V0 ε : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
variable
    (hB0Sol :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0Extpos : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include hn hΛ huIn hV0 hB0Sol hB0Extpos

/-- Graph node MG-APP-DATA#radius-map-data:
the entire SOL and EXTPOS predecessor conclusions imply strict outgoing
positivity throughout the physical cone domain. The landed MONO theorem
is applied internally to these same fields. -/
theorem mgApp_radiusPositive_of_inputs :
    ∀ q ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) r q := by
  have hMono := b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hB0Sol
  have hPaper := paperChart_solutionAndPartialV hn huIn hV0 hB0Sol.1
  intro q hq
  by_cases hneg : q.2 < 0
  · have him : q ∈ toUV n '' b0D uIn := by
      rw [toUV_image_b0D (by omega)]
      exact ⟨hq.1,hq.2.1,hq.2.2.1,hneg⟩
    obtain ⟨a,ha,rfl⟩ := him
    have hJ := (centreChartJacobian hn ha.2.2).1
    have hv : 0 < partialV (b0D uIn) (fun q => r (toUV n q)) a :=
      lt_of_lt_of_le (by norm_num) (hMono a ha).2.1
    rw [hPaper.2 a ha] at hv
    exact (div_pos_iff.mp hv).resolve_right (fun h => (not_lt_of_ge hJ.le) h.2) |>.1
  · have he : regionExt uIn V0 ⊆ b0P n uIn V0 := fun q hq =>
      ⟨hq.1,hq.2.1,(b0Vchart_neg (n := n) hq.2.1).le.trans hq.2.2.1,hq.2.2.2⟩
    have hqe : q ∈ regionExt uIn V0 := ⟨hq.1,hq.2.1,le_of_not_gt hneg,hq.2.2.2⟩
    have hEq : regionExt uIn V0 = Ico uIn 0 ×ˢ Icc 0 V0 := by
      ext q
      simp only [regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
      tauto
    have hUD : UniqueDiffOn ℝ (regionExt uIn V0) := by
      rw [hEq]
      exact (uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV0)
    have hd := Model2.partialV_subset he hUD hqe
      (hB0Sol.1.2.2.2.1.differentiableOn (by norm_num) q hq)
    rw [← hd]
    exact (hB0Extpos q hqe).2.trans_le (hB0Extpos q hqe).1

/-- Graph node MG-APP-DATA#radius-map-data,
complete V-chart component: derive C4 radius, positive within derivative,
zero centre, positive endpoint, exact image, C4 inverse and the actual C3
datum from the FULL source predecessors. The separate paper-chart inverse
and its agreement are exported in RadiusCharts. -/
theorem mgAppData_radiusV_of_inputs (hε : 0 < ε)
    (hu : uEps ε ∈ Ico uIn 0) :
    StrictMonoOn (fun V => r (uEps ε,V)) (forwardConeInterval n V0 ε) ∧
    ContDiffOn ℝ 4 (fun V => r (uEps ε,V)) (forwardConeInterval n V0 ε) ∧
    (∀ V ∈ forwardConeInterval n V0 ε,
      derivWithin (fun W => r (uEps ε,W)) (forwardConeInterval n V0 ε) V =
        partialV (b0P n uIn V0) r (uEps ε,V) ∧
      0 < derivWithin (fun W => r (uEps ε,W)) (forwardConeInterval n V0 ε) V) ∧
    r (uEps ε,b0VGamma n (uEps ε)) = 0 ∧
    0 < forwardRadius r V0 ε ∧
    (fun V => r (uEps ε,V)) '' forwardConeInterval n V0 ε = Icc 0 (forwardRadius r V0 ε) ∧
    ContDiffOn ℝ 4 (forwardAreaInverse n r V0 ε) (Icc 0 (forwardRadius r V0 ε)) ∧
    (∀ V ∈ forwardConeInterval n V0 ε, forwardAreaInverse n r V0 ε (r (uEps ε,V)) = V) ∧
    ContDiffOn ℝ 3 (forwardDatum n r φ V0 ε) (Icc 0 (forwardRadius r V0 ε)) := by
  have hmap : MapsTo (fun V : ℝ => (uEps ε,V)) (forwardConeInterval n V0 ε) (b0P n uIn V0) :=
    fun V hV => ⟨hu.1,hu.2,hV.1,hV.2⟩
  have hr : ContDiffOn ℝ 4 (fun V => r (uEps ε,V)) (forwardConeInterval n V0 ε) :=
    hB0Sol.1.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hφ : ContDiffOn ℝ 3 (fun V => φ (uEps ε,V)) (forwardConeInterval n V0 ε) :=
    hB0Sol.1.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hder : ∀ V ∈ forwardConeInterval n V0 ε,
      derivWithin (fun W => r (uEps ε,W)) (forwardConeInterval n V0 ε) V =
        partialV (b0P n uIn V0) r (uEps ε,V) := by
    intro V hV
    exact (B0.hasDerivWithinAt_vslice
      (hB0Sol.1.2.2.2.1.differentiableOn (by norm_num) _ (hmap hV)) hmap).derivWithin
        (uniqueDiffOn_Icc (Mga268.mgApp_cone_endpoints hε hV0) V hV)
  have hpos : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => r (uEps ε,W)) (forwardConeInterval n V0 ε) V := by
    intro V hV
    rw [hder V hV]
    exact mgApp_radiusPositive_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos _ (hmap hV)
  have hzero := (hB0Sol.2.2 (uEps ε) hu).1
  have hchart := Mgapp295.mgAppData_radiusChart hε hV0 hr hzero hpos hφ
  exact ⟨hchart.1,hr,fun V hV => ⟨hder V hV,hpos V hV⟩,hzero,
    Mga268.mgApp_forwardRadius_pos hε hV0 hr.continuousOn hzero hpos,
    hchart.2.1,hchart.2.2.1,hchart.2.2.2.1,hchart.2.2.2.2⟩

end
end CriticalCollapse.MgEndA
