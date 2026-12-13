module

public import CriticalCollapse.Proofs.Ria279.LapseCrudeSource
public import CriticalCollapse.Proofs.Ria279.LapseB20bAlgebra

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-LAPSE2B, the exact second-derivative lapse subtraction
(RI-GAPS-B L183–189). -/
theorem ribLapse2B_formulaTransfer {a b L LG Lv LGv W WG : ℝ}
    (hW : W = a*(Lv+L^2)) (hWG : WG = b*(LGv+LG^2)) :
    W-WG = (a-b)*(Lv+L^2)+b*((Lv-LGv)+(L-LG)*(L+LG)) := by
  rw [hW,hWG]
  ring

/-- Graph node RIB-LAPSE2B, Garfinkle logarithmic derivative on Region I
(RI-GAPS-B L183–189). -/
theorem ribLapse2B_backgroundTransfer {c K uIn : ℝ}
    (hK : 0 < K) (hcabs : |c| ≤ 1)
    (hD : UniqueDiffOn ℝ (regionK (c^2) K uIn))
    {p : ℝ × ℝ} (hp : p ∈ regionK (c^2) K uIn) :
    |partialV (regionK (c^2) K uIn) (fun q => Real.log (lapse c q)) p| ≤ 1/|p.2| := by
  have hD0 : regionK (c^2) K uIn ⊆ D0 := regionK_subset_D0 hK
  have hG0 := garfExact_solution c 2 le_rfl
  have hlogG0 : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D0 :=
    hG0.2.2.1.log (fun q hq => (hG0.2.2.2.2.2.1 q hq).ne')
  have egV := Model2.partialV_subset hD0 hD hp
    (hlogG0.differentiableOn (by norm_num) p (hD0 hp))
  rw [egV]
  have hh := (GarfEight.garfEight_sourceBounds c hcabs (hD0 hp)).2.2.2.2.2.2.1
  simpa only [Real.rpow_neg_one,one_div] using hh

end CriticalCollapse.Ria279
