module

public import CriticalCollapse.Proofs.Ria279.LapseCommute

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Rij276

/-- Graph node RIB-LAPSE2, regularity for (2.2.1)
(RI-GAPS-B L173–179): the actual incoming derivative of the first
log-lapse error derivative is C1 by the lapse wave equation. -/
theorem ribLapse2_forcingRegularity {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hφ3 : ContDiffOn ℝ 3 φ D) :
    ContDiffOn ℝ 1 (partialU D (partialV D (logLapseError Ω c))) D := by
  have hg3 : ContDiffOn ℝ 3 (phi c) D :=
    ((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0
  have hf3 := hφ3.sub hg3
  have hφu : ContDiffOn ℝ 1 (partialU D φ) D := (contDiffOn_partialU (n := 2) hφ3 hs.2.1).of_le (by norm_num)
  have hfu : ContDiffOn ℝ 1 (partialU D (fun q => φ q-phi c q)) D := (contDiffOn_partialU (n := 2) hf3 hs.2.1).of_le (by norm_num)
  have hfv : ContDiffOn ℝ 1 (partialV D (fun q => φ q-phi c q)) D := (contDiffOn_partialV (n := 2) hf3 hs.2.1).of_le (by norm_num)
  have hgv : ContDiffOn ℝ 1 (partialV D (phi c)) D := (contDiffOn_partialV (n := 2) hg3 hs.2.1).of_le (by norm_num)
  have hO : ContDiffOn ℝ 1 Ω D := hs.2.2.1.of_le (by norm_num)
  have hLambda : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => Λ/2) D := contDiffOn_const
  have hreg := ((hφu.mul hfv).add (hfu.mul hgv)).neg.add (hLambda.mul hO)
  apply hreg.congr
  intro p hp
  exact rr63aC1_lapseWave hs hD0 hp

end CriticalCollapse.Ria279
