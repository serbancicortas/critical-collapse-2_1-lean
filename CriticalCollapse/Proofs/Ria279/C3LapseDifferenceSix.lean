module

public import CriticalCollapse.Proofs.Ria279.C3LapseFirstJetSix

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Rij276

/-- Graph node RIB-C3LAPSE, B25 subtraction (RI-GAPS-B L347–351):
source C2 lapse and C2 first error jet suffice to distribute the third
pure outgoing derivative over background subtraction. -/
theorem ribC3lapse_third_difference_source6 {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hL2 : ContDiffOn ℝ 2 (partialV D (logLapseError Ω c)) D) :
    ∀ p ∈ D, partialV D (partialV D (partialV D (logLapseError Ω c))) p =
      partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p-
      partialV D (partialV D (partialV D (fun q => Real.log (lapse c q)))) p := by
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 3 (by norm_num)) hD0 hs.2.1
  have hF2 := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hG3 := hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')
  have hGv2 := contDiffOn_partialV (n := 2) hG3 hs.2.1
  have heV : EqOn (partialV D (logLapseError Ω c))
      (fun q => partialV D (fun z => Real.log (Ω z)) q-partialV D (fun z => Real.log (lapse c z)) q) D := by
    intro q hq
    exact partialV_sub (hs.2.1 q hq) (hF2.differentiableOn (by norm_num) q hq)
      (hG3.differentiableOn (by norm_num) q hq)
  have hFv2 : ContDiffOn ℝ 2 (partialV D (fun q => Real.log (Ω q))) D := by
    apply (hL2.add hGv2).congr
    intro q hq
    linarith only [heV hq]
  have heVV : EqOn (partialV D (partialV D (logLapseError Ω c)))
      (fun q => partialV D (partialV D (fun z => Real.log (Ω z))) q-
        partialV D (partialV D (fun z => Real.log (lapse c z))) q) D := by
    intro q hq
    rw [partialV_congr heV hq,partialV_sub (hs.2.1 q hq)
      (hFv2.differentiableOn (by norm_num) q hq) (hGv2.differentiableOn (by norm_num) q hq)]
  intro p hp
  rw [partialV_congr heVV hp,partialV_sub (hs.2.1 p hp)
    (differentiableWithinAt_partialV hFv2 hs.2.1 hp)
    (differentiableWithinAt_partialV hGv2 hs.2.1 hp)]

end CriticalCollapse.Ria279
