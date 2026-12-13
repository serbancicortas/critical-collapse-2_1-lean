module

public import CriticalCollapse.Proofs.Rij276.SourceGeometry
public import CriticalCollapse.Proofs.Rij276.CentreWeighted
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.Rij276
open Set GarfExact DoubleNull

/-- Paper L1143 (RR-63A-CLOSE L229): the logarithmic squared-lapse
error relative to the Garfinkle solution with the same centre data. -/
noncomputable def logLapseError (Ω : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.log (Ω p)-Real.log (lapse c p)

/-- Graph node RR-63A-C1, lapse forcing in clause 6.6
(RR-63A-CLOSE L229–232; arXiv v1 L.1202): subtracting the two lapse wave
equations gives the actual source forcing Q_Omega. The identity is
within the common solution domain, including its boundary. -/
theorem rr63aC1_lapseWave {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (logLapseError Ω c)) p =
      -(partialU D φ p*partialV D (fun q => φ q-phi c q) p +
        partialU D (fun q => φ q-phi c q) p*partialV D (phi c) p) + (Λ/2)*Ω p := by
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD0 hs.2.1
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D :=
    hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')
  have df := hs.2.2.2.2.1.differentiableOn (by norm_num) p hp
  have dg := hG.2.2.2.2.1.differentiableOn (by norm_num) p hp
  have ev : EqOn (partialV D (logLapseError Ω c))
      (fun q => partialV D (fun z => Real.log (Ω z)) q -
        partialV D (fun z => Real.log (lapse c z)) q) D := by
    intro q hq
    exact partialV_sub (hs.2.1 q hq) (hlog.differentiableOn (by norm_num) q hq)
      (hlogG.differentiableOn (by norm_num) q hq)
  rw [partialU_congr ev hp,partialU_sub (hs.2.1 p hp)
    (differentiableWithinAt_partialV hlog hs.2.1 hp)
    (differentiableWithinAt_partialV hlogG hs.2.1 hp),
    partialU_sub (hs.2.1 p hp) df dg,partialV_sub (hs.2.1 p hp) df dg]
  have hw := (hs.2.2.2.2.2.2 p hp).2.2.1
  have hg := (hG.2.2.2.2.2.2 p hp).2.2.1
  linear_combination hw/2-hg/2

end CriticalCollapse.Rij276
