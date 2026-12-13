module

public import CriticalCollapse.Proofs.Ria279.C3LapseIdentityFive
public import CriticalCollapse.Proofs.Ria279.LapseCentreFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Rij276

/-- Graph node RIB-C3LAPSE, canonical source Q in B24
(RI-GAPS-B L330–333): subtract the scalar products in the lapse wave
equation, within the actual source domain. -/
theorem ribC3lapse_waveSourceEquation {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) :
    EqOn (partialU D (partialV D (logLapseError Ω c)))
      (fun q => (Λ/2)*Ω q-(partialU D φ q*partialV D φ q-
        partialU D (phi c) q*partialV D (phi c) q)) D := by
  have hg2 : ContDiffOn ℝ 2 (phi c) D :=
    ((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0
  intro p hp
  rw [rr63aC1_lapseWave hs hD0 hp,
    partialU_sub (hs.2.1 p hp) (hs.2.2.2.2.1.differentiableOn (by norm_num) p hp) (hg2.differentiableOn (by norm_num) p hp),
    partialV_sub (hs.2.1 p hp) (hs.2.2.2.2.1.differentiableOn (by norm_num) p hp) (hg2.differentiableOn (by norm_num) p hp)]
  ring

/-- Graph node RIB-C3LAPSE, regularity of the lapse wave source
(RI-GAPS-B L330–333): Q is C2 under C3 scalar and C2 lapse regularity. -/
theorem ribC3lapse_waveSourceRegularity {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hφ3 : ContDiffOn ℝ 3 φ D) :
    ContDiffOn ℝ 2 (partialU D (partialV D (logLapseError Ω c))) D := by
  have hg3 : ContDiffOn ℝ 3 (phi c) D :=
    ((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0
  have hφu := contDiffOn_partialU (n := 2) hφ3 hs.2.1
  have hφv := contDiffOn_partialV (n := 2) hφ3 hs.2.1
  have hgu := contDiffOn_partialU (n := 2) hg3 hs.2.1
  have hgv := contDiffOn_partialV (n := 2) hg3 hs.2.1
  have hc : ContDiffOn ℝ 2 (fun q => (Λ/2)*Ω q) D := contDiffOn_const.mul hs.2.2.1
  have hreg := hc.sub ((hφu.mul hφv).sub (hgu.mul hgv))
  apply hreg.congr
  intro p hp
  exact ribC3lapse_waveSourceEquation hs hD0 hp

/-- Graph node RIB-C3LAPSE, exact product identity in scalar differences
(RI-GAPS-B L330–333). -/
theorem ribC3lapse_product_difference {D : Set (ℝ × ℝ)} {φ g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hφ : ContDiffOn ℝ 3 φ D) (hg : ContDiffOn ℝ 3 g D)
    (hcl : ∀ q ∈ D, q ∈ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    let f := fun q => φ q-g q
    partialV D (partialV D (fun q => partialU D φ q*partialV D φ q-partialU D g q*partialV D g q)) p =
      partialU D (partialV D (partialV D f)) p*partialV D φ p+
      partialU D (partialV D (partialV D g)) p*partialV D f p+
      2*partialU D (partialV D f) p*partialV D (partialV D φ) p+
      2*partialU D (partialV D g) p*partialV D (partialV D f) p+
      partialU D f p*partialV D (partialV D (partialV D φ)) p+
      partialU D g p*partialV D (partialV D (partialV D f)) p := by
  intro f
  have hφ2 : ContDiffOn ℝ 2 φ D := hφ.of_le (by norm_num)
  have hg2 : ContDiffOn ℝ 2 g D := hg.of_le (by norm_num)
  have heV : EqOn (partialV D f) (fun q => partialV D φ q-partialV D g q) D := by
    intro q hq
    exact partialV_sub (hD q hq) (hφ.differentiableOn (by norm_num) q hq) (hg.differentiableOn (by norm_num) q hq)
  have heVV : EqOn (partialV D (partialV D f))
      (fun q => partialV D (partialV D φ) q-partialV D (partialV D g) q) D :=
    fun q hq => ribLapse2_second_sub hD hφ2 hg2 hq
  have eU := partialU_sub (hD p hp) (hφ.differentiableOn (by norm_num) p hp) (hg.differentiableOn (by norm_num) p hp)
  have eUV : partialU D (partialV D f) p = partialU D (partialV D φ) p-partialU D (partialV D g) p := by
    rw [partialU_congr heV hp,partialU_sub (hD p hp)
      (differentiableWithinAt_partialV hφ2 hD hp) (differentiableWithinAt_partialV hg2 hD hp)]
  have eUVV := ribLapse2_third_sub5 hD hφ hg hp
  have eVVV : partialV D (partialV D (partialV D f)) p =
      partialV D (partialV D (partialV D φ)) p-partialV D (partialV D (partialV D g)) p := by
    rw [partialV_congr heVV hp,partialV_sub (hD p hp)
      (differentiableWithinAt_partialV (contDiffOn_partialV (n := 2) hφ hD) hD hp)
      (differentiableWithinAt_partialV (contDiffOn_partialV (n := 2) hg hD) hD hp)]
  change partialU D f p = _ at eU
  change partialU D (partialV D (partialV D f)) p = _ at eUVV
  rw [ribC3lapse_product_second hD hφ hg hcl hp,eUVV,heV hp,eUV,heVV hp,eU,eVVV]

/-- Graph node RIB-C3LAPSE, B24 source identity (RI-GAPS-B L330–333):
all six scalar difference terms and the second lapse term, under H-reg,
without third lapse regularity. -/
theorem ribC3lapse_waveSecond_source {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hφ3 : ContDiffOn ℝ 3 φ D)
    (hcl : ∀ q ∈ D, q ∈ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    let f := fun q => φ q-phi c q
    partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) p =
      -(partialU D (partialV D (partialV D f)) p*partialV D φ p+
      partialU D (partialV D (partialV D (phi c))) p*partialV D f p+
      2*partialU D (partialV D f) p*partialV D (partialV D φ) p+
      2*partialU D (partialV D (phi c)) p*partialV D (partialV D f) p+
      partialU D f p*partialV D (partialV D (partialV D φ)) p+
      partialU D (phi c) p*partialV D (partialV D (partialV D f)) p)+(Λ/2)*partialV D (partialV D Ω) p := by
  intro f
  have hg3 : ContDiffOn ℝ 3 (phi c) D :=
    ((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0
  rw [ribC3lapse_waveSecond hs.2.1 hs.2.2.1 hφ3 hg3 (ribC3lapse_waveSourceEquation hs hD0) hp,
    ribC3lapse_product_difference hs.2.1 hφ3 hg3 hcl hp]

end CriticalCollapse.Ria279
