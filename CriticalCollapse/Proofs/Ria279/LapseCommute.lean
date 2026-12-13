module

public import CriticalCollapse.Proofs.Rij276.LapseIdentity

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact

/-- Graph node RIB-LAPSE2, equation (2.0.2) (RI-GAPS-B L115–117,
L164–172): differentiating the exact lapse-wave difference requires only
C3 scalar and C2 lapse regularity on D. No third lapse derivative or
quantitative second scalar estimate is assumed in this identity. -/
theorem ribLapse2_waveDerivative {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hφ3 : ContDiffOn ℝ 3 φ D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hcl : p ∈ closure (interior D)) :
    let f := fun q => φ q-phi c q
    partialV D (partialU D (partialV D (Rij276.logLapseError Ω c))) p =
      -(partialU D (partialV D f) p*partialV D φ p+
        partialU D (partialV D (phi c)) p*partialV D f p+
        partialU D f p*partialV D (partialV D φ) p+
        partialU D (phi c) p*partialV D (partialV D f) p)+(Λ/2)*partialV D Ω p := by
  intro f
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD0 hs.2.1
  have hg3 : ContDiffOn ℝ 3 (phi c) D :=
    ((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0
  have hf3 : ContDiffOn ℝ 3 f D := hφ3.sub hg3
  have hf2 : ContDiffOn ℝ 2 f D := hf3.of_le (by norm_num)
  have hφ2 : ContDiffOn ℝ 2 φ D := hφ3.of_le (by norm_num)
  have hg2 : ContDiffOn ℝ 2 (phi c) D := hg3.of_le (by norm_num)
  have hpu := differentiableWithinAt_partialU hφ2 hs.2.1 hp
  have hpv := differentiableWithinAt_partialV hφ2 hs.2.1 hp
  have hfu := differentiableWithinAt_partialU hf2 hs.2.1 hp
  have hfv := differentiableWithinAt_partialV hf2 hs.2.1 hp
  have hgu := differentiableWithinAt_partialU hg2 hs.2.1 hp
  have hgv := differentiableWithinAt_partialV hg2 hs.2.1 hp
  have dΩ := hs.2.2.1.differentiableOn (by norm_num) p hp
  have he : EqOn (partialU D (partialV D (Rij276.logLapseError Ω c)))
      (fun q => (Λ/2)*Ω q-partialU D φ q*partialV D f q-
        partialU D f q*partialV D (phi c) q) D := by
    intro q hq
    rw [Rij276.rr63aC1_lapseWave hs hD0 hq]
    ring
  have hs1 := partialV_sub (hs.2.1 p hp) ((dΩ.const_mul (Λ/2)).sub (hpu.mul hfv)) (hfu.mul hgv)
  have hs2 := partialV_sub (hs.2.1 p hp) (dΩ.const_mul (Λ/2)) (hpu.mul hfv)
  have hm1 := partialV_mul (hs.2.1 p hp) hpu hfv
  have hm2 := partialV_mul (hs.2.1 p hp) hfu hgv
  simp only [Pi.sub_def,Pi.mul_def] at hs1 hs2 hm1 hm2
  rw [partialV_congr he hp,hs1,hs2,hm1,hm2,
    GT03.partialV_const_mul (Λ/2) (hs.2.1 p hp) dΩ,
    ← partialU_partialV_comm hφ2 hs.2.1 hp hcl,
    ← partialU_partialV_comm hf2 hs.2.1 hp hcl]
  have eu := partialU_sub (hs.2.1 p hp) (hφ3.differentiableOn (by norm_num) p hp)
    (hg3.differentiableOn (by norm_num) p hp)
  have ev := partialV_sub (hs.2.1 p hp) (hφ3.differentiableOn (by norm_num) p hp)
    (hg3.differentiableOn (by norm_num) p hp)
  have euv : partialU D (partialV D f) p =
      partialU D (partialV D φ) p-partialU D (partialV D (phi c)) p := by
    have e : EqOn (partialV D f) (fun q => partialV D φ q-partialV D (phi c) q) D := by
      intro q hq
      exact partialV_sub (hs.2.1 q hq) (hφ3.differentiableOn (by norm_num) q hq)
        (hg3.differentiableOn (by norm_num) q hq)
    rw [partialU_congr e hp,partialU_sub (hs.2.1 p hp) hpv hgv]
  have evv : partialV D (partialV D f) p =
      partialV D (partialV D φ) p-partialV D (partialV D (phi c)) p := by
    have e : EqOn (partialV D f) (fun q => partialV D φ q-partialV D (phi c) q) D := by
      intro q hq
      exact partialV_sub (hs.2.1 q hq) (hφ3.differentiableOn (by norm_num) q hq)
        (hg3.differentiableOn (by norm_num) q hq)
    rw [partialV_congr e hp,partialV_sub (hs.2.1 p hp) hpv hgv]
  change partialU D f p = _ at eu
  change partialV D f p = _ at ev
  rw [eu,ev,euv,evv]
  ring

end CriticalCollapse.Ria279
