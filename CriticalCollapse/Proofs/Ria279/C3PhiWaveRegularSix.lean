module

public import CriticalCollapse.Proofs.Ria279.C3PhiWaveIdentitySix

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Rij276

/-- Graph node RIB-C3PHI, regularity for equation 2.5.1
(RI-GAPS-B L256–264,L306–308): on any positive-radius source domain,
the weighted wave source is C2 although only C3 radius and C2 lapse
and scalar regularity are used. -/
theorem ribC3phi_waveRegular6 {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hlt : ∀ q ∈ D, q.1 < q.2) (hrp : ∀ q ∈ D, 0 < r q) :
    ContDiffOn ℝ 2 (partialU D (partialV D
      (fun q => Real.sqrt (r q)*(φ q-phi c q)))) D := by
  let f := fun q => φ q-phi c q
  let S := fun q => Real.sqrt (r q)
  let H := fun q => partialU D r q*partialV D r q/(S q)^3
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hS : ContDiffOn ℝ 2 S D := (hs.2.2.2.1.of_le (by norm_num)).sqrt (fun q hq => (hrp q hq).ne')
  have hF : ContDiffOn ℝ 2 (scalarForcing D r c) D := fun q hq =>
    ribF2_forcing_regular hs hD0 hq ((garfExact_radius_sign (hD0 hq)).2.1.mpr (hlt q hq)).ne'
  have hH : ContDiffOn ℝ 2 H D :=
    ((contDiffOn_partialU (n := 2) hs.2.2.2.1 hs.2.1).mul
      (contDiffOn_partialV (n := 2) hs.2.2.2.1 hs.2.1)).div (hS.pow 3)
      (fun q hq => pow_ne_zero 3 (Real.sqrt_pos.mpr (hrp q hq)).ne')
  have hg : ContDiffOn ℝ 2 (fun q => scalarForcing D r c q/(2*S q)+
      (Λ/4)*(f q*S q*Ω q)+ -(f q*H q)/4) D := ((hF.div (contDiffOn_const.mul hS)
      (fun q hq => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hrp q hq)).ne')).add
      (contDiffOn_const.mul ((hf.mul hS).mul hs.2.2.1))).add
      ((hf.mul hH).neg.div contDiffOn_const (fun _ _ => by norm_num : ∀ q ∈ D, (4:ℝ) ≠ 0))
  apply hg.congr
  intro q hq
  have hh := rr63aC1_weightedWave (c := c) hs hD0 hq (hlt q hq) (hrp q hq)
  change partialU D (partialV D (fun z => S z*f z)) q = _ at hh
  rw [hh]
  dsimp only [f,S,H,Pi.add_def,Pi.mul_def,Pi.div_def,Pi.neg_apply]
  generalize heS : Real.sqrt (r q) = s
  have hsq : s^2 = r q := by rw [← heS]; exact Real.sq_sqrt (hrp q hq).le
  rw [← hsq]
  field_simp
  ring

end CriticalCollapse.Ria279
