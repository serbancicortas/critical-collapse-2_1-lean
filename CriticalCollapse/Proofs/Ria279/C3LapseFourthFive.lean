module

public import CriticalCollapse.Proofs.Ria279.C3LapseIdentityFive
public import CriticalCollapse.Proofs.Ria279.LapseCentreFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull

/-- Graph node P:main-proposition-region-i#c3-lapse-estimates,
manuscript ordering of the fourth mixed derivative (arXiv v1 L.1266–1267). -/
theorem ribC3lapse_fourth_commute {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 4 f D)
    (hcl : ∀ q ∈ D, q ∈ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (partialV D (partialV D f))) p =
      partialV D (partialV D (partialU D (partialV D f))) p := by
  have hf3 : ContDiffOn ℝ 3 f D := hf.of_le (by norm_num)
  have he : EqOn (partialU D (partialV D (partialV D f)))
      (partialV D (partialU D (partialV D f))) D :=
    fun q hq => ribLapse2_commute_third5 hD hf3 hq (hcl q hq)
  have hfvv2 := contDiffOn_partialV (n := 2) (contDiffOn_partialV (n := 3) hf hD) hD
  rw [partialU_partialV_comm hfvv2 hD hp (hcl p hp),partialV_congr he hp]

/-- Graph node P:main-proposition-region-i#c3-lapse-estimates,
subtraction of fourth mixed logarithmic derivatives (arXiv v1 L.1266–1267). -/
theorem ribC3lapse_fourth_sub {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 4 f D) (hg : ContDiffOn ℝ 4 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (partialV D (partialV D (fun q => f q-g q)))) p =
      partialU D (partialV D (partialV D (partialV D f))) p-
      partialU D (partialV D (partialV D (partialV D g))) p := by
  have he : EqOn (partialV D (partialV D (partialV D (fun q => f q-g q))))
      (fun q => partialV D (partialV D (partialV D f)) q-partialV D (partialV D (partialV D g)) q) D :=
    fun q hq => ribC3lapse_third_sub hD (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) hq
  have hfv := contDiffOn_partialV (n := 3) hf hD
  have hgv := contDiffOn_partialV (n := 3) hg hD
  have hfvv := contDiffOn_partialV (n := 2) hfv hD
  have hgvv := contDiffOn_partialV (n := 2) hgv hD
  rw [partialU_congr he hp,partialU_sub (hD p hp)
    (differentiableWithinAt_partialV hfvv hD hp) (differentiableWithinAt_partialV hgvv hD hp)]

end CriticalCollapse.Ria279
