module

public import CriticalCollapse.Proofs.Ria279.LapseCommute

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull

/-- Graph node RIB-LAPSE2, crude B20 forms (RI-GAPS-B L181–182):
the second lapse derivative is the lapse times its second logarithmic
derivative plus the square of its first logarithmic derivative. -/
theorem ribLapse2_second_formula {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : ContDiffOn ℝ 2 Ω D)
    (hpos : ∀ q ∈ D, 0 < Ω q) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D Ω) p = Ω p*(partialV D (partialV D (fun q => Real.log (Ω q))) p+
      (partialV D (fun q => Real.log (Ω q)) p)^2) := by
  have hlog := hΩ.log (fun q hq => (hpos q hq).ne')
  have he : EqOn (partialV D Ω)
      (fun q => Ω q*partialV D (fun z => Real.log (Ω z)) q) D := by
    intro q hq
    change partialV D Ω q = Ω q*partialV D (fun z => Real.log (Ω z)) q
    rw [GT03.partialV_log (hD q hq) (hΩ.differentiableOn (by norm_num) q hq) (hpos q hq).ne']
    field_simp [(hpos q hq).ne']
  rw [partialV_congr he hp,partialV_mul (hD p hp)
    (hΩ.differentiableOn (by norm_num) p hp) (differentiableWithinAt_partialV hlog hD hp),he hp]
  ring

/-- Graph node RIB-LAPSE2/B (RI-GAPS-B L180–184): second within-domain
outgoing derivatives distribute over the source background subtraction. -/
theorem ribLapse2_second_sub {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => f q-g q)) p =
      partialV D (partialV D f) p-partialV D (partialV D g) p := by
  have he : EqOn (partialV D (fun q => f q-g q))
      (fun q => partialV D f q-partialV D g q) D := by
    intro q hq
    exact partialV_sub (hD q hq) (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq)
  rw [partialV_congr he hp,partialV_sub (hD p hp)
    (differentiableWithinAt_partialV hf hD hp) (differentiableWithinAt_partialV hg hD hp)]

end CriticalCollapse.Ria279
