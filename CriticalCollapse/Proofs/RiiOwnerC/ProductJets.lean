module

public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set DoubleNull

/-- Analytic helper for RII-D3PHI (RII-MAIN-GAPS §7.4): the exact
twice differentiated triple product w h p. All six Leibniz groups use
the actual within-domain V derivatives. -/
theorem partialV2_triple {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {w h f : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w D)
    (hh : ContDiffOn ℝ 2 h D) (hf : ContDiffOn ℝ 2 f D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => w q * h q * f q)) p =
      partialV D (partialV D w) p * h p * f p +
      2 * partialV D w p * (partialV D h p * f p + h p * partialV D f p) +
      w p * (partialV D (partialV D h) p * f p +
        2 * partialV D h p * partialV D f p + h p * partialV D (partialV D f) p) := by
  have dw := hw.differentiableOn (by norm_num) p hp
  have dh := hh.differentiableOn (by norm_num) p hp
  have df := hf.differentiableOn (by norm_num) p hp
  have dwv := (contDiffOn_partialV (n := 1) hw hD).differentiableOn (by norm_num) p hp
  have dhv := (contDiffOn_partialV (n := 1) hh hD).differentiableOn (by norm_num) p hp
  have dfv := (contDiffOn_partialV (n := 1) hf hD).differentiableOn (by norm_num) p hp
  have he : EqOn (partialV D (fun q => w q * h q * f q))
      (fun q => (partialV D w q * h q + w q * partialV D h q) * f q +
        (w q * h q) * partialV D f q) D := by
    intro q hq
    have dqw := hw.differentiableOn (by norm_num) q hq
    have dqh := hh.differentiableOn (by norm_num) q hq
    have dqf := hf.differentiableOn (by norm_num) q hq
    rw [partialV_mul (f := fun q => w q * h q) (hD q hq) (dqw.mul dqh) dqf,
      partialV_mul (hD q hq) dqw dqh]
  rw [partialV_congr he hp,
    partialV_add
      (f := fun q => (partialV D w q * h q + w q * partialV D h q) * f q)
      (g := fun q => (w q * h q) * partialV D f q)
      (hD p hp) (((dwv.mul dh).add (dw.mul dhv)).mul df) ((dw.mul dh).mul dfv),
    partialV_mul (f := fun q => partialV D w q * h q + w q * partialV D h q)
      (hD p hp) ((dwv.mul dh).add (dw.mul dhv)) df,
    partialV_add (f := fun q => partialV D w q * h q)
      (g := fun q => w q * partialV D h q) (hD p hp) (dwv.mul dh) (dw.mul dhv),
    partialV_mul (hD p hp) dwv dh, partialV_mul (hD p hp) dw dhv,
    partialV_mul (f := fun q => w q * h q) (hD p hp) (dw.mul dh) dfv,
    partialV_mul (hD p hp) dw dh]
  ring

/-- Analytic helper for #dV4-r (arXiv v1 L.1874–1877): the full second
Leibniz rule, obtained from the triple product rule with a constant factor. -/
theorem partialV2_mul {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => f q * g q)) p =
      partialV D (partialV D f) p * g p +
        2 * partialV D f p * partialV D g p + f p * partialV D (partialV D g) p := by
  have h := partialV2_triple hD hf hg (contDiffOn_const (c := (1 : ℝ))) hp
  have hc : partialV D (fun _ => (1 : ℝ)) = (fun _ => (0 : ℝ)) := by
    funext q; simp [partialV]
  have hz : partialV D (fun _ => (0 : ℝ)) = (fun _ => (0 : ℝ)) := by
    funext q; simp [partialV]
  simpa only [hc, hz, mul_one, mul_zero, add_zero] using h

/-- Analytic helper for #dV4-r (arXiv v1 L.1874): the second within-domain
derivative distributes over subtraction of C2 functions. -/
theorem partialV2_sub {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => f q - g q)) p =
      partialV D (partialV D f) p - partialV D (partialV D g) p := by
  have he : EqOn (partialV D (fun q => f q - g q))
      (fun q => partialV D f q - partialV D g q) D := by
    intro q hq
    exact partialV_sub (hD q hq) (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq)
  rw [partialV_congr he hp, partialV_sub (hD p hp)
    ((contDiffOn_partialV (n := 1) hf hD).differentiableOn (by norm_num) p hp)
    ((contDiffOn_partialV (n := 1) hg hD).differentiableOn (by norm_num) p hp)]

/-- Analytic helper for #dV4-r (arXiv v1 L.1874): the exact second
within-domain derivative of a square, including both Leibniz terms. -/
theorem partialV2_sq {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => (f q) ^ 2)) p =
      2 * (partialV D f p) ^ 2 + 2 * f p * partialV D (partialV D f) p := by
  have he := partialV2_mul hD hf hf hp
  simp only [← pow_two] at he
  rw [he]
  ring

end CriticalCollapse.RiiOwnerC
