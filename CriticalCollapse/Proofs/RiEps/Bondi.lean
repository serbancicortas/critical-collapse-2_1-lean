module

public import CriticalCollapse.Proofs.BondiConv2.Radial

@[expose] public section
namespace CriticalCollapse.RiEps
open Set

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2, BCL): the three numerical
radial conversion bounds with the source constants 4,16,64,768,256,3072. -/
theorem bcl_algebra {p h j a b d : ℝ} (hp : 1/4 ≤ p) :
    |a / p| ≤ 4 * |a| ∧
    |b / p^2 - h*a / p^3| ≤ 16*|b| + 64*|h| *|a| ∧
    |d / p^3 - 3*h*b / p^4 - j*a / p^4 + 3*h^2*a / p^5| ≤
      64*|d| + 768*|h| *|b| + 256*|j| *|a| + 3072*|h|^2*|a| := by
  have hp0 : 0 < p := by linarith
  have hi : p⁻¹ ≤ 4 := by
    have hh := (inv_le_inv₀ hp0 (by norm_num : (0 : ℝ) < 1/4)).2 hp
    norm_num at hh
    exact hh
  have hi0 : 0 ≤ p⁻¹ := inv_nonneg.mpr hp0.le
  have hpow (k : ℕ) : p⁻¹^k ≤ (4 : ℝ)^k := pow_le_pow_left₀ hi0 hi k
  have term (x : ℝ) (k : ℕ) : |x / p^k| ≤ |x| * (4 : ℝ)^k := by
    rw [abs_div, abs_pow, abs_of_pos hp0, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (hpow k) (abs_nonneg x)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pow_one, mul_comm] using term a 1
  · calc
      _ ≤ |b / p^2| + |h*a / p^3| := abs_sub _ _
      _ ≤ |b| * 4^2 + |h*a| * 4^3 := add_le_add (term b 2) (term (h*a) 3)
      _ = _ := by rw [abs_mul]; ring
  · have hh := abs_sub (d/p^3) (3*h*b/p^4)
    have hj := abs_sub (d/p^3 - 3*h*b/p^4) (j*a/p^4)
    have hd := abs_add_le (d/p^3 - 3*h*b/p^4 - j*a/p^4) (3*h^2*a/p^5)
    have hall : |d/p^3 - 3*h*b/p^4 - j*a/p^4 + 3*h^2*a/p^5| ≤
        |d/p^3| + |3*h*b/p^4| + |j*a/p^4| + |3*h^2*a/p^5| := by linarith
    calc
      _ ≤ |d/p^3| + |3*h*b/p^4| + |j*a/p^4| + |3*h^2*a/p^5| := hall
      _ ≤ |d| *4^3 + |3*h*b| *4^4 + |j*a| *4^4 + |3*h^2*a| *4^5 :=
        add_le_add (add_le_add (add_le_add (term d 3) (term (3*h*b) 4))
          (term (j*a) 4)) (term (3*h^2*a) 5)
      _ = _ := by simp only [abs_mul, abs_pow]; norm_num; ring

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2, BCL): BCL for actual
within-interval Bondi derivatives, using the landed conversion theorem.
I and J are the source fixed-u interval and its radial image. -/
theorem bcl_onIntervals {f r : ℝ → ℝ} {I J : Set ℝ} {v : ℝ}
    (hf : ContDiffWithinAt ℝ 3 f J (r v)) (hr : ContDiffWithinAt ℝ 3 r I v)
    (hJ : UniqueDiffOn ℝ J) (hI : UniqueDiffOn ℝ I)
    (hv : v ∈ I) (hmap : MapsTo r I J) (hp : 1/4 ≤ derivWithin r I v) :
    |derivWithin f J (r v)| ≤ 4*|derivWithin (f ∘ r) I v| ∧
    |iteratedDerivWithin 2 f J (r v)| ≤
      16*|iteratedDerivWithin 2 (f ∘ r) I v| +
        64*|iteratedDerivWithin 2 r I v| *|derivWithin (f ∘ r) I v| ∧
    |iteratedDerivWithin 3 f J (r v)| ≤
      64*|iteratedDerivWithin 3 (f ∘ r) I v| +
      768*|iteratedDerivWithin 2 r I v| *|iteratedDerivWithin 2 (f ∘ r) I v| +
      256*|iteratedDerivWithin 3 r I v| *|derivWithin (f ∘ r) I v| +
      3072*|iteratedDerivWithin 2 r I v|^2*|derivWithin (f ∘ r) I v| := by
  have hp0 : derivWithin r I v ≠ 0 := ne_of_gt (by linarith)
  have h1 := BondiConv2.radialFirst (hf.differentiableWithinAt (by norm_num))
    (hr.differentiableWithinAt (by norm_num)) hmap hp0
  have h2 := BondiConv2.radialSecond (hf.of_le (by norm_num)) (hr.of_le (by norm_num))
    hJ hI hv hmap hp0
  have h3 := BondiConv2.radialThird hf hr hJ hI hv hmap hp0
  rw [h1, h2, h3]
  exact bcl_algebra hp

/-- Graph node RIE-B01 (RIEPS-CLOSE §5.4, RR-BDL): exact paired-point
quotient difference and its uniform bound when both outgoing radius
derivatives are at least 1/4. This auxiliary lemma retains the r-weighted
numerator difference rather than discarding it. -/
theorem bondiQuotientDifference {a ae p pe : ℝ} (hp : 1/4 ≤ p) (he : 1/4 ≤ pe) :
    ae/pe - a/p = (ae-a)/pe - a*(pe-p)/(p*pe) ∧
    |ae/pe - a/p| ≤ 4*|ae-a| + 16*|a| *|pe-p| := by
  have hp0 : 0 < p := by linarith
  have he0 : 0 < pe := by linarith
  have hi {x : ℝ} (h : 1/4 ≤ x) : x⁻¹ ≤ 4 := by
    have hh := (inv_le_inv₀ (by linarith : 0 < x) (by norm_num : (0 : ℝ) < 1/4)).2 h
    norm_num at hh
    exact hh
  have hid : (p*pe)⁻¹ ≤ 16 := by
    rw [mul_inv]
    have hh := mul_le_mul (hi hp) (hi he) (inv_nonneg.mpr he0.le) (by norm_num : (0 : ℝ) ≤ 4)
    norm_num at hh
    exact hh
  have hid0 : 0 < p*pe := mul_pos hp0 he0
  have hid1 : |(ae-a)/pe| ≤ 4*|ae-a| := by
    rw [abs_div, abs_of_pos he0, div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left (hi he) (abs_nonneg (ae-a))]
  have hid2 : |a*(pe-p)/(p*pe)| ≤ 16*|a| *|pe-p| := by
    rw [abs_div, abs_mul, abs_of_pos hid0, div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hid (mul_nonneg (abs_nonneg a) (abs_nonneg (pe-p)))]
  have hidf : ae/pe-a/p = (ae-a)/pe-a*(pe-p)/(p*pe) := by
    field_simp
    ring
  refine ⟨hidf, ?_⟩
  rw [hidf]
  exact (abs_sub _ _).trans (add_le_add hid1 hid2)

end CriticalCollapse.RiEps
