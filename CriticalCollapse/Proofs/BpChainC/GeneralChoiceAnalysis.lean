module

public import CriticalCollapse.Proofs.Bpx292.Bar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology

/-- Graph node BP-INST#choice-u-dprime, ratio step: the source lower bound for eta and upper bound for positive
relative width imply the explicit ratio bound, for every integer p >= 2. -/
theorem bpInst_choice_ratio {p : ℕ} {L c1 u v b eta delta : ℝ}
    (hL : 0 < L) (hc : 0 < c1) (hu : u < 0) (hv : 0 < v)
    (heta : (c1 / (6 * L)) * v * Real.exp (-b) * |u| ^ (-1 - 1 / (5*p) : ℝ) ≤ eta)
    (hdelta : 0 < delta ∧ delta ≤ 20 * v * Real.exp (-b) * |u|⁻¹) :
    (c1 / (120 * L)) * |u| ^ (-1 / (5*p) : ℝ) ≤ eta / delta := by
  have huabs : 0 < |u| := abs_pos.mpr hu.ne
  have hp : |u| ^ (-1 - 1 / (5*p) : ℝ) =
      |u|⁻¹ * |u| ^ (-1 / (5*p) : ℝ) := by
    have he : (-1 - 1 / (5*p) : ℝ) = -1 + (-1 / (5*p)) := by ring
    rw [he, Real.rpow_add huabs, Real.rpow_neg_one]
  apply (le_div_iff₀ hdelta.1).mpr
  calc
    (c1 / (120 * L)) * |u| ^ (-1 / (5*p) : ℝ) * delta ≤
        (c1 / (120 * L)) * |u| ^ (-1 / (5*p) : ℝ) *
          (20 * v * Real.exp (-b) * |u|⁻¹) :=
      mul_le_mul_of_nonneg_left hdelta.2 (by positivity)
    _ = (c1 / (6 * L)) * v * Real.exp (-b) * |u| ^ (-1 - 1 / (5*p) : ℝ) := by
      rw [hp]
      field_simp
      ring
    _ ≤ eta := heta

/-- Graph node BP-INST#choice-u-dprime, first explicit threshold
: |u| < (c1/(120L))^25 makes the ratio's
explicit lower bound strictly greater than one. -/
theorem bpInst_choice_firstThreshold {p : ℕ} (hp : 2 ≤ p) {A u : ℝ} (hA : 0 < A) (hu : u < 0)
    (hsmall : |u| < A^(5*p)) : 1 < A * |u| ^ (-1 / (5*p) : ℝ) := by
  have huabs : 0 < |u| := abs_pos.mpr hu.ne
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hh := Real.rpow_lt_rpow (abs_nonneg u) hsmall (by positivity : (0 : ℝ) < 1 / (5*p))
  have hroot : (A^(5*p)) ^ (1 / (5*p) : ℝ) = A := by
    simpa only [one_div, Nat.cast_mul, Nat.cast_ofNat] using Real.pow_rpow_inv_natCast hA.le (by omega : 5*p ≠ 0)
  rw [hroot] at hh
  rw [neg_div, Real.rpow_neg (abs_nonneg u), ← div_eq_mul_inv]
  exact (one_lt_div (Real.rpow_pos_of_pos huabs _)).mpr hh

/-- Graph node BP-INST#choice-u-dprime, second explicit threshold
: the upper relative-width estimate implies
width at most 1/10 whenever v_sharp(u)|u| ≤ ubar_0²/200. -/
theorem bpInst_choice_secondThreshold {u0 u v delta : ℝ} (hu0 : u0 ≠ 0)
    (hdelta : delta ≤ 20 * v * |u| / u0^2)
    (hsmall : v * |u| ≤ u0^2 / 200) : delta ≤ 1 / 10 := by
  have hsq : 0 < u0^2 := sq_pos_of_ne_zero hu0
  apply hdelta.trans
  apply (div_le_iff₀ hsq).mpr
  linarith

/-- Graph node BP-INST#choice-u-dprime, existence step: the curve limit and the source eta/delta estimates give one common
negative cutoff on which both strict ratio and width tests hold. The cutoff
is chosen after the curve and estimates, as required by CONSTANT_SCOPE. -/
theorem bpInst_choice_cutoff {p : ℕ} (hp : 2 ≤ p) {u0 uC uPrime L c1 : ℝ}
    (huC : uC ∈ Ioo u0 0) (huPrime : 0 < uPrime) (hL : 0 < L) (hc : 0 < c1)
    (vSharp b eta delta : ℝ → ℝ)
    (hcurve : Tendsto vSharp (𝓝[<] 0) (𝓝 0))
    (hpos : ∀ u ∈ Ico uC 0, 0 < vSharp u)
    (hest : ∀ u ∈ Ico uC 0, |u| ≤ uPrime →
      (c1 / (6 * L)) * vSharp u * Real.exp (-b u) * |u| ^ (-1 - 1 / (5*p) : ℝ) ≤ eta u ∧
      0 < delta u ∧ delta u ≤ 20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ∧
      delta u ≤ 20 * vSharp u * |u| / u0^2) :
    ∃ uDprime ∈ Ioo u0 0, uC ≤ uDprime ∧ -uPrime ≤ uDprime ∧
      ∀ u ∈ Ico uDprime 0,
        (c1 / (120 * L)) * |u| ^ (-1 / (5*p) : ℝ) ≤ eta u / delta u ∧
        1 < (c1 / (120 * L)) * |u| ^ (-1 / (5*p) : ℝ) ∧ delta u ≤ 1 / 10 := by
  let A := c1 / (120 * L)
  have hA : 0 < A := by dsimp [A]; positivity
  have hu0 : u0 < 0 := huC.1.trans huC.2
  have habs : Tendsto (fun u : ℝ => |u|) (𝓝[<] 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousAt : ContinuousAt (fun u : ℝ => |u|) 0).tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun u => vSharp u * |u|) (𝓝[<] 0) (𝓝 0) := by
    simpa using hcurve.mul habs
  have hsmall : ∀ᶠ u : ℝ in 𝓝[<] 0,
      u ∈ Ico uC 0 ∧ |u| < A^(5*p) ∧ vSharp u * |u| ≤ u0^2 / 200 ∧ |u| ≤ uPrime := by
    filter_upwards [Ico_mem_nhdsLT huC.2,
      habs.eventually (Iio_mem_nhds (pow_pos hA (5*p))),
      hprod.eventually (Iio_mem_nhds (show (0 : ℝ) < u0^2 / 200 from div_pos (sq_pos_of_ne_zero hu0.ne) (by norm_num))),
      habs.eventually (Iio_mem_nhds huPrime)] with u hu ha hp hprime
    exact ⟨hu, ha, hp.le, hprime.le⟩
  obtain ⟨a, ha, hasub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hsmall
  let uDprime := max uC (max a (-uPrime))
  have hD : uDprime < 0 := max_lt huC.2 (max_lt ha (by linarith))
  refine ⟨uDprime, ⟨huC.1.trans_le (le_max_left _ _), hD⟩,
    le_max_left _ _, (le_max_right a (-uPrime)).trans (le_max_right _ _), ?_⟩
  intro u hu
  have hau : a ≤ u := (le_max_left a (-uPrime)).trans ((le_max_right _ _).trans hu.1)
  obtain ⟨huI, hfirst, hsecond, hprime⟩ := hasub ⟨hau, hu.2⟩
  obtain ⟨heta, hdelta, hupper, hflat⟩ := hest u huI hprime
  exact ⟨bpInst_choice_ratio hL hc hu.2 (hpos u huI) heta ⟨hdelta, hupper⟩,
    bpInst_choice_firstThreshold hp hA hu.2 hfirst,
    bpInst_choice_secondThreshold hu0.ne hflat hsecond⟩

end CriticalCollapse.BpChainC.General
