module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CriticalCollapse.Eps290
open Set MeasureTheory

/-- Source main-2026-12-04.tex L2351–2352: the incoming radius derivative
on the prescribed outgoing cone, obtained by integrating the radius wave
equation from its centre-normalized vertex value. -/
noncomputable def incomingRadiusTrace (a Lambda eps : ℝ) (gamma r rv : ℝ → ℝ) (v : ℝ) : ℝ :=
  -1 / 2 + ∫ t in a..v,
    Lambda / 2 * (2 : ℝ) ^ (eps * (2 - eps)) * (gamma t) ^ ((1 - eps)^2) * r t * rv t

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-interior
(L2351–2352): the singular Region I weight has a uniformly bounded cone integral. -/
theorem interiorWeightIntegral {a v s : ℝ} (ha : a < 0) (_hav : a ≤ v)
    (hv : v < 0) (hs : s < 1) :
    (∫ t in a..v, |a| ^ s * (-t) ^ (-s)) ≤ |a| / (1 - s) := by
  have hpos : 0 < -a := by linarith
  have hspos : 0 < 1 - s := by linarith
  calc
    (∫ t in a..v, |a| ^ s * (-t) ^ (-s)) =
        |a| ^ s * (((-a) ^ (1 - s) - (-v) ^ (1 - s)) / (1 - s)) := by
      rw [intervalIntegral.integral_const_mul, (intervalIntegral.integral_comp_neg (fun x : ℝ => x ^ (-s))),
        integral_rpow (Or.inl (by linarith : -1 < -s))]
      congr 2 <;> ring
    _ ≤ |a| ^ s * ((-a) ^ (1 - s) / (1 - s)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (abs_nonneg _) _)
      exact div_le_div_of_nonneg_right (by
        have := Real.rpow_nonneg (show 0 ≤ -v by linarith) (1 - s)
        linarith) hspos.le
    _ = |a| / (1 - s) := by
      rw [← mul_div_assoc, abs_of_neg ha, ← Real.rpow_add hpos]
      ring_nf
      rw [Real.rpow_one]
      ring

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-interior
(L2351–2352): comparison with the explicit singular weight proves the
O(|u_eps|²) integral estimate, with the constant independent of the vertex
and epsilon. This is an analysis intermediate, not an assumed bootstrap step. -/
theorem incomingRadiusTrace_bound {a v s Lambda eps K : ℝ}
    (ha : a < 0) (hav : a ≤ v) (hv : v < 0) (hs : s < 1) (hK : 0 ≤ K)
    (gamma r rv : ℝ → ℝ)
    (hmajorant : ∀ t ∈ Icc a v,
      |Lambda / 2 * (2 : ℝ) ^ (eps * (2 - eps)) * (gamma t) ^ ((1 - eps)^2) * r t * rv t| ≤
        K * |a| * (|a| ^ s * (-t) ^ (-s))) :
    |incomingRadiusTrace a Lambda eps gamma r rv v + 1 / 2| ≤
      (K / (1 - s)) * |a|^2 := by
  have hwcont : ContinuousOn (fun t : ℝ => |a|^s * (-t)^(-s)) (Icc a v) := by
    apply continuousOn_const.mul
    apply ContinuousOn.rpow_const continuousOn_id.neg
    intro t ht
    exact Or.inl (by linarith [ht.2] : -t ≠ 0)
  have hbound := intervalIntegral.norm_integral_le_of_norm_le
    (μ := volume) (f := fun t => Lambda / 2 * (2 : ℝ) ^ (eps * (2 - eps)) *
      (gamma t) ^ ((1 - eps)^2) * r t * rv t)
    (g := fun t => K * |a| * (|a| ^ s * (-t) ^ (-s))) hav
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hmajorant t (Ioc_subset_Icc_self ht)))
    ((continuousOn_const.mul hwcont).intervalIntegrable_of_Icc hav)
  have hw := interiorWeightIntegral ha hav hv hs
  have hKa : 0 ≤ K * |a| := mul_nonneg hK (abs_nonneg _)
  have heq : incomingRadiusTrace a Lambda eps gamma r rv v + 1 / 2 =
      ∫ t in a..v,
        Lambda / 2 * (2 : ℝ) ^ (eps * (2 - eps)) * (gamma t) ^ ((1 - eps)^2) * r t * rv t := by
    unfold incomingRadiusTrace
    ring
  rw [heq]
  calc
    _ ≤ ∫ t in a..v, K * |a| * (|a| ^ s * (-t) ^ (-s)) := by
      simpa only [Real.norm_eq_abs] using hbound
    _ = K * |a| * (∫ t in a..v, |a| ^ s * (-t) ^ (-s)) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ K * |a| * (|a| / (1 - s)) := mul_le_mul_of_nonneg_left hw hKa
    _ = (K / (1 - s)) * |a|^2 := by ring

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-interior
(L2351–2352): the source power weight is integrable independently of the
perturbation exponent, which remains between zero and one. -/
theorem perturbedGamma_bound {a t s C eps g : ℝ} (ha : a < 0) (hat : a ≤ t)
    (ht : t < 0) (hs : 0 ≤ s) (hC : 1 ≤ C) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hg : 0 ≤ g) (hgamma : g ≤ C * |a / t| ^ s) :
    g ^ ((1 - eps)^2) ≤ C * (|a|^s * (-t)^(-s)) := by
  have hratio : 1 ≤ |a / t| := by
    rw [abs_div, abs_of_neg ha, abs_of_neg ht]
    exact (le_div_iff₀ (by linarith)).2 (by linarith)
  have hweight : 1 ≤ |a / t| ^ s := Real.one_le_rpow hratio hs
  have hB : 1 ≤ C * |a / t| ^ s := by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hweight)]
  have hq : (1 - eps)^2 ≤ 1 := by nlinarith
  have hp := (Real.rpow_le_rpow hg hgamma (sq_nonneg (1 - eps))).trans
    (Real.rpow_le_self_of_one_le hB hq)
  have heq : |a / t| ^ s = |a|^s * (-t)^(-s) := by
    rw [abs_div, Real.div_rpow (abs_nonneg a) (abs_nonneg t), abs_of_neg ht,
      Real.rpow_neg (by linarith : 0 ≤ -t), div_eq_mul_inv]
  simpa only [heq] using hp

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-interior
(L2351–2352): the literal Region I size bounds imply the source quadratic
error, uniformly in epsilon; the displayed coefficient depends only on the
background estimate constant, c² and Lambda. -/
theorem futureNonCollapsingProposition_duREpsilonInterior_of_regionIBounds
    {a v s Lambda eps C : ℝ} (ha : a < 0) (hav : a ≤ v) (hv : v < 0)
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hC : 1 ≤ C) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (gamma r rv : ℝ → ℝ)
    (hprelim : ∀ t ∈ Icc a v, 0 ≤ gamma t ∧ gamma t ≤ C * |a / t|^s ∧ |r t| ≤ C * |a|)
    (hdvr : ∀ t ∈ Icc a v, |rv t| ≤ 1) :
    incomingRadiusTrace a Lambda eps gamma r rv v =
      -1 / 2 + ∫ t in a..v,
        Lambda / 2 * (2 : ℝ) ^ (eps * (2 - eps)) * (gamma t) ^ ((1 - eps)^2) * r t * rv t ∧
    |incomingRadiusTrace a Lambda eps gamma r rv v + 1 / 2| ≤
      (|Lambda| * C^2 / (1 - s)) * |a|^2 := by
  refine ⟨rfl, incomingRadiusTrace_bound ha hav hv hs1 (by positivity) gamma r rv ?_⟩
  intro t ht
  obtain ⟨hg0, hg, hr⟩ := hprelim t ht
  have ht0 : t < 0 := ht.2.trans_lt hv
  have hgam := perturbedGamma_bound ha ht.1 ht0 hs0 hC he0 he1 hg0 hg
  have htwo : (2 : ℝ) ^ (eps * (2 - eps)) ≤ 2 := by
    have he : eps * (2 - eps) ≤ 1 := by nlinarith [sq_nonneg (eps - 1)]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he
  have hpow : 0 ≤ (gamma t) ^ ((1 - eps)^2) := Real.rpow_nonneg hg0 _
  calc
    _ = |Lambda| / 2 * (2 : ℝ) ^ (eps * (2 - eps)) *
        (gamma t) ^ ((1 - eps)^2) * |r t| * |rv t| := by
      simp only [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _),
        abs_of_nonneg hpow]
    _ ≤ |Lambda| / 2 * 2 * (C * (|a|^s * (-t)^(-s))) * (C * |a|) * 1 := by
      have hC0 : 0 ≤ C := by linarith
      have hw0 : 0 ≤ |a|^s * (-t)^(-s) := mul_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (by linarith) _)
      gcongr
      all_goals first | exact htwo | exact hgam | exact hr | exact hdvr t ht
    _ = (|Lambda| * C^2) * |a| * (|a|^s * (-t)^(-s)) := by ring

end CriticalCollapse.Eps290
