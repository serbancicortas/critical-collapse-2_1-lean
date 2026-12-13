module

public import CriticalCollapse.Proofs.Remainder.TransportCalculus
public import CriticalCollapse.Proofs.Ri211.NullIntegral

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull MeasureTheory

/-- R1F-TRANS4 (REGION-I-FOURTH L289): integration of the actual
integrable source kernel, with a constant independent of both endpoints. -/
theorem transport_integral_bound {u a V C : ℝ} {q : ℝ → ℝ}
    (hua : u ≤ a) (ha : a < 0) (hV : 0 < V) (hVa : V ≤ |a|) (hC : 0 ≤ C)
    (hq : ContinuousOn q (Icc u a))
    (hbound : ∀ x ∈ Icc u a, |q x| ≤ C*(|x|^(-(3/2:ℝ))*V^(-3:ℝ))) :
    |∫ x in u..a, q x| ≤ 2*C*V^(-(7/2:ℝ)) := by
  have hkc : ContinuousOn (fun x : ℝ => |x|^(-(3/2:ℝ))) (Icc u a) :=
    continuous_abs.continuousOn.rpow_const
      (fun x hx => Or.inl (abs_ne_zero.mpr (hx.2.trans_lt ha).ne))
  have hB := intervalIntegral.integral_mono_on hua
    (hq.abs.intervalIntegrable_of_Icc (μ := volume) hua)
    ((continuousOn_const.mul (hkc.mul continuousOn_const)).intervalIntegrable_of_Icc
      (μ := volume) hua) hbound
  have hN := intervalIntegral.norm_integral_le_integral_norm (f := q) (μ := volume) hua
  simp only [Real.norm_eq_abs] at hN
  have hi : (∫ x in u..a, C*(|x|^(-(3/2:ℝ))*V^(-3:ℝ))) =
      C*(∫ x in u..a, |x|^(-(3/2:ℝ)))*V^(-3:ℝ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    ring
  simp only [Pi.mul_apply] at hB
  rw [hi] at hB
  have hI := Ri211.integral_negative_power hua ha (by norm_num : (0:ℝ)<1/2)
  norm_num only [show -(1/2:ℝ)-1 = -(3/2:ℝ) by norm_num] at hI
  have hpow := Real.rpow_le_rpow_of_nonpos hV hVa (by norm_num : -(1/2:ℝ) ≤ 0)
  have hUa : 0 < |a| := abs_pos.mpr ha.ne
  calc
    _ ≤ ∫ x in u..a, |q x| := hN
    _ ≤ C*(∫ x in u..a, |x|^(-(3/2:ℝ)))*V^(-3:ℝ) := hB
    _ ≤ C*(|a|^(-(1/2:ℝ))/(1/2))*V^(-3:ℝ) := by gcongr
    _ ≤ C*(V^(-(1/2:ℝ))/(1/2))*V^(-3:ℝ) := by gcongr
    _ = _ := by
      rw [div_eq_mul_inv]
      have he : V^(-(1/2:ℝ))*V^(-3:ℝ) = V^(-(7/2:ℝ)) := by
        rw [← Real.rpow_add hV]; norm_num
      calc _ = 2*C*(V^(-(1/2:ℝ))*V^(-3:ℝ)) := by ring
           _ = _ := by rw [he]

/-- R1F-TRANS4 (REGION-I-FOURTH L283–289): the commuted source
is continuous on every closed off-centre transport segment. -/
theorem transport_source_continuous {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 4 r D) (hf : ContDiffOn ℝ 4 φ D)
    (hrpos : ∀ p ∈ D, p.1 < p.2 → 0 < r p)
    {u a v : ℝ} (hav : a < v) (hmap : ∀ x ∈ Icc u a, (x,v) ∈ D) :
    ContinuousOn (fun x => ((partialV D)^[3]
      (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q)))) (x,v)) (Icc u a) := by
  let O := {q : ℝ × ℝ | q.1 < q.2}
  let E := D ∩ O
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hE : UniqueDiffOn ℝ E := hD.inter hO
  have hED : E ⊆ D := inter_subset_left
  have hmapE : ∀ x ∈ Icc u a, (x,v) ∈ E := fun x hx =>
    ⟨hmap x hx,hx.2.trans_lt hav⟩
  let Q := fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))
  have hQ : ContDiffOn ℝ 3 Q E :=
    (((Calc.contDiffOn_partialV hD hr).mono hED).mul
      ((Calc.contDiffOn_partialU hD hf).mono hED)).div
      (contDiffOn_const.mul (((hr.of_le (by norm_num)).mono hED).sqrt
        (fun q hq => (hrpos q hq.1 hq.2).ne')))
      (fun q hq => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hrpos q hq.1 hq.2)).ne')
  have hQ3 := Calc.contDiffOn_iterate_partialV hE 3 0 hQ
  have hc := hQ3.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmapE
  apply hc.congr
  intro x hx
  exact (Ria279.iteratedV_inter_open6 hO Q 3 (hmapE x hx)).symm

end CriticalCollapse.Remainder
