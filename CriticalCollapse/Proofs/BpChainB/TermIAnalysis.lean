module

public import CriticalCollapse.Proofs.BpChainB.ErrorBound
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-b#terms,: integration of a
continuous field over the fixed incoming segment is continuous in height. -/
theorem incoming_integral_continuous {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun z => ∫ t in a..b, f (t,z)) (Icc c d) := by
  let R := Icc a b ×ˢ Icc c d
  let F : C(R,ℝ) := ⟨fun p => f p,hf.domRestrict⟩
  obtain ⟨H,hH⟩ := F.exists_restrict_eq (isCompact_Icc.prod isCompact_Icc).isClosed
  have he : ∀ p ∈ R, H p = f p := by
    intro p hp
    exact congrArg (fun G : C(R,ℝ) => G ⟨p,hp⟩) hH
  have hc : Continuous (fun z => ∫ t in a..b, H (t,z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z t => H (t,z)) (by fun_prop) a b
  apply hc.continuousOn.congr
  intro z hz
  apply intervalIntegral.integral_congr
  intro t ht
  exact (he (t,z) ⟨by simpa only [uIcc_of_le hab] using ht,hz⟩).symm

/-- BP-PERT-b#terms (4.1),: the sharper
cited Term I estimate follows by integrating a5 against the source cone decay.
This is an analytic helper; the full-predecessor wrapper supplies a5 from all
six clauses of BP-PERT-a rather than assuming a strengthened terms export. -/
theorem termI_bound_of_refined {p : ℕ} (hp : 2 ≤ p) {K u0 u v lam : ℝ}
    {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hK : 0 ≤ K) (hu : u ∈ Ico u0 0) (hv : 0 ≤ v)
    (hf : ContinuousOn f (Icc u0 u ×ˢ Icc 0 v))
    (hb : ContinuousOn b (Icc u0 u))
    (hdecay : ∀ t ∈ Icc u0 u, Real.exp (-b t) ≤ (t / u0) ^ 2)
    (hbound : ∀ t ∈ Icc u0 u, ∀ z ∈ Icc 0 v,
      |f (t,z)| ≤ K * |lam| * |t|⁻¹ * z ^ (p + 1)) :
    (∫ z in (0 : ℝ)..v,
      (∫ t in u0..u, |t|⁻¹ * |f (t,z)| * Real.exp (-b t)) ^ 2) ≤
        K ^ 2 / (7 * |u0| ^ 2) * v ^ (3 / 2 : ℝ) *
          (lam ^ 2 * v ^ (2 * p + 3 / 2 : ℝ)) := by
  have hu0 : u0 < 0 := hu.1.trans_lt hu.2
  have hU : 0 < |u0| := abs_pos.mpr hu0.ne
  let R := Icc u0 u ×ˢ Icc 0 v
  let J := fun z => ∫ t in u0..u, |t|⁻¹ * |f (t,z)| * Real.exp (-b t)
  have hC : ContinuousOn (fun q : ℝ × ℝ => |q.1|⁻¹ * |f q| * Real.exp (-b q.1)) R := by
    have hx : ContinuousOn (fun q : ℝ × ℝ => q.1) R := continuous_fst.continuousOn
    have hb' : ContinuousOn (fun q : ℝ × ℝ => b q.1) R :=
      hb.comp continuous_fst.continuousOn (fun q hq => hq.1)
    exact ((hx.abs.inv₀ (fun q hq => (abs_pos.mpr (hq.1.2.trans_lt hu.2).ne).ne')).mul hf.abs).mul hb'.neg.rexp
  have hJc : ContinuousOn J (Icc 0 v) := incoming_integral_continuous hu.1 hC
  have hJ : ∀ z ∈ Icc 0 v, 0 ≤ J z ∧ J z ≤ K * |lam| * z ^ (p + 1) / |u0| := by
    intro z hz
    have hz0 : 0 ≤ z := hz.1
    have hFc : ContinuousOn (fun t => |t|⁻¹ * |f (t,z)| * Real.exp (-b t)) (Icc u0 u) :=
      hC.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hz⟩)
    have hj0 : 0 ≤ J z := by
      apply intervalIntegral.integral_nonneg hu.1
      intro t ht
      positivity
    refine ⟨hj0, ?_⟩
    have hh := intervalIntegral.integral_mono_on (g := fun _ => K * |lam| * z ^ (p + 1) / |u0| ^ 2) hu.1
      (hFc.intervalIntegrable_of_Icc (μ := volume) hu.1)
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hu.1) (fun t ht => ?_)
    · simp only [intervalIntegral.integral_const, smul_eq_mul] at hh
      have hl : u - u0 ≤ |u0| := by rw [abs_of_neg hu0]; linarith [hu.2]
      have hm := mul_le_mul_of_nonneg_right hl
        (show 0 ≤ K * |lam| * z ^ (p + 1) / |u0| ^ 2 by positivity)
      calc
        J z ≤ (u - u0) * (K * |lam| * z ^ (p + 1) / |u0| ^ 2) := hh
        _ ≤ |u0| * (K * |lam| * z ^ (p + 1) / |u0| ^ 2) := hm
        _ = _ := by field_simp
    · have htneg : t < 0 := ht.2.trans_lt hu.2
      calc
        _ ≤ |t|⁻¹ * (K * |lam| * |t|⁻¹ * z ^ (p + 1)) * (t / u0) ^ 2 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (hbound t ht z hz) (by positivity)
          · exact hdecay t ht
          · positivity
          · positivity
        _ = _ := by rw [abs_of_neg htneg, abs_of_neg hu0]; field_simp [htneg.ne, hu0.ne]
  have hpow : ∀ z : ℝ, (K * |lam| * z ^ (p + 1) / |u0|) ^ 2 =
      (K ^ 2 * lam ^ 2 / |u0| ^ 2) * z ^ (2 * p + 2) := by
    intro z
    rw [div_pow, mul_pow, mul_pow, sq_abs, ← pow_mul]
    have hn : (p + 1) * 2 = 2 * p + 2 := by omega
    rw [hn]
    ring
  have hupperC : ContinuousOn (fun z => (K * |lam| * z ^ (p + 1) / |u0|) ^ 2) (Icc 0 v) := by fun_prop
  have hi := intervalIntegral.integral_mono_on hv
    ((hJc.pow 2).intervalIntegrable_of_Icc (μ := volume) hv)
    (hupperC.intervalIntegrable_of_Icc (μ := volume) hv)
    (fun z hz => pow_le_pow_left₀ (hJ z hz).1 (hJ z hz).2 2)
  have heval : (∫ z in (0 : ℝ)..v, (K * |lam| * z ^ (p + 1) / |u0|) ^ 2) =
      K ^ 2 * lam ^ 2 / |u0| ^ 2 * (v ^ (2 * p + 3) / (2 * p + 3)) := by
    simp_rw [hpow]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (by omega : 2 * p + 2 + 1 ≠ 0), sub_zero]
    push_cast
    ring
  have hden : (7 : ℝ) ≤ 2 * p + 3 := by exact_mod_cast (show 7 ≤ 2 * p + 3 by omega)
  have hfrac : v ^ (2 * p + 3) / (2 * p + 3) ≤ v ^ (2 * p + 3) / 7 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have hm := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ K ^ 2 * lam ^ 2 / |u0| ^ 2 by positivity)
  have hexp : v ^ (3 / 2 : ℝ) * v ^ (2 * p + 3 / 2 : ℝ) = v ^ (2 * p + 3) := by
    rw [← Real.rpow_add' hv (by positivity : (3 / 2 : ℝ) + (2 * p + 3 / 2 : ℝ) ≠ 0)]
    rw [show (3 / 2 : ℝ) + (2 * p + 3 / 2 : ℝ) = (2 * p + 3 : ℕ) by push_cast; ring,
      Real.rpow_natCast]
  calc
    _ ≤ _ := hi
    _ = _ := heval
    _ ≤ _ := hm
    _ = _ := by
      calc
        _ = K ^ 2 / (7 * |u0| ^ 2) * lam ^ 2 * (v ^ (3 / 2 : ℝ) * v ^ (2 * p + 3 / 2 : ℝ)) := by
          rw [hexp]; ring
        _ = _ := by ring

end CriticalCollapse.BpChainB
