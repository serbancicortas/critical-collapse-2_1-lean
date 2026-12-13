module

public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open GarfExact

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V
(arXiv v1 L.1774–1777): the literal Region I logarithmic lapse decomposition,
using the frozen Garfinkle squared lapse and its proved explicit formula.
The physical squared lapse is arbitrary and positive at the source point. -/
theorem lapse_renormalized_log_decomposition (c N Ω : ℝ) (hN : 0 < N)
    (hΩ : 0 < Ω) {p : ℝ × ℝ} (hp : p ∈ D0) :
    Real.log (2 * N * |p.2| ^ (c ^ 2) * Ω) =
      4 * c ^ 2 * Real.log (1 + Real.sqrt (p.2 / p.1)) +
        (Real.log Ω - Real.log (garfinkleOmega2 c p)) +
        Real.log (2 * N * (4 : ℝ) ^ (-2 * c ^ 2) * |p.1| ^ (c ^ 2)) := by
  obtain ⟨ha, hb, hau, hbv⟩ := garfExact_roots hp
  have hs : 0 < a p + b p := add_pos ha hb
  have hu : p.1 < 0 := hp.1.trans_lt hp.2
  have hx : 0 < |p.1| := abs_pos.mpr hu.ne
  have hy : 0 < |p.2| := abs_pos.mpr hp.2.ne
  have hratio : p.2 / p.1 = (b p / a p) ^ 2 := by
    symm
    rw [div_pow, hau, hbv, neg_div_neg_eq]
  have hroot : Real.sqrt (p.2 / p.1) = b p / a p := by
    rw [hratio, Real.sqrt_sq (div_nonneg hb.le ha.le)]
  have hlogsum : Real.log (1 + Real.sqrt (p.2 / p.1)) =
      Real.log (a p + b p) - Real.log (a p) := by
    rw [hroot, show 1 + b p / a p = (a p + b p) / a p by field_simp]
    exact Real.log_div hs.ne' ha.ne'
  have hbase : Real.log (base p) = 2 * Real.log (a p + b p) -
      Real.log (4 : ℝ) - Real.log (a p) - Real.log (b p) := by
    rw [base, Real.log_div (pow_ne_zero 2 hs.ne')
      (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hb.ne'), Real.log_pow,
      Real.log_mul (mul_ne_zero (by norm_num) ha.ne') hb.ne',
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) ha.ne']
    norm_num
    ring
  have hlogX : Real.log |p.1| = 2 * Real.log (a p) := by
    rw [abs_of_neg hu, ← hau, Real.log_pow]
    norm_num
  have hlogY : Real.log |p.2| = 2 * Real.log (b p) := by
    rw [abs_of_neg hp.2, ← hbv, Real.log_pow]
    norm_num
  rw [Real.log_mul (mul_ne_zero (by positivity : 2 * N ≠ 0)
      (Real.rpow_pos_of_pos hy _).ne') hΩ.ne',
    Real.log_mul (by positivity : 2 * N ≠ 0) (Real.rpow_pos_of_pos hy _).ne',
    Real.log_rpow hy, hlogY, hlogsum, GarfProv.lapse_eq c hp, lapse, Real.log_exp, logLapse, hbase,
    Real.log_mul (mul_ne_zero (by positivity : 2 * N ≠ 0)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne') (Real.rpow_pos_of_pos hx _).ne',
    Real.log_mul (by positivity : 2 * N ≠ 0)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne',
    Real.log_rpow (by norm_num : (0 : ℝ) < 4), Real.log_rpow hx, hlogX]
  ring

end CriticalCollapse.RiiOwnerB
