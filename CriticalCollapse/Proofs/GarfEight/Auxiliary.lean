module

public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section

namespace CriticalCollapse.GarfEight

open GarfExact

/-- Graph node GARF-EIGHT (GARF-CLOSE L342-L346): the logarithmic identity
responsible for cancellation, before a null coordinate change or curve evaluation. -/
theorem garfEight_cancellation_negative (c : ℝ) {p : ℝ × ℝ} (hu : p.1 < 0) (hv : p.2 < 0) :
    logLapse c p + 2*c*phi c p = -2*c^2*Real.log (a p*b p) ∧
    logLapse c p + c^2*Real.log (-p.2) + 2*c*phi c p =
      -c^2*Real.log (-p.1) := by
  have ha : 0 < a p := Real.sqrt_pos.2 (neg_pos.2 hu)
  have hb : 0 < b p := Real.sqrt_pos.2 (neg_pos.2 hv)
  have hau : (a p)^2 = -p.1 := Real.sq_sqrt (neg_nonneg.2 hu.le)
  have hbv : (b p)^2 = -p.2 := Real.sq_sqrt (neg_nonneg.2 hv.le)
  have hs := add_pos ha hb
  have hbase : base p = ((a p+b p)/2)^2/(a p*b p) := by
    unfold base
    ring
  have hL : Real.log (base p) = 2*Real.log ((a p+b p)/2) - Real.log (a p*b p) := by
    rw [hbase, Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hA : Real.log (-p.1) = 2*Real.log (a p) := by
    rw [← hau, Real.log_pow]
    norm_num
  have hB : Real.log (-p.2) = 2*Real.log (b p) := by
    rw [← hbv, Real.log_pow]
    norm_num
  have hAB := Real.log_mul ha.ne' hb.ne'
  simp only [logLapse, phi, hL, hA, hB, hAB]
  constructor <;> ring

/-- Graph node GARF-EIGHT (GARF-CLOSE L342-L346): the logarithmic identity
responsible for cancellation, before a null coordinate change or curve evaluation. -/
theorem garfEight_cancellation (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    logLapse c p + 2*c*phi c p = -2*c^2*Real.log (a p*b p) ∧
    logLapse c p + c^2*Real.log (-p.2) + 2*c*phi c p =
      -c^2*Real.log (-p.1) := by
  obtain ⟨ha, hb, hau, hbv⟩ := garfExact_roots hp
  have hs := add_pos ha hb
  have hbase : base p = ((a p+b p)/2)^2/(a p*b p) := by
    unfold base
    ring
  have hL : Real.log (base p) = 2*Real.log ((a p+b p)/2) - Real.log (a p*b p) := by
    rw [hbase, Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hA : Real.log (-p.1) = 2*Real.log (a p) := by
    rw [← hau, Real.log_pow]
    norm_num
  have hB : Real.log (-p.2) = 2*Real.log (b p) := by
    rw [← hbv, Real.log_pow]
    norm_num
  have hAB := Real.log_mul ha.ne' hb.ne'
  simp only [logLapse, phi, hL, hA, hB, hAB]
  constructor <;> ring

/-- Graph node GARF-EIGHT (GARF-CLOSE L327-L339; arXiv v1 L.2566): parameter scaling
of the radius, scalar, squared lapse and renormalized lapse, for every real epsilon. -/
theorem garfEight_parameterScaling (c ε : ℝ) (p : ℝ × ℝ) :
    radius p = radius p ∧
    phi ((1-ε)*c) p = (1-ε)*phi c p ∧
    lapse ((1-ε)*c) p = (lapse c p)^((1-ε)^2) ∧
    gamma ((1-ε)*c) p = (2:ℝ)^(ε*(2-ε))*(gamma c p)^((1-ε)^2) := by
  have hQ : lapse ((1-ε)*c) p = (lapse c p)^((1-ε)^2) := by
    rw [Real.rpow_def_of_pos (garfExact_lapse_pos c p).1]
    simp only [lapse, Real.log_exp, logLapse]
    congr 1
    ring
  refine ⟨rfl, ?_, hQ, ?_⟩
  · unfold phi
    ring
  · unfold gamma
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (garfExact_lapse_pos c p).1.le,
      ← hQ, ← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      show ε*(2-ε)+(1-ε)^2 = 1 by ring, Real.rpow_one]

/-- Graph node GARF-EIGHT (GARF-CLOSE L348-L354): the lapse rescaled by the
source Jacobian 2n|v|^(c²) has a logarithm constant in v after adding 2c phi. -/
theorem garfEight_renormalizedCancellation (c n : ℝ) (hn : 0 < n)
    {p : ℝ × ℝ} (hp : p ∈ D0) :
    Real.log (2*n*|p.2|^(c^2)*lapse c p) + 2*c*phi c p =
      Real.log (2*n) - c^2*Real.log (-p.1) := by
  have hv : 0 < |p.2| := abs_pos.2 (ne_of_lt hp.2)
  have hQ := (garfExact_lapse_pos c p).1
  rw [Real.log_mul (by positivity) hQ.ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hv _).ne',
    Real.log_rpow hv, show |p.2| = -p.2 from abs_of_neg hp.2]
  have hc := (garfEight_cancellation c hp).2
  simp only [lapse, Real.log_exp]
  linarith

end CriticalCollapse.GarfEight
