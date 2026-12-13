module

public import CriticalCollapse.Proofs.GarfEight.Auxiliary

@[expose] public section

namespace CriticalCollapse.GarfEight

open GarfExact Set

/-- GARF-CLOSE L348-L354 and arXiv v1 L.1470: the inverse outgoing coordinate map
v=-(-V)^(2n), also defined for the real n_e used in the epsilon family. -/
noncomputable def chartV (n V : ℝ) : ℝ := -(-V)^(2*n)

/-- GARF-CLOSE L348-L354 and arXiv v1 L.1470: the actual source Jacobian dv/dV. -/
noncomputable def chartJacobian (n V : ℝ) : ℝ := 2*n*(-V)^(2*n-1)

/-- GARF-CLOSE L348-L354: the squared lapse in the source V coordinate. -/
noncomputable def chartLapse (c n u V : ℝ) : ℝ :=
  chartJacobian n V * lapse c (u, chartV n V)

/-- GARF-CLOSE L348-L354: the scalar pulled back to the source V coordinate. -/
noncomputable def chartPhi (c n u V : ℝ) : ℝ := phi c (u, chartV n V)

/-- Graph node GARF-EIGHT (GARF-CLOSE L348-L354; arXiv v1 L.1470): the coordinate
Jacobian is the derivative of the explicit inverse map. -/
theorem garfEight_chartJacobian (n V : ℝ) (hV : V < 0) :
    HasDerivAt (chartV n) (chartJacobian n V) V := by
  have h := (((hasDerivAt_id V).neg).rpow_const (p := 2*n)
    (Or.inl (ne_of_gt (neg_pos.2 hV)))).neg
  convert h using 1
  · funext W
    simp [chartV]
  · dsimp [chartJacobian]
    ring

/-- Graph node GARF-EIGHT (GARF-CLOSE L348-L354): the parameter relation
identifies dv/dV with 2n|v|^(c²), exactly as in the source rescaling. -/
theorem garfEight_chartJacobian_power (c n V : ℝ) (hV : V < 0)
    (hcn : 2*n*c^2 = 2*n-1) :
    chartJacobian n V = 2*n*|chartV n V|^(c^2) := by
  have hv : 0 < (-V)^(2*n) := Real.rpow_pos_of_pos (neg_pos.2 hV) _
  unfold chartJacobian chartV
  rw [abs_neg, abs_of_pos hv, ← Real.rpow_mul (neg_pos.2 hV).le, hcn]

/-- Graph node GARF-EIGHT (GARF-CLOSE L348-L354): exact logarithmic cancellation
for the actual Jacobian lapse, throughout the negative coordinate quadrant. -/
theorem garfEight_chartCancellation (c n : ℝ) (hn : 0 < n)
    (hcn : 2*n*c^2 = 2*n-1) {u V : ℝ} (hu : u < 0) (hV : V < 0) :
    Real.log (chartLapse c n u V) + 2*c*chartPhi c n u V =
      Real.log (2*n)-c^2*Real.log (-u) := by
  have hv : chartV n V < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.2 hV) _)
  have hvabs : 0 < |chartV n V| := abs_pos.2 (ne_of_lt hv)
  have hQ := (garfExact_lapse_pos c (u,chartV n V)).1
  unfold chartLapse chartPhi
  rw [garfEight_chartJacobian_power c n V hV hcn,
    Real.log_mul (by positivity) hQ.ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hvabs _).ne',
    Real.log_rpow hvabs, abs_of_neg hv]
  have hc := (garfEight_cancellation_negative c (p := (u,chartV n V)) hu hv).2
  simp only [lapse, Real.log_exp]
  dsimp only at hc
  linarith

/-- Graph node GARF-EIGHT (GARF-CLOSE L348-L358; arXiv v1 L.1866-1869): at fixed u,
every positive order V derivative cancels. These are within-domain derivatives on
V<0, taken before any evaluation along a matching curve. -/
theorem garfEight_chartDerivativeCancellation (c n : ℝ) (hn : 0 < n)
    (hcn : 2*n*c^2 = 2*n-1) {u V : ℝ} (hu : u < 0) (hV : V < 0)
    (k : ℕ) (hk : 0 < k) :
    iteratedDerivWithin k (fun W => Real.log (chartLapse c n u W)) (Iio 0) V +
      2*c*iteratedDerivWithin k (chartPhi c n u) (Iio 0) V = 0 := by
  have he : EqOn (fun W => Real.log (chartLapse c n u W))
      (fun W => (Real.log (2*n)-c^2*Real.log (-u)) + (-2*c)*chartPhi c n u W)
      (Iio 0) := by
    intro W hW
    have h := garfEight_chartCancellation c n hn hcn hu hW
    linarith
  rw [iteratedDerivWithin_congr he hV, iteratedDerivWithin_const_add hk,
    iteratedDerivWithin_const_mul_field]
  ring

/-- Graph node GARF-EIGHT (GARF-CLOSE L348-L358): the third derivative
cancellation used by the source, as a specialization of all positive orders. -/
theorem garfEight_chartThirdCancellation (c n : ℝ) (hn : 0 < n)
    (hcn : 2*n*c^2 = 2*n-1) {u V : ℝ} (hu : u < 0) (hV : V < 0) :
    iteratedDerivWithin 3 (fun W => Real.log (chartLapse c n u W)) (Iio 0) V +
      2*c*iteratedDerivWithin 3 (chartPhi c n u) (Iio 0) V = 0 :=
  garfEight_chartDerivativeCancellation c n hn hcn hu hV 3 (by norm_num)

end CriticalCollapse.GarfEight
