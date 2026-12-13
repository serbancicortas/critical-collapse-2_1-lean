module

public import CriticalCollapse.Proofs.RiiEps.FirstChartFactor
public import CriticalCollapse.Proofs.RiiEps.LogarithmicTransfer

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Source L.2585: V^epsilon as a function of the integer-n negative V
coordinate. The exponent n/n_epsilon is 1+(2n-1)epsilon(2-epsilon). -/
noncomputable def firstChartCoordinate (n eps V : ℝ) : ℝ :=
  -(-V)^(1+(2*n-1)*eps*(2-eps))

/-- Graph node RIIE1-CIN (source L.2585), coordinate identification:
substituting v=-|V|^(2n) in V^epsilon=-|v|^(1/(2n_epsilon))
gives exactly the source chart defined above. -/
theorem first_chart_coordinate_formula {n eps V : ℝ} (hn : 4 ≤ n) (hV : V < 0) :
    firstChartCoordinate n eps V =
      -|-(-V)^(2*n)|^(1-(1-eps)^2*(1-1/(2*n))) := by
  have hn0 : n ≠ 0 := by linarith
  have ht : 0 < -V := by linarith
  have hpower : 2*n*(1-(1-eps)^2*(1-1/(2*n))) =
      1+(2*n-1)*eps*(2-eps) := by
    field_simp [hn0]
    ring
  rw [abs_neg,abs_of_pos (Real.rpow_pos_of_pos ht _),← Real.rpow_mul ht.le,hpower]
  rfl

/-- Graph node RIIE1-CIN (source L.2585), coordinate helper: the
source negative power chart has the actual inverse-coordinate factor as
its derivative. This is an ambient calculation at a negative point. -/
theorem first_chart_coordinate_hasDerivAt {n eps V : ℝ} (hV : V < 0) :
    HasDerivAt (firstChartCoordinate n eps) (firstChartFactor n eps V) V := by
  have ht : -V ≠ 0 := (neg_pos.mpr hV).ne'
  have hd := (((hasDerivAt_id V).neg).rpow_const
    (p := 1+(2*n-1)*eps*(2-eps)) (Or.inl ht)).neg
  convert hd using 1
  · rfl
  · simp only [firstChartFactor,Pi.neg_apply,id_eq]
    rw [show 1+(2*n-1)*eps*(2-eps)-1 = (2*n-1)*eps*(2-eps) by ring]
    ring

/-- Graph node RIIE1-CIN (source L.2585), coordinate helper: the
actual power chart is smooth on every closed negative incoming interval. -/
theorem first_chart_coordinate_contDiffOn {n eps a b : ℝ} {k : ℕ}
    (hb : b < 0) : ContDiffOn ℝ k (firstChartCoordinate n eps) (Icc a b) := by
  intro V hV
  have hneg : ContDiffAt ℝ k (fun t : ℝ => -t) V := contDiffAt_id.neg
  exact ((hneg.rpow_const_of_ne
    (show -V ≠ 0 from (neg_pos.mpr (hV.2.trans_lt hb)).ne')).neg).contDiffWithinAt

/-- Graph node RIIE1-CIN (source L.2585), domain helper: the source
chart maps a nondegenerate closed negative interval onto the interval of
its endpoint values and preserves its order. -/
theorem first_chart_coordinate_interval {n eps a b : ℝ} (hn : 4 ≤ n)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1) (ha : -1 ≤ a)
    (hab : a < b) (hb : b < 0) :
    StrictMonoOn (firstChartCoordinate n eps) (Icc a b) ∧
    firstChartCoordinate n eps a < firstChartCoordinate n eps b ∧
    firstChartCoordinate n eps '' Icc a b =
      Icc (firstChartCoordinate n eps a) (firstChartCoordinate n eps b) := by
  have hmono : StrictMonoOn (firstChartCoordinate n eps) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
      (first_chart_coordinate_contDiffOn (k := 1) hb).continuousOn
    intro V hV
    have hmem : V ∈ Icc a b := interior_subset hV
    rw [(first_chart_coordinate_hasDerivAt (hmem.2.trans_lt hb)).deriv]
    exact (first_chart_factor_bounds hn heps heps1 (ha.trans hmem.1)
      (hmem.2.trans_lt hb)).1
  exact ⟨hmono,hmono ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab,
    (first_chart_coordinate_contDiffOn (k := 1) hb).continuousOn.image_Icc_of_monotoneOn
      hab.le hmono.monotoneOn⟩

/-- Graph node RIIE1-CIN (source L.2585), within-domain chain rule:
the physical-V derivative of the epsilon-chart scalar is mu times its
V^epsilon derivative, including both endpoints of the closed interval. -/
theorem first_chart_pullback_deriv {n eps a b : ℝ} {f : ℝ → ℝ}
    (hn : 4 ≤ n) (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (ha : -1 ≤ a) (hab : a < b) (hb : b < 0)
    (hf : ContDiffOn ℝ 1 f
      (Icc (firstChartCoordinate n eps a) (firstChartCoordinate n eps b))) :
    ∀ V ∈ Icc a b,
      derivWithin (f ∘ firstChartCoordinate n eps) (Icc a b) V =
        firstChartFactor n eps V *
          derivWithin f (Icc (firstChartCoordinate n eps a)
            (firstChartCoordinate n eps b)) (firstChartCoordinate n eps V) := by
  obtain ⟨hmono,_,himage⟩ := first_chart_coordinate_interval hn heps heps1 ha hab hb
  have hmap : MapsTo (firstChartCoordinate n eps) (Icc a b)
      (Icc (firstChartCoordinate n eps a) (firstChartCoordinate n eps b)) := by
    intro V hV
    rw [← himage]
    exact mem_image_of_mem _ hV
  intro V hV
  have hdf := ((hf _ (hmap hV)).differentiableWithinAt (by norm_num)).hasDerivWithinAt
  have hdc : HasDerivWithinAt (firstChartCoordinate n eps)
      (firstChartFactor n eps V) (Icc a b) V :=
    (first_chart_coordinate_hasDerivAt (hV.2.trans_lt hb)).hasDerivWithinAt
  have hd := (hdf.comp V hdc hmap).derivWithin (uniqueDiffOn_Icc hab V hV)
  simpa only [mul_comm] using hd

/-- Graph node RIIE1-CIN (RIIE1-CLOSE section 7), scalar helper on
the actual two source charts. The refined IIF derivative estimate and the
matching-curve value imply the physical scalar value bound. Both mu bounds,
the pullback regularity, and the physical derivative identity are proved
inside this helper; none is an independent analytic premise. -/
theorem first_strip_scalar_values_in_source_charts
    {n a b eps C0 A B X Y : ℝ} {fE fB : ℝ → ℝ}
    (hn : 4 ≤ n) (ha : -1 ≤ a) (hab : a < b) (hb : b < 0)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hC0 : 0 ≤ C0) (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hfE : ContDiffOn ℝ 1 fE
      (Icc (firstChartCoordinate n eps a) (firstChartCoordinate n eps b)))
    (hfB : ContDiffOn ℝ 1 fB (Icc a b))
    (hcurve : |fE (firstChartCoordinate n eps a)-(1-eps)*fB a| ≤ C0*eps)
    (hP : ∀ V ∈ Icc a b,
      |derivWithin fE (Icc (firstChartCoordinate n eps a)
          (firstChartCoordinate n eps b)) (firstChartCoordinate n eps V)-
        (1-eps)*derivWithin fB (Icc a b) V| ≤
          A*eps*(X+(-Real.log (-V))*(-V)^(n-1)*Y))
    (hbackground : ∀ V ∈ Icc a b, |derivWithin fB (Icc a b) V| ≤ B) :
    ∀ V ∈ Icc a b,
      |fE (firstChartCoordinate n eps V)-(1-eps)*fB V| ≤
        (C0+2*((4*n+1)*A*(X+Y)+(4*n+1)*B))*eps := by
  obtain ⟨_,_,himage⟩ := first_chart_coordinate_interval hn heps heps1 ha hab hb
  have hmap : MapsTo (firstChartCoordinate n eps) (Icc a b)
      (Icc (firstChartCoordinate n eps a) (firstChartCoordinate n eps b)) := by
    intro V hV
    rw [← himage]
    exact mem_image_of_mem _ hV
  have hE : ContDiffOn ℝ 1 (fE ∘ firstChartCoordinate n eps) (Icc a b) :=
    hfE.comp (first_chart_coordinate_contDiffOn hb) hmap
  have hF : ContDiffOn ℝ 1
      (fun V => fE (firstChartCoordinate n eps V)-(1-eps)*fB V) (Icc a b) :=
    hE.sub (contDiffOn_const.mul hfB)
  apply first_strip_scalar_values hn ha hab.le hb heps heps1 hC0 hA
    (show 0 ≤ 4*n+1 by linarith) hB hX hY hF hcurve
    (mu := firstChartFactor n eps)
    (P := fun V => derivWithin fE
      (Icc (firstChartCoordinate n eps a) (firstChartCoordinate n eps b))
      (firstChartCoordinate n eps V)-(1-eps)*derivWithin fB (Icc a b) V)
    (Q := fun V => derivWithin fB (Icc a b) V)
  · intro V hV
    exact (first_chart_factor_bounds hn heps heps1 (ha.trans hV.1)
      (hV.2.trans_lt hb)).2
  · exact hP
  · exact hbackground
  · intro V hV
    have hEd := ((hE V hV).differentiableWithinAt (by norm_num)).hasDerivWithinAt
    have hBd := ((hfB V hV).differentiableWithinAt (by norm_num)).hasDerivWithinAt
    have hd : derivWithin (fun V => fE (firstChartCoordinate n eps V)-(1-eps)*fB V)
        (Icc a b) V = derivWithin (fE ∘ firstChartCoordinate n eps) (Icc a b) V-
          (1-eps)*derivWithin fB (Icc a b) V :=
      (hEd.sub (hBd.const_mul (1-eps))).derivWithin (uniqueDiffOn_Icc hab V hV)
    rw [hd]
    rw [first_chart_pullback_deriv hn heps heps1 ha hab hb hfE V hV]
    ring

end CriticalCollapse.RiiEps
