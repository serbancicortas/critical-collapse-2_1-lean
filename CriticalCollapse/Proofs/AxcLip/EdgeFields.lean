module

public import CriticalCollapse.Proofs.AxcLip.ReconstructedRadius

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.1 L.222):
the incoming tangential scalar edge data are continuous on the closed edge. -/
theorem edge_p₁_continuous {e : Edges} {ηe a b E₀ : ℝ}
    (he : HasEdgeData e ηe a b E₀) : ContinuousOn e.p₁ (Icc 0 ηe) := by
  obtain ⟨φ₁, φ₂, h₁, _, _, hp, _⟩ := he.scalar_primitives
  exact (h₁.continuousOn_derivWithin (uniqueDiffOn_Icc he.eta_pos) (by norm_num)).neg.congr hp

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.1 L.222):
the outgoing tangential scalar edge data are continuous on the closed edge. -/
theorem edge_q₂_continuous {e : Edges} {ηe a b E₀ : ℝ}
    (he : HasEdgeData e ηe a b E₀) : ContinuousOn e.q₂ (Icc 0 ηe) := by
  obtain ⟨φ₁, φ₂, _, h₂, _, _, hq⟩ := he.scalar_primitives
  exact (h₂.continuousOn_derivWithin (uniqueDiffOn_Icc he.eta_pos) (by norm_num)).congr hq

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 3, L.307):
the edge square-root weight lies in [0,1]. -/
theorem edge_weight_le_one {r s : ℝ} (hr : 0 < r) (hs : s ≤ r) :
    0 ≤ Real.sqrt (s / r) ∧ Real.sqrt (s / r) ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩⟩
  simpa using (div_le_one hr).2 hs

/-- A fixed edge term sqrt(s/r) p from CTMAIN-ORDER §B.4 L.300-L.301,
constructed on the source's punctured bounded-continuous function space. -/
noncomputable def edgeField {η a b E : ℝ} (R : Radius η a b (1 / 50))
    (s p : ℝ × ℝ → ℝ) (hs : ContinuousOn s (quadrant η))
    (hp : ContinuousOn p (quadrant η)) (_hE : 0 ≤ E)
    (hb : ∀ z ∈ quadrant η, |p z| ≤ E)
    (he : ∀ z ∈ quadrant η, s z ≤ R.r z) : Field η :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : {w : ℝ × ℝ // w ∈ quadrant η ∧ w ≠ (0, 0)} =>
      Real.sqrt (s z.1 / R.r z.1) * p z.1)
    (by
      have hc : ContinuousOn (fun z => Real.sqrt (s z / R.r z) * p z)
          (quadrant η \ {(0, 0)}) :=
        ((hs.mono sdiff_subset).div (R.regular.continuousOn.mono sdiff_subset)
          (fun z hz => (R.pos hz.1 hz.2).ne')).sqrt.mul (hp.mono sdiff_subset)
      exact hc.comp_continuous continuous_subtype_val (fun z => z.2))
    E (fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hw := edge_weight_le_one (R.pos z.2.1 z.2.2) (he _ z.2.1)
      calc
        Real.sqrt (s z.1 / R.r z.1) * |p z.1| ≤ 1 * E :=
          mul_le_mul hw.2 (hb _ z.2.1) (abs_nonneg _) (by norm_num)
        _ = E := one_mul E)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.307):
the fixed edge term obeys the exact edge-data norm bound. -/
theorem edgeField_norm_le {η a b E : ℝ} (R : Radius η a b (1 / 50))
    (s p : ℝ × ℝ → ℝ) (hs : ContinuousOn s (quadrant η))
    (hp : ContinuousOn p (quadrant η)) (hE : 0 ≤ E)
    (hb : ∀ z ∈ quadrant η, |p z| ≤ E)
    (he : ∀ z ∈ quadrant η, s z ≤ R.r z) :
    ‖edgeField R s p hs hp hE hb he‖ ≤ E := by
  apply (BoundedContinuousFunction.norm_le hE).2
  intro z
  change |Real.sqrt (s z.1 / R.r z.1) * p z.1| ≤ E
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hw := edge_weight_le_one (R.pos z.2.1 z.2.2) (he _ z.2.1)
  simpa only [one_mul] using mul_le_mul hw.2 (hb _ z.2.1) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 estimate E, L.312):
the fixed edge field has radius-Lipschitz constant E eta/m in the actual
punctured sup norm. -/
theorem edgeField_radius_norm_le {η a b E m d : ℝ}
    (R S : Radius η a b (1 / 50)) (hm : 0 < m) (hmb : m ≤ b) (hd : 0 ≤ d)
    (s p : ℝ × ℝ → ℝ) (hs : ContinuousOn s (quadrant η))
    (hp : ContinuousOn p (quadrant η)) (hE : 0 ≤ E)
    (hb : ∀ z ∈ quadrant η, |p z| ≤ E)
    (hs0 : ∀ z ∈ quadrant η, 0 ≤ s z)
    (heR : ∀ z ∈ quadrant η, s z ≤ R.r z)
    (heS : ∀ z ∈ quadrant η, s z ≤ S.r z)
    (hΔr : ∀ z ∈ quadrant η, |R.r z - S.r z| ≤ z.1 * z.2 * d) :
    ‖edgeField R s p hs hp hE hb heR - edgeField S s p hs hp hE hb heS‖ ≤ E * η * d / m := by
  have hη := R.eta_pos.le
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  change |Real.sqrt (s z.1 / R.r z.1) * p z.1 -
    Real.sqrt (s z.1 / S.r z.1) * p z.1| ≤ _
  rw [Real.sqrt_div (hs0 _ z.2.1), Real.sqrt_div (hs0 _ z.2.1)]
  have h := radius_edge_difference R S hm hmb hd hE (hb _ z.2.1) z.2.1 z.2.2
    (heR _ z.2.1) (heS _ z.2.1) (hΔr _ z.2.1)
  convert h using 1
  congr 1
  ring

end CriticalCollapse.AxcLip
