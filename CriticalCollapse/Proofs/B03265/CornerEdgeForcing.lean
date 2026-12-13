module

public import CriticalCollapse.Proofs.B03265.CornerTransportPDE

@[expose] public section
namespace CriticalCollapse.B03265
open Set MeasureTheory AxcK3Verified

/-- The horizontal edge contribution to the scalar Q transport,
 . -/
noncomputable def scalarEdgeQ (_η : ℝ) (r q : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.sqrt (r (0,z.2))*q (0,z.2)/Real.sqrt (r z)

/-- The vertical edge contribution to the scalar P transport,
 . -/
noncomputable def scalarEdgeP (_η : ℝ) (r p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.sqrt (r (z.1,0))*p (z.1,0)/Real.sqrt (r z)

/-- Graph node BNC09-03, order-one edge forcing:
a square-root weighted edge value never exceeds its unweighted bound. -/
theorem bnc0903_weightedEdge_bound {a b v B : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hB : 0 ≤ B) (hv : |v| ≤ B) :
    |Real.sqrt a*v/Real.sqrt b| ≤ B := by
  by_cases hb : b = 0
  · simp [hb,hB]
  · have hbpos : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb)
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg a),
      abs_of_nonneg (Real.sqrt_nonneg b)]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hbpos)).2
    calc
      Real.sqrt a*|v| ≤ Real.sqrt a*B :=
        mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg a)
      _ ≤ Real.sqrt b*B := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hab) hB
      _ = B*Real.sqrt b := mul_comm _ _

/-- Graph node BNC09-03, order-one edge forcing:
both source edge terms inherit the same data bound everywhere. -/
theorem bnc0903_scalarEdges_bound {η a b κ B : ℝ} (R : Radius η a b κ)
    {p q : ℝ × ℝ → ℝ} (hB : 0 ≤ B)
    (hp : ∀ x ∈ Icc 0 η, |p (x,0)| ≤ B)
    (hq : ∀ y ∈ Icc 0 η, |q (0,y)| ≤ B) :
    ∀ z ∈ quadrant η,
      |scalarEdgeP η R.r p z| ≤ B ∧ |scalarEdgeQ η R.r q z| ≤ B := by
  intro z hz
  have h0 : (0:ℝ) ∈ Icc 0 η := ⟨le_rfl,R.eta_pos.le⟩
  exact ⟨bnc0903_weightedEdge_bound (R.nonneg ⟨hz.1,h0⟩)
      (R.edge_le hz.1 hz.2).2 hB (hp _ hz.1),
    bnc0903_weightedEdge_bound (R.nonneg ⟨h0,hz.2⟩)
      (R.edge_le hz.1 hz.2).1 hB (hq _ hz.2)⟩

/-- Graph node BNC09-03, order-one edge forcing:
the weighted Q edge term belongs to the actual Lemma K input class. -/
theorem bnc0903_scalarEdgeQ_field {η a b κ B : ℝ} (R : Radius η a b κ)
    {q : ℝ × ℝ → ℝ} (hq : ContinuousOn q (quadrant η))
    (hB : 0 ≤ B) (hedge : ∀ y ∈ Icc 0 η, |q (0,y)| ≤ B) :
    IsSourceTransportField η (scalarEdgeQ η R.r q) := by
  have hm : MapsTo (fun z : ℝ × ℝ => (0,z.2))
      (quadrant η \ {(0,0)}) (quadrant η) :=
    fun z hz => ⟨⟨le_rfl,R.eta_pos.le⟩,hz.1.2⟩
  have he := R.regular.continuousOn.comp
    (continuous_const.prodMk continuous_snd).continuousOn hm
  have hqe := hq.comp (continuous_const.prodMk continuous_snd).continuousOn hm
  refine ⟨(he.sqrt.mul hqe).div (R.regular.continuousOn.mono sdiff_subset).sqrt
    (fun z hz => (Real.sqrt_pos.mpr (R.pos hz.1 hz.2)).ne'), B, ?_⟩
  intro z hz
  exact bnc0903_weightedEdge_bound
    (R.nonneg ⟨⟨le_rfl,R.eta_pos.le⟩,hz.2⟩)
    (R.edge_le hz.1 hz.2).1 hB (hedge _ hz.2)

/-- Graph node BNC09-03, order-one inhomogeneous loop: substitution of the actual Q row into the P row separates
the edge forcing from the two-step operator. -/
theorem bnc0903_orderOne_inhomogeneous {η a b κ B : ℝ} (R : Radius η a b κ)
    {p q : ℝ × ℝ → ℝ} (hp : IsSourceTransportField η p)
    (hq : ContinuousOn q (quadrant η)) (hB : 0 ≤ B)
    (hqedge : ∀ y ∈ Icc 0 η, |q (0,y)| ≤ B)
    (hrows : ∀ z : Punctured η,
      p z.1 = scalarEdgeP η R.r p z.1 + transportP η R.r q z ∧
      q z.1 = scalarEdgeQ η R.r q z.1 + transportQ η R.r p z) :
    ∀ z : Punctured η,
      p z.1 = scalarEdgeP η R.r p z.1 +
        transportP η R.r (scalarEdgeQ η R.r q) z + twoStep η R.r p z := by
  have he := sourceField_isTransportField R.eta_pos.le
    (bnc0903_scalarEdgeQ_field R hq hB hqedge)
  have hpm := sourceField_isTransportField R.eta_pos.le hp
  rintro ⟨⟨x,y⟩,⟨hx,hy⟩,hz⟩
  have hi := (gtAxc_K1P_of_bounds R hy hx hz he
    (fun t ht => gtAxc_abs_le_fieldSup he ⟨hx,⟨ht.1,ht.2.trans hy.2⟩⟩)
    (fun t ht => R.le_ratioPSup ⟨hx,⟨ht.1,ht.2.trans hy.2⟩⟩)).1
  have hj := gtAxc_twoStep_integrable R hpm hx hy hz
  have heq : transportP η R.r q ⟨(x,y),⟨hx,hy⟩,hz⟩ =
      transportP η R.r (scalarEdgeQ η R.r q) ⟨(x,y),⟨hx,hy⟩,hz⟩ +
      twoStep η R.r p ⟨(x,y),⟨hx,hy⟩,hz⟩ := by
    simp only [twoStep, transportP]
    rw [← add_div, ← intervalIntegral.integral_add hi hj]
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le hy.1] at ht
    have htη : t ∈ Icc 0 η := ⟨ht.1.le,ht.2.trans hy.2⟩
    have hne : (x,t) ≠ (0,0) := fun h => ht.1.ne' (congrArg Prod.snd h)
    rw [(hrows ⟨(x,t),⟨hx,htη⟩,hne⟩).2,
      sourceQForComposition_eq (z := (x,t)) ⟨hx,htη⟩ hne]
    ring
  rw [(hrows ⟨(x,y),⟨hx,hy⟩,hz⟩).1,heq]
  ring

end CriticalCollapse.B03265
