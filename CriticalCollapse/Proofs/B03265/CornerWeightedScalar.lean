module

public import CriticalCollapse.Proofs.B03265.CornerScalarBound

@[expose] public section
namespace CriticalCollapse.B03265
open Set AxcK3Verified

/-- Graph node BNC09-03, unequal-slope order-one rows: the source ratios retain their exact a/b
weights. These weights cancel when a rectangle is pulled back to a square. -/
theorem bnc0903_weighted_ratios {η a b : ℝ} (R : Radius η a b (27/1000))
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    radiusA η R.r z/radiusB η R.r z ≤ (11/10:ℝ)*a/b ∧
      radiusB η R.r z/radiusA η R.r z ≤ (11/10:ℝ)*b/a := by
  have hρ : AxcK.axcRho (27/1000) ≤ (11/10:ℝ) := by norm_num [AxcK.axcRho]
  obtain ⟨h1,h2⟩ := R.ratios_le hz
  constructor
  · exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hρ R.a_pos.le) R.b_pos.le)
  · exact h2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hρ R.b_pos.le) R.a_pos.le)

/-- Graph node BNC09-03, unequal-slope one-step bound: retain the source slope ratios in the two operator estimates. -/
theorem bnc0903_weighted_oneStep {η a b S : ℝ} (R : Radius η a b (27/1000))
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p) (hS : 0 ≤ S)
    (hb : ∀ z ∈ quadrant η, |p z| ≤ S) (z : Punctured η) :
    |transportQ η R.r p z| ≤ ((11/10:ℝ)*a/b)*S ∧
      |transportP η R.r p z| ≤ ((11/10:ℝ)*b/a)*S := by
  have ha := R.a_pos
  have hbpos := R.b_pos
  rcases z with ⟨⟨x,y⟩,⟨hx,hy⟩,hz⟩
  have hQ := (gtAxc_K1Q_of_bounds R hx hy hz hp
    (fun t ht => hb (t,y) ⟨⟨ht.1,ht.2.trans hx.2⟩,hy⟩)
    (fun t ht => (bnc0903_weighted_ratios R (z := (t,y))
      ⟨⟨ht.1,ht.2.trans hx.2⟩,hy⟩).1)).2
  have hP := (gtAxc_K1P_of_bounds R hy hx hz hp
    (fun t ht => hb (x,t) ⟨hx,⟨ht.1,ht.2.trans hy.2⟩⟩)
    (fun t ht => (bnc0903_weighted_ratios R (z := (x,t))
      ⟨hx,⟨ht.1,ht.2.trans hy.2⟩⟩).2)).2
  constructor
  · exact hQ.trans (by
      calc
        _ ≤ ((11/10:ℝ)*a/b)*1*S := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.sqrt_nonneg _)) (by positivity)) hS
        _ = _ := by ring)
  · exact hP.trans (by
      calc
        _ ≤ ((11/10:ℝ)*b/a)*1*S := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.sqrt_nonneg _)) (by positivity)) hS
        _ = _ := by ring)

/-- Graph node BNC09-03, weighted order-one absorption (graph NOTE): the 0.684 loop controls both scalar derivatives
with their exact unequal corner-slope weights, uniformly in a/b. -/
theorem bnc0903_weighted_scalar_bound {η a b B : ℝ}
    (R : Radius η a b (27/1000)) {p q : ℝ × ℝ → ℝ}
    (hp : IsSourceTransportField η p) (hq : ContinuousOn q (quadrant η)) (hB : 0 ≤ B)
    (hpedge : ∀ x ∈ Icc 0 η, |p (x,0)| ≤ b*B)
    (hqedge : ∀ y ∈ Icc 0 η, |q (0,y)| ≤ a*B)
    (hrows : ∀ z : Punctured η,
      p z.1=scalarEdgeP η R.r p z.1+transportP η R.r q z ∧
      q z.1=scalarEdgeQ η R.r q z.1+transportQ η R.r p z) :
    fieldSup η p ≤ 7*b*B ∧ ∀ z ∈ quadrant η, |p z| ≤ 7*b*B ∧ |q z| ≤ 9*a*B := by
  have ha := R.a_pos
  have hbpos := R.b_pos
  have haB : 0 ≤ a*B := mul_nonneg R.a_pos.le hB
  have hbB : 0 ≤ b*B := mul_nonneg R.b_pos.le hB
  have hpm := sourceField_isTransportField R.eta_pos.le hp
  have hzero : (0:ℝ) ∈ Icc 0 η := ⟨le_rfl,R.eta_pos.le⟩
  have hS : 0 ≤ fieldSup η p := (abs_nonneg _).trans
    (gtAxc_abs_le_fieldSup hpm (z := (0,0)) ⟨hzero,hzero⟩)
  have hEdgeP (z : ℝ × ℝ) (hz : z ∈ quadrant η) : |scalarEdgeP η R.r p z| ≤ b*B :=
    bnc0903_weightedEdge_bound (R.nonneg ⟨hz.1,hzero⟩) (R.edge_le hz.1 hz.2).2 hbB (hpedge _ hz.1)
  have hEdgeQ (z : ℝ × ℝ) (hz : z ∈ quadrant η) : |scalarEdgeQ η R.r q z| ≤ a*B :=
    bnc0903_weightedEdge_bound (R.nonneg ⟨hzero,hz.2⟩) (R.edge_le hz.1 hz.2).1 haB (hqedge _ hz.2)
  have he := sourceField_isTransportField R.eta_pos.le
    (bnc0903_scalarEdgeQ_field R hq haB hqedge)
  have hloop := bnc0903_orderOne_inhomogeneous R hp hq haB hqedge hrows
  have hpoint : ∀ z ∈ quadrant η, |p z| ≤ (21/10:ℝ)*b*B+(684/1000:ℝ)*fieldSup η p := by
    intro z hz
    by_cases hc : z=(0,0)
    · subst z
      have hh := hpedge 0 hzero
      nlinarith
    · let w : Punctured η := ⟨z,hz,hc⟩
      have ht := (bnc0903_weighted_oneStep R he haB hEdgeQ w).2
      have ht' : |transportP η R.r (scalarEdgeQ η R.r q) w| ≤ (11/10:ℝ)*b*B := by
        convert ht using 1
        field_simp [R.a_pos.ne']
      have hk := gtAxc_K3_pointwise R hpm hz.1 hz.2 hc
      have hk' : |twoStep η R.r p w| ≤ (684/1000:ℝ)*fieldSup η p :=
        hk.trans (mul_le_mul_of_nonneg_right bnc0903_kernel_at_cutoff.le hS)
      rw [hloop w]
      have hh := (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (hEdgeP z hz) ht')) hk')
      nlinarith
  have hSup : fieldSup η p ≤ (21/10:ℝ)*b*B+(684/1000:ℝ)*fieldSup η p := by
    apply csSup_le
    · exact ⟨_,⟨(0,0),⟨hzero,hzero⟩,rfl⟩⟩
    · rintro v ⟨z,hz,rfl⟩
      exact hpoint z hz
  have hP : fieldSup η p ≤ 7*b*B := by nlinarith
  refine ⟨hP,?_⟩
  intro z hz
  refine ⟨(gtAxc_abs_le_fieldSup hpm hz).trans hP,?_⟩
  by_cases hc : z=(0,0)
  · subst z
    exact (hqedge 0 hzero).trans (by nlinarith)
  · let w : Punctured η := ⟨z,hz,hc⟩
    have ht := (bnc0903_weighted_oneStep R hpm hS
      (fun z hz => gtAxc_abs_le_fieldSup hpm hz) w).1
    have ht' : |transportQ η R.r p w| ≤ (77/10:ℝ)*a*B := by
      have hh := ht.trans (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ (11/10:ℝ)*a/b))
      convert hh using 1
      field_simp [R.b_pos.ne']
      ring
    rw [(hrows w).2]
    have hh := (abs_add_le _ _).trans (add_le_add (hEdgeQ z hz) ht')
    nlinarith

end CriticalCollapse.B03265
