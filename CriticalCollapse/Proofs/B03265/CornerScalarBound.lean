module

public import CriticalCollapse.Proofs.B03265.CornerEdgeForcing

@[expose] public section
namespace CriticalCollapse.B03265
open Set MeasureTheory AxcK3Verified

/-- Graph node BNC09-03, order-one geometry:
the normalized source slope window bounds both coefficient ratios by 1.1. -/
theorem bnc0903_normalized_ratios {η : ℝ}
    (R : Radius η (1/2) (1/2) (27/1000)) {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    radiusA η R.r z / radiusB η R.r z ≤ (11/10:ℝ) ∧
      radiusB η R.r z / radiusA η R.r z ≤ (11/10:ℝ) := by
  obtain ⟨ha,hb⟩ := R.ratios_le hz
  norm_num [AxcK.axcRho] at ha hb
  exact ⟨ha.trans (by norm_num),hb.trans (by norm_num)⟩

/-- Graph node BNC09-03, order-one estimate ( BNC09-03 NOTE): the actual two transport equations with
edge bound B imply uniform P and Q bounds, by absorption of the 0.684
loop. No bound on the solution is assumed beyond its source field class. -/
theorem bnc0903_orderOne_edge_bound {η B : ℝ}
    (R : Radius η (1/2) (1/2) (27/1000))
    {p q : ℝ × ℝ → ℝ} (hp : IsSourceTransportField η p)
    (hq : ContinuousOn q (quadrant η)) (hB : 0 ≤ B)
    (hpedge : ∀ x ∈ Icc 0 η, |p (x,0)| ≤ B)
    (hqedge : ∀ y ∈ Icc 0 η, |q (0,y)| ≤ B)
    (hrows : ∀ z : Punctured η,
      p z.1 = scalarEdgeP η R.r p z.1 + transportP η R.r q z ∧
      q z.1 = scalarEdgeQ η R.r q z.1 + transportQ η R.r p z) :
    fieldSup η p ≤ 7*B ∧ fieldSup η q ≤ 9*B ∧
      ∀ z ∈ quadrant η, |p z| ≤ 7*B ∧ |q z| ≤ 9*B := by
  have hpm := sourceField_isTransportField R.eta_pos.le hp
  have hzero : (0:ℝ) ∈ Icc 0 η := ⟨le_rfl,R.eta_pos.le⟩
  have hS : 0 ≤ fieldSup η p :=
    (abs_nonneg _).trans (gtAxc_abs_le_fieldSup hpm (z := (0,0)) ⟨hzero,hzero⟩)
  have he := sourceField_isTransportField R.eta_pos.le
    (bnc0903_scalarEdgeQ_field R hq hB hqedge)
  have hloop := bnc0903_orderOne_inhomogeneous R hp hq hB hqedge hrows
  have hpoint : ∀ z ∈ quadrant η,
      |p z| ≤ (21/10:ℝ)*B + (684/1000:ℝ)*fieldSup η p := by
    intro z hz
    by_cases hc : z = (0,0)
    · subst z
      have h := hpedge 0 hzero
      nlinarith
    · let w : Punctured η := ⟨z,hz,hc⟩
      have hx := hz.1
      have hy := hz.2
      have hEdge := (bnc0903_scalarEdges_bound R hB hpedge hqedge z hz).1
      have hT := (gtAxc_K1P_of_bounds R hy hx hc he
        (fun t ht => (bnc0903_scalarEdges_bound R hB hpedge hqedge
          (z.1,t) ⟨hx,⟨ht.1,ht.2.trans hy.2⟩⟩).2)
        (fun t ht => (bnc0903_normalized_ratios R (z := (z.1,t))
          ⟨hx,⟨ht.1,ht.2.trans hy.2⟩⟩).2)).2
      have hT' : |transportP η R.r (scalarEdgeQ η R.r q) w| ≤ (11/10:ℝ)*B := by
        change |transportP η R.r (scalarEdgeQ η R.r q) w| ≤ _ at hT
        have hn := mul_nonneg (Real.sqrt_nonneg (R.r (z.1,0)/R.r z)) hB
        nlinarith
      have hK := gtAxc_K3_pointwise R hpm hx hy hc
      have hK' : |twoStep η R.r p w| ≤ (684/1000:ℝ)*fieldSup η p :=
        hK.trans (mul_le_mul_of_nonneg_right bnc0903_kernel_at_cutoff.le hS)
      rw [hloop w]
      exact (abs_add_le _ _).trans
        ((add_le_add ((abs_add_le _ _).trans (add_le_add hEdge hT')) hK').trans
          (by ring_nf; exact le_rfl))
  have hSup : fieldSup η p ≤ (21/10:ℝ)*B + (684/1000:ℝ)*fieldSup η p := by
    apply csSup_le
    · exact ⟨_,⟨(0,0),⟨hzero,hzero⟩,rfl⟩⟩
    · rintro v ⟨z,hz,rfl⟩
      exact hpoint z hz
  have hP : fieldSup η p ≤ 7*B := by nlinarith
  have hQpoint : ∀ z ∈ quadrant η, |q z| ≤ 9*B := by
    intro z hz
    by_cases hc : z = (0,0)
    · subst z
      exact (hqedge 0 hzero).trans (by nlinarith)
    · let w : Punctured η := ⟨z,hz,hc⟩
      have heq := (hrows w).2
      have hEdge := (bnc0903_scalarEdges_bound R hB hpedge hqedge z hz).2
      have hT := (gtAxc_K1Q_of_bounds R hz.1 hz.2 hc hpm
        (fun t ht => gtAxc_abs_le_fieldSup hpm ⟨⟨ht.1,ht.2.trans hz.1.2⟩,hz.2⟩)
        (fun t ht => (bnc0903_normalized_ratios R (z := (t,z.2))
          ⟨⟨ht.1,ht.2.trans hz.1.2⟩,hz.2⟩).1)).2
      have hT' : |transportQ η R.r p w| ≤ (11/10:ℝ)*fieldSup η p := by
        have hn := mul_nonneg (Real.sqrt_nonneg (R.r (0,z.2)/R.r z)) hS
        nlinarith
      rw [heq]
      have ht := (abs_add_le _ _).trans (add_le_add hEdge hT')
      nlinarith
  have hQ : fieldSup η q ≤ 9*B := by
    apply csSup_le
    · exact ⟨_,⟨(0,0),⟨hzero,hzero⟩,rfl⟩⟩
    · rintro v ⟨z,hz,rfl⟩
      exact hQpoint z hz
  exact ⟨hP,hQ,fun z hz => ⟨(gtAxc_abs_le_fieldSup hpm hz).trans hP,hQpoint z hz⟩⟩

/-- Graph node BNC09-03, actual order-one estimate:
the frozen double-null solution satisfies the uniform 7B,9B scalar bounds
on the actual corner chart, once its bootstrap geometry is inserted. -/
theorem bnc0903_actual_orderOne_bound
    {Λ c η B : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hη : 0 < η)
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hmap : MapsTo (Bnc181.cornerChart c) (quadrant η) D)
    (hr0 : r (c,c) = 0)
    (hA : 0 < partialV D r (c,c)) (hB0 : partialU D r (c,c) < 0)
    (hrpos : ∀ z ∈ quadrant η, z ≠ (0,0) → 0 < r (Bnc181.cornerChart c z))
    (R : Radius η (1/2) (1/2) (27/1000)) (hr : R.r = r ∘ Bnc181.cornerChart c)
    (hB : 0 ≤ B)
    (hpedge : ∀ x ∈ Icc 0 η, |AxcGeo2.scalarP η (φ ∘ Bnc181.cornerChart c) (x,0)| ≤ B)
    (hqedge : ∀ y ∈ Icc 0 η, |AxcGeo2.scalarQ η (φ ∘ Bnc181.cornerChart c) (0,y)| ≤ B) :
    ∀ z ∈ quadrant η,
      |AxcGeo2.scalarP η (φ ∘ Bnc181.cornerChart c) z| ≤ 7*B ∧
      |AxcGeo2.scalarQ η (φ ∘ Bnc181.cornerChart c) z| ≤ 9*B := by
  obtain ⟨Y,hrY,hω,hφ⟩ := Bnc181.corner_c1Class hΛ hη hX hmap hr0 hA hB0 hrpos
  have hIF := (AxcGeo2.gtAxcIfForm Y).1
  have hrows := bnc0903_transport_operator_rows hIF
  rw [← hφ] at hpedge hqedge ⊢
  have hR : R.r = Y.r := hr.trans hrY.symm
  rw [← hR] at hrows
  exact (bnc0903_orderOne_edge_bound R hIF.p_field Y.continuous_q hB hpedge hqedge hrows).2.2

end CriticalCollapse.B03265
