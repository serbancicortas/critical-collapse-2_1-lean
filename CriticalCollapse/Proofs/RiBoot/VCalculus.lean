module

public import CriticalCollapse.Proofs.RiBoot.Saturation
public import CriticalCollapse.Proofs.GarfEight.Chart

@[expose] public section

namespace CriticalCollapse.RiBoot

open GarfExact GarfEight Set Filter Topology

/--: second derivative of v=-(-V)^(2n). -/
noncomputable def chartD2 (n V : ℝ) : ℝ := -2*n*(2*n-1)*(-V)^(2*n-2)
/--: third derivative of the coordinate map. -/
noncomputable def chartD3 (n V : ℝ) : ℝ := 2*n*(2*n-1)*(2*n-2)*(-V)^(2*n-3)
/--: fourth derivative of the coordinate map. -/
noncomputable def chartD4 (n V : ℝ) : ℝ := -2*n*(2*n-1)*(2*n-2)*(2*n-3)*(-V)^(2*n-4)

/-- Graph node R1F-GAR4: local derivative
of a real power on the negative V half-line. -/
theorem r1fGar4_powerDerivative (A q : ℝ) {V : ℝ} (hV : V < 0) :
    HasDerivAt (fun W => A*(-W)^q) (-A*q*(-V)^(q-1)) V := by
  have h := (((hasDerivAt_id V).neg).rpow_const (p := q)
    (Or.inl (neg_pos.2 hV).ne')).const_mul A
  convert h using 1
  · funext W; rfl
  · simp only [Pi.neg_apply,id_eq]
    ring

/-- Graph node R1F-GAR4: four exact
coordinate derivatives on V<0. -/
theorem r1fGar4_chartJets (n : ℝ) {V : ℝ} (hV : V < 0) :
    HasDerivAt (chartV n) (chartJacobian n V) V ∧
    HasDerivAt (chartJacobian n) (chartD2 n V) V ∧
    HasDerivAt (chartD2 n) (chartD3 n V) V ∧
    HasDerivAt (chartD3 n) (chartD4 n V) V := by
  refine ⟨garfEight_chartJacobian n V hV,?_,?_,?_⟩
  · have h := r1fGar4_powerDerivative (2*n) (2*n-1) hV
    rw [show 2*n-1-1 = 2*n-2 by ring] at h
    convert h using 1
    · funext W; rfl
    · dsimp only [chartD2]
      ring
  · have h := r1fGar4_powerDerivative (-2*n*(2*n-1)) (2*n-2) hV
    rw [show 2*n-2-1 = 2*n-3 by ring] at h
    convert h using 1
    · funext W; rfl
    · dsimp only [chartD3]
      ring
  · have h := r1fGar4_powerDerivative (2*n*(2*n-1)*(2*n-2)) (2*n-3) hV
    rw [show 2*n-3-1 = 2*n-4 by ring] at h
    convert h using 1
    · funext W; rfl
    · dsimp only [chartD4]
      ring

/-- Graph node R1F-GAR4: an ambient local
certificate computes the frozen outgoing derivative on a fixed-u slice. -/
theorem r1fGar4_sliceDerivative {F : ℝ × ℝ → ℝ} {u v : ℝ}
    (hf : DifferentiableAt ℝ F (u,v)) (hp : (u,v) ∈ D0) :
    HasDerivAt (fun w => F (u,w)) (partialV D0 F (u,v)) v := by
  have h := hf.hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))
  simpa only [Function.comp_def,partialV,hf.fderivWithin (garfExact_uniqueDiff _ hp)] using h

/-- Graph node R1F-GAR4: local fixed-u
certificates for the first three derivatives of sqrt(r_G) phi_G,v. -/
theorem r1fGar4_sliceJets (c : ℝ) {u v : ℝ} (hp : (u,v) ∈ D0) (ht : u < v) :
    HasDerivAt (fun w => sqrtRadius (u,w)*phiV c (u,w)) (garfG1 c (u,v)) v ∧
    HasDerivAt (fun w => garfG1 c (u,w)) (garfG2 c (u,v)) v ∧
    HasDerivAt (fun w => garfG2 c (u,w)) (garfG3 c (u,v)) v := by
  have hs := r1fGar4_sqrtRadiusJet hp ht
  have hsn : sqrtRadius (u,v) ≠ 0 := (Real.sqrt_pos.2
    ((garfExact_radius_sign hp).2.1.mpr ht)).ne'
  have h0 := hs.mul (garfExact_phiV_jet c hp)
  have h1 := (hs.mul (garfExact_phiVV_jet c hp)).add
    (((garfExact_phiV_jet c hp).div hs hsn).scale (1/4))
  have h2 := ((hs.mul (r1fGar4_fourthJet c hp)).add
    (((garfExact_phiVV_jet c hp).div hs hsn).scale (1/2))).sub
    (((garfExact_phiV_jet c hp).div (hs.pow 3) (pow_ne_zero _ hsn)).scale (1/16))
  constructor
  · have hd := r1fGar4_sliceDerivative h0.differentiableAt hp
    rw [(h0.partials hp).2] at hd
    convert hd using 1
    dsimp [garfG1]
    ring
  constructor
  · have hd := r1fGar4_sliceDerivative h1.differentiableAt hp
    change HasDerivAt (fun w => garfG1 c (u,w)) (partialV D0 (garfG1 c) (u,v)) v at hd
    rwa [r1fGar4_gSecond c hp ht] at hd
  · have hd := r1fGar4_sliceDerivative h2.differentiableAt hp
    change HasDerivAt (fun w => garfG2 c (u,w)) (partialV D0 (garfG2 c) (u,v)) v at hd
    rwa [r1fGar4_gThird c hp ht] at hd

/--: the open fixed-u coordinate domain off Gamma. -/
def chartInterior (n u : ℝ) : Set ℝ := {V | V < 0 ∧ u < chartV n V}

/--: sqrt(r_G) phi_G,V, using a within-domain derivative. -/
noncomputable def chartG (c n u V : ℝ) : ℝ :=
  sqrtRadius (u,chartV n V)*derivWithin (chartPhi c n u) (Iio 0) V

/--: chartG expressed by the coordinate Jacobian. -/
noncomputable def chartG0 (c n u V : ℝ) : ℝ :=
  chartJacobian n V*(sqrtRadius (u,chartV n V)*phiV c (u,chartV n V))
/--: first V product/chain-rule expression. -/
noncomputable def chartG1 (c n u V : ℝ) : ℝ :=
  chartD2 n V*(sqrtRadius (u,chartV n V)*phiV c (u,chartV n V))+
    (chartJacobian n V)^2*garfG1 c (u,chartV n V)
/--: second V product/chain-rule expression. -/
noncomputable def chartG2 (c n u V : ℝ) : ℝ :=
  chartD3 n V*(sqrtRadius (u,chartV n V)*phiV c (u,chartV n V))+
    3*chartJacobian n V*chartD2 n V*garfG1 c (u,chartV n V)+
    (chartJacobian n V)^3*garfG2 c (u,chartV n V)
/--: exact third V product/chain-rule expression. -/
noncomputable def chartG3 (c n u V : ℝ) : ℝ :=
  chartD4 n V*(sqrtRadius (u,chartV n V)*phiV c (u,chartV n V))+
    (4*chartJacobian n V*chartD3 n V+3*(chartD2 n V)^2)*garfG1 c (u,chartV n V)+
    6*(chartJacobian n V)^2*chartD2 n V*garfG2 c (u,chartV n V)+
    (chartJacobian n V)^4*garfG3 c (u,chartV n V)

/-- Graph node R1F-GAR4: all three
V derivative certificates, before substituting a matching curve. -/
theorem r1fGar4_chartGJets (c n u : ℝ) {V : ℝ} (hV : V ∈ chartInterior n u) :
    HasDerivAt (chartG0 c n u) (chartG1 c n u V) V ∧
    HasDerivAt (chartG1 c n u) (chartG2 c n u V) V ∧
    HasDerivAt (chartG2 c n u) (chartG3 c n u V) V := by
  have hp : (u,chartV n V) ∈ D0 :=
    ⟨hV.2.le,neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.2 hV.1) _)⟩
  obtain ⟨h0,h1,h2⟩ := r1fGar4_sliceJets c hp hV.2
  obtain ⟨hv0,hv1,hv2,hv3⟩ := r1fGar4_chartJets n hV.1
  have hg0 := h0.comp V hv0
  have hg1 := h1.comp V hv0
  have hg2 := h2.comp V hv0
  constructor
  · have h := hv1.mul hg0
    convert h using 1
    · funext W
      simp only [chartG0,Pi.mul_apply,Function.comp_apply]
    · simp only [chartG1,Function.comp_apply]
      ring
  constructor
  · have h := (hv2.mul hg0).add ((hv1.pow 2).mul hg1)
    convert h using 1
    · funext W
      simp only [chartG1,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Function.comp_apply]
    · simp only [chartG2,Pi.pow_apply,Function.comp_apply]
      ring
  · have h := ((hv3.mul hg0).add ((((hv1.const_mul 3).mul hv2).mul hg1))).add
      ((hv1.pow 3).mul hg2)
    convert h using 1
    · funext W
      simp only [chartG2,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Function.comp_apply]
    · simp only [chartG3,Pi.mul_apply,Pi.pow_apply,Function.comp_apply]
      ring

/-- Graph node R1F-GAR4: the fixed-u
off-centre chart domain is open; regularity is entirely local. -/
theorem r1fGar4_chartOpen {n u : ℝ} (hn : 0 < n) : IsOpen (chartInterior n u) := by
  have hc : Continuous (chartV n) := by
    unfold chartV
    exact ((continuous_neg.rpow_const (fun _ => Or.inr (by positivity))).neg)
  exact isOpen_Iio.inter (isOpen_lt continuous_const hc)

/-- Graph node R1F-GAR4: the source
chart scalar derivative equals the Jacobian expression on its domain. -/
theorem r1fGar4_chartGEqual (c n u : ℝ) : EqOn (chartG c n u) (chartG0 c n u) (chartInterior n u) := by
  intro V hV
  have hp : (u,chartV n V) ∈ D0 :=
    ⟨hV.2.le,neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.2 hV.1) _)⟩
  have hd := r1fGar4_sliceDerivative (garfExact_phi_jet c hp).differentiableAt hp
  rw [((garfExact_phi_jet c hp).partials hp).2] at hd
  have h := (hd.comp V (garfEight_chartJacobian n V hV.1)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Iio _ V hV.1)
  change sqrtRadius (u,chartV n V)*
    derivWithin ((fun w => phi c (u,w)) ∘ chartV n) (Iio 0) V = _
  rw [h]
  dsimp only [chartG0]
  ring

/-- Graph node R1F-GAR4: the source
third V derivative equals the exact four-term chain expression. -/
theorem r1fGar4_chartThird (c u : ℝ) {n V : ℝ} (hn : 0 < n)
    (hV : V ∈ chartInterior n u) :
    iteratedDerivWithin 3 (chartG c n u) (Iio 0) V = chartG3 c n u V := by
  have ho := r1fGar4_chartOpen (u := u) hn
  have he := iteratedDerivWithin_congr (n := 3) (r1fGar4_chartGEqual c n u) hV
  rw [iteratedDerivWithin_congr_right_of_isOpen (chartG c n u) 3 isOpen_Iio ho
    ⟨hV.1,hV⟩]
  rw [he]
  have h1 : EqOn (derivWithin (chartG0 c n u) (chartInterior n u)) (chartG1 c n u) (chartInterior n u) := by
    intro W hW
    exact (r1fGar4_chartGJets c n u hW).1.hasDerivWithinAt.derivWithin (ho.uniqueDiffOn W hW)
  have h2 : EqOn (derivWithin (chartG1 c n u) (chartInterior n u)) (chartG2 c n u) (chartInterior n u) := by
    intro W hW
    exact (r1fGar4_chartGJets c n u hW).2.1.hasDerivWithinAt.derivWithin (ho.uniqueDiffOn W hW)
  rw [iteratedDerivWithin_succ' (n := 2)]
  rw [iteratedDerivWithin_congr h1 hV]
  rw [iteratedDerivWithin_succ' (n := 1)]
  rw [iteratedDerivWithin_congr h2 hV,iteratedDerivWithin_one]
  exact (r1fGar4_chartGJets c n u hV).2.2.hasDerivWithinAt.derivWithin (ho.uniqueDiffOn V hV)

end CriticalCollapse.RiBoot
