module

public import CriticalCollapse.Proofs.Riasm275.MetricAngularJet

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Paper L751: the differential of the polar orbit map evaluated on
a Cartesian vector, away from the axis. -/
noncomputable def cartesianOrbitDirection (p Z : Fin 3 → ℝ) : ℝ × ℝ :=
  (Z 0-radialProjection p Z,Z 0+radialProjection p Z)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the first
Cartesian derivative is the source differential on the orbit direction. -/
theorem orbitLift_fderiv_off {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {p : Fin 3 → ℝ} (hE : UniqueDiffWithinAt ℝ (cartesianDomain D) p)
    (hf : DifferentiableWithinAt ℝ f D (cartesianOrbitPoint p))
    (h0 : cartesianRadius p ≠ 0) (Z : Fin 3 → ℝ) :
    fderivWithin ℝ (fun q => f (cartesianOrbitPoint q)) (cartesianDomain D) p Z =
      fderivWithin ℝ f D (cartesianOrbitPoint p) (cartesianOrbitDirection p Z) := by
  have hρ := cartesianRadius_hasFDeriv h0
  have horbit := ((hasFDerivAt_apply 0 p).sub hρ).prodMk
    ((hasFDerivAt_apply 0 p).add hρ)
  have H := (hf.hasFDerivWithinAt.comp p horbit.hasFDerivWithinAt
    (show MapsTo cartesianOrbitPoint (cartesianDomain D) D from fun _ h => h)).fderivWithin hE
  change fderivWithin ℝ (f ∘ cartesianOrbitPoint) (cartesianDomain D) p Z = _
  rw [H,ContinuousLinearMap.comp_apply]
  congr 1

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the actual
second off-axis Cartesian derivative has a source Hessian term and the
radial connection term. All source derivatives are within-domain ones. -/
theorem orbitLift_second_off {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ (cartesianDomain D))
    (hf : ContDiffOn ℝ 2 f D) {p : Fin 3 → ℝ} (hp : p ∈ cartesianDomain D)
    (h0 : cartesianRadius p ≠ 0) (W Z : Fin 3 → ℝ) :
    fderivWithin ℝ (fun q => fderivWithin ℝ
      (fun z => f (cartesianOrbitPoint z)) (cartesianDomain D) q Z)
      (cartesianDomain D) p W =
      fderivWithin ℝ (fderivWithin ℝ f D) D (cartesianOrbitPoint p)
        (cartesianOrbitDirection p W) (cartesianOrbitDirection p Z)+
      (partialV D f (cartesianOrbitPoint p)-partialU D f (cartesianOrbitPoint p))/cartesianRadius p *
        (W 1*Z 1+W 2*Z 2-radialProjection p W*radialProjection p Z) := by
  have hρ := cartesianRadius_hasFDeriv h0
  have horbit := ((hasFDerivAt_apply 0 p).sub hρ).prodMk
    ((hasFDerivAt_apply 0 p).add hρ)
  have hdf := ((hf.fderivWithin hD (m := 1) (by norm_num)).differentiableOn one_ne_zero _ hp).hasFDerivWithinAt
  have hc := hdf.comp p horbit.hasFDerivWithinAt
    (show MapsTo cartesianOrbitPoint (cartesianDomain D) D from fun _ h => h)
  have hn := radialProjection_hasFDeriv h0 Z
  have hd := (hn.const_sub (Z 0)).prodMk (hn.const_add (Z 0))
  have H := (hc.clm_apply hd.hasFDerivWithinAt).fderivWithin (hE _ hp)
  simp only [Function.comp_def] at H
  have he : (fun q => fderivWithin ℝ
      (fun z => f (cartesianOrbitPoint z)) (cartesianDomain D) q Z) =ᶠ[𝓝[cartesianDomain D] p]
      (fun q => fderivWithin ℝ f D (cartesianOrbitPoint q) (cartesianOrbitDirection q Z)) := by
    have hρc : Continuous cartesianRadius := by unfold cartesianRadius; fun_prop
    have hn0 : ∀ᶠ q in 𝓝[cartesianDomain D] p, cartesianRadius q ≠ 0 :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun hρc continuous_const).mem_nhds h0)
    filter_upwards [self_mem_nhdsWithin,hn0] with q hq hq0
    exact orbitLift_fderiv_off (hE _ hq) (hf.differentiableOn (by norm_num) _ hq) hq0 Z
  rw [he.fderivWithin_eq (orbitLift_fderiv_off (hE _ hp)
    (hf.differentiableOn (by norm_num) _ hp) h0 Z)]
  change fderivWithin ℝ
    (fun q => fderivWithin ℝ f D (cartesianOrbitPoint q)
      (Z 0-radialProjection q Z,Z 0+radialProjection q Z)) (cartesianDomain D) p W = _
  rw [H]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.flip_apply,sub_apply,neg_apply,
    ContinuousLinearMap.proj_apply]
  have hdir : ((W 0-cartesianRadialCovector p W,W 0+cartesianRadialCovector p W) : ℝ × ℝ) =
      cartesianOrbitDirection p W := by
    simp [cartesianOrbitDirection,cartesianRadialCovector,radialProjection]
  rw [hdir]
  simp [cartesianOrbitDirection,Calc.fderivWithin_eq_partials,
    cartesianRadialCovector,radialProjection,div_eq_mul_inv]
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): every
Cartesian coordinate radial unit component has absolute value at most one. -/
theorem radialProjection_basis_bound (p : Fin 3 → ℝ) (l : Fin 3) :
    |radialProjection p (Pi.single l 1)| ≤ 1 := by
  have H := radialProjection_bound p (Pi.single l 1)
  fin_cases l
  · simp [radialProjection]
  · simpa using H
  · simpa using H

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the orbit
direction of a Cartesian coordinate vector has norm at most two. -/
theorem cartesianOrbitDirection_basis_bound (p : Fin 3 → ℝ) (l : Fin 3) :
    ‖cartesianOrbitDirection p (Pi.single l 1)‖ ≤ 2 := by
  have H := radialProjection_basis_bound p l
  have h0 : |(Pi.single l 1 : Fin 3 → ℝ) 0| ≤ 1 := by fin_cases l <;> simp
  change max |(Pi.single l 1 : Fin 3 → ℝ) 0-radialProjection p (Pi.single l 1)|
    |(Pi.single l 1 : Fin 3 → ℝ) 0+radialProjection p (Pi.single l 1)| ≤ 2
  exact max_le ((abs_sub _ _).trans (by linarith)) ((abs_add_le _ _).trans (by linarith))

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the norm of
each off-axis second lifted partial is bounded by the source Hessian and
the source first differential divided by the radius. -/
theorem orbitLift_second_bound {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ (cartesianDomain D))
    (hf : ContDiffOn ℝ 2 f D) {p : Fin 3 → ℝ} (hp : p ∈ cartesianDomain D)
    (h0 : cartesianRadius p ≠ 0) (k l : Fin 3) :
    |fderivWithin ℝ (fun q => fderivWithin ℝ
      (fun z => f (cartesianOrbitPoint z)) (cartesianDomain D) q (Pi.single l 1))
      (cartesianDomain D) p (Pi.single k 1)| ≤
      4*‖fderivWithin ℝ (fderivWithin ℝ f D) D (cartesianOrbitPoint p)‖+
        2*‖fderivWithin ℝ f D (cartesianOrbitPoint p)‖/cartesianRadius p := by
  rw [orbitLift_second_off hD hE hf hp h0]
  let H := fderivWithin ℝ (fderivWithin ℝ f D) D (cartesianOrbitPoint p)
  let F := fderivWithin ℝ f D (cartesianOrbitPoint p)
  let W : Fin 3 → ℝ := Pi.single k 1
  let Z : Fin 3 → ℝ := Pi.single l 1
  have hH : |H (cartesianOrbitDirection p W) (cartesianOrbitDirection p Z)| ≤ 4*‖H‖ := by
    calc
      _ ≤ ‖H (cartesianOrbitDirection p W)‖*‖cartesianOrbitDirection p Z‖ :=
        (H (cartesianOrbitDirection p W)).le_opNorm _
      _ ≤ (‖H‖*‖cartesianOrbitDirection p W‖)*‖cartesianOrbitDirection p Z‖ := by
        gcongr; exact H.le_opNorm _
      _ ≤ (‖H‖*2)*2 := by gcongr <;> exact cartesianOrbitDirection_basis_bound p _
      _ = _ := by ring
  have hF : |partialV D f (cartesianOrbitPoint p)-partialU D f (cartesianOrbitPoint p)| ≤ ‖F‖ := by
    have Hf := F.le_opNorm ((-1,1) : ℝ × ℝ)
    simpa [F,Calc.fderivWithin_eq_partials,Real.norm_eq_abs,sub_eq_add_neg,add_comm] using Hf
  have hd : |W 1*Z 1+W 2*Z 2| ≤ 1 := by
    dsimp only [W,Z]
    fin_cases k <;> fin_cases l <;> simp
  have hn : |radialProjection p W*radialProjection p Z| ≤ 1 := by
    rw [abs_mul]
    have H := mul_le_mul (radialProjection_basis_bound p k) (radialProjection_basis_bound p l)
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    simpa [W,Z] using H
  have ha : |W 1*Z 1+W 2*Z 2-radialProjection p W*radialProjection p Z| ≤ 2 :=
    (abs_sub _ _).trans (by linarith)
  have hρ : 0 < cartesianRadius p := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
  calc
    _ ≤ |H (cartesianOrbitDirection p W) (cartesianOrbitDirection p Z)|+
      |(partialV D f (cartesianOrbitPoint p)-partialU D f (cartesianOrbitPoint p))/cartesianRadius p *
        (W 1*Z 1+W 2*Z 2-radialProjection p W*radialProjection p Z)| := abs_add_le _ _
    _ ≤ 4*‖H‖+(‖F‖/cartesianRadius p)*2 := by
      apply add_le_add hH
      rw [abs_mul,abs_div,abs_of_pos hρ]
      exact mul_le_mul ((div_le_div_iff_of_pos_right hρ).mpr hF) ha (abs_nonneg _) (by positivity)
    _ = _ := by dsimp only [H,F]; ring

end CriticalCollapse.Riasm275.MetricBridge
