module

public import CriticalCollapse.Proofs.Riasm275.MetricCartesianContinuous
public import CriticalCollapse.Proofs.Riasm275.MetricCentreJets

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272
open Asymptotics

/-- Paper L751,L807-L823: r/rho as an orbit-space function, with its
centre-normalized value at rho=0. -/
noncomputable def normalizedRadius (r : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if radialCoordinate q = 0 then 1 else r q / radialCoordinate q

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
vanishing four coordinate second derivatives gives vanishing full derivative
of the first derivative, in the frozen within-domain convention. -/
theorem second_derivative_zero {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (huu : partialU D (partialU D r) p = 0)
    (huv : partialU D (partialV D r) p = 0)
    (hvu : partialV D (partialU D r) p = 0)
    (hvv : partialV D (partialV D r) p = 0) :
    fderivWithin ℝ (fderivWithin ℝ r D) D p = 0 := by
  have hd := ((hr.fderivWithin hD (m := 1) (by norm_num)).differentiableOn one_ne_zero) p hp
  have he (e d : ℝ × ℝ) :
      fderivWithin ℝ (fun q => fderivWithin ℝ r D q e) D p d =
        fderivWithin ℝ (fderivWithin ℝ r D) D p d e := by
    rw [fderivWithin_clm_apply (hD p hp) hd (differentiableWithinAt_const (c := e))]
    simp
  change fderivWithin ℝ (fun q => fderivWithin ℝ r D q (1,0)) D p (1,0) = 0 at huu
  change fderivWithin ℝ (fun q => fderivWithin ℝ r D q (0,1)) D p (1,0) = 0 at huv
  change fderivWithin ℝ (fun q => fderivWithin ℝ r D q (1,0)) D p (0,1) = 0 at hvu
  change fderivWithin ℝ (fun q => fderivWithin ℝ r D q (0,1)) D p (0,1) = 0 at hvv
  rw [he] at huu huv hvu hvv
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  have h1 : ((u,v) : ℝ × ℝ) = u • (1,0)+v • (0,1) := by simp
  have h2 : ((x,y) : ℝ × ℝ) = x • (1,0)+y • (0,1) := by simp
  rw [h1,h2]
  simp only [map_add,map_smul,add_apply,smul_apply,huu,huv,hvu,hvv,
    zero_apply,smul_eq_mul,mul_zero,add_zero]

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
the normalized source radius has zero first derivative at the centre when
its full second radius jet vanishes. This is a general calculus helper. -/
theorem normalizedRadius_hasFDeriv_zero {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    {t : ℝ} (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D)
    (hr : ContDiffOn ℝ 2 r D)
    (hhalf : ∀ q ∈ D, q.1 ≤ q.2)
    (hproj : ∀ q ∈ D, centreProjection q ∈ D)
    (hzero : ∀ q ∈ D, r (centreProjection q) = 0)
    (hp : (t,t) ∈ D) (hu : partialU D r (t,t) = -1/2)
    (hv : partialV D r (t,t) = 1/2)
    (hsecond : fderivWithin ℝ (fderivWithin ℝ r D) D (t,t) = 0) :
    HasFDerivWithinAt (𝕜 := ℝ) (normalizedRadius r) 0 D (t,t) := by
  have hd : HasFDerivWithinAt (𝕜 := ℝ) (fderivWithin ℝ r D) 0 D (t,t) := by
    have H := ((hr.fderivWithin hD (m := 1) (by norm_num)).differentiableOn one_ne_zero)
      (t,t) hp
    simpa only [hsecond] using H.hasFDerivWithinAt
  rw [hasFDerivWithinAt_iff_isLittleO,isLittleO_iff] at hd ⊢
  simp only [zero_apply,sub_zero] at hd ⊢
  intro ε hε
  obtain ⟨δ,hδ,Hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hd hε)
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨δ,hδ,?_⟩
  intro q hq
  have hqD : q ∈ D := hq.2
  have hqδ : dist q (t,t) < δ := hq.1
  have hbase : normalizedRadius r (t,t) = 1 := by simp [normalizedRadius,radialCoordinate]
  rw [hbase]
  change ‖normalizedRadius r q-1‖ ≤ ε*‖q-(t,t)‖
  by_cases h0 : radialCoordinate q = 0
  · simpa only [normalizedRadius,h0,↓reduceIte,sub_self,norm_zero] using
      (mul_nonneg hε.le (norm_nonneg (q-(t,t))))
  have hoff : q.1 < q.2 := by
    have H := hhalf q hqD
    by_contra Hn
    have he : q.1 = q.2 := le_antisymm H (not_lt.mp Hn)
    simp [radialCoordinate,he] at h0
  let S := D ∩ Metric.closedBall (t,t) (dist q (t,t))
  have hqS : q ∈ S := ⟨hqD,by change dist q (t,t) ≤ dist q (t,t); exact le_rfl⟩
  have hprojS : centreProjection q ∈ S := ⟨hproj q hqD,centreProjection_dist_le q t⟩
  have hbound : ∀ z ∈ S,
      ‖fderivWithin ℝ r D z-fderivWithin ℝ r D (t,t)‖ ≤ ε*‖q-(t,t)‖ := by
    intro z hz
    have H := Hδ ⟨lt_of_le_of_lt hz.2 hqδ,hz.1⟩
    have hnorm : ‖z-(t,t)‖ ≤ ‖q-(t,t)‖ := by
      have Hz := hz.2
      change dist z (t,t) ≤ dist q (t,t) at Hz
      simpa only [dist_eq_norm] using Hz
    exact H.trans (mul_le_mul_of_nonneg_left hnorm hε.le)
  have Hb := radius_ratio_bound (hconv.inter (convex_closedBall _ _))
    (fun z hz => hz.1) (hr.differentiableOn (by norm_num)) hu hv hbound hqS hprojS
    (hzero q hqD) hoff
  simpa only [normalizedRadius,h0,↓reduceIte,Real.norm_eq_abs] using Hb

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): the orbit
map is bounded by three times Cartesian distance from a centre point. -/
theorem orbit_norm_sub_le (p : Fin 3 → ℝ) (t : ℝ) :
    ‖cartesianOrbitPoint p-(t,t)‖ ≤ 3*‖p-![t,0,0]‖ := by
  let N := ‖p-![t,0,0]‖
  have h0 : |p 0-t| ≤ N := by simpa [N,Real.norm_eq_abs] using norm_le_pi_norm (p-![t,0,0]) 0
  have h1 : |p 1| ≤ N := by simpa [N,Real.norm_eq_abs] using norm_le_pi_norm (p-![t,0,0]) 1
  have h2 : |p 2| ≤ N := by simpa [N,Real.norm_eq_abs] using norm_le_pi_norm (p-![t,0,0]) 2
  have hr : 0 ≤ cartesianRadius p := Real.sqrt_nonneg _
  have hrsq : cartesianRadius p^2 = p 1^2+p 2^2 := Real.sq_sqrt (by positivity)
  have hrbound : cartesianRadius p ≤ |p 1|+|p 2| := by
    nlinarith [sq_abs (p 1),sq_abs (p 2),mul_nonneg (abs_nonneg (p 1)) (abs_nonneg (p 2)),
      abs_nonneg (p 1),abs_nonneg (p 2)]
  change max |(p 0-cartesianRadius p)-t| |(p 0+cartesianRadius p)-t| ≤ 3*N
  apply max_le
  · have H := abs_sub (p 0-t) (cartesianRadius p)
    rw [abs_of_nonneg hr] at H
    have he : (p 0-cartesianRadius p)-t = (p 0-t)-cartesianRadius p := by ring
    rw [he]
    linarith
  · have H := abs_add_le (p 0-t) (cartesianRadius p)
    rw [abs_of_nonneg hr] at H
    have he : (p 0+cartesianRadius p)-t = (p 0-t)+cartesianRadius p := by ring
    rw [he]
    linarith

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): zero source
first derivative composes with the Lipschitz polar orbit map, even at its
nondifferentiable centre, using no off-domain regularity assumption. -/
theorem compose_orbit_zero {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hf : HasFDerivWithinAt (𝕜 := ℝ) f 0 D (t,t)) :
    HasFDerivWithinAt (𝕜 := ℝ) (fun p => f (cartesianOrbitPoint p)) 0 (cartesianDomain D) ![t,0,0] := by
  have haxis : cartesianOrbitPoint ![t,0,0] = (t,t) := by
    simp [cartesianOrbitPoint,cartesianRadius]
  have horbit : Tendsto cartesianOrbitPoint
      (𝓝[cartesianDomain D] ![t,0,0]) (𝓝[D] (t,t)) := by
    have H := (cartesianOrbitPoint_continuous.continuousWithinAt (x := ![t,0,0])).tendsto_nhdsWithin
      (show MapsTo cartesianOrbitPoint (cartesianDomain D) D from fun q hq => hq)
    rw [haxis] at H
    exact H
  have hbig : (fun p => cartesianOrbitPoint p-(t,t)) =O[𝓝[cartesianDomain D] ![t,0,0]]
      (fun p => p-![t,0,0]) :=
    isBigO_iff.mpr ⟨3,Filter.Eventually.of_forall (fun p => orbit_norm_sub_le p t)⟩
  have H := hf.isLittleO
  simp only [zero_apply,sub_zero] at H
  have Hc := (H.comp_tendsto horbit).trans_isBigO hbig
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  simpa only [Function.comp_def,zero_apply,sub_zero,haxis] using Hc

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): multiplying
an o(distance) coefficient by a bounded angular factor preserves zero
first derivative, even if the angular factor itself has no axis limit. -/
theorem zero_derivative_mul_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f g : E → ℝ} {x : E} {C : ℝ}
    (hf : HasFDerivWithinAt (𝕜 := ℝ) f 0 S x) (hfx : f x = 0)
    (hg : ∀ y ∈ S, |g y| ≤ C) :
    HasFDerivWithinAt (𝕜 := ℝ) (fun y => f y*g y) 0 S x := by
  have H := hf.isLittleO
  simp only [zero_apply,sub_zero,hfx] at H
  have hb : g =O[𝓝[S] x] (fun _ => (1 : ℝ)) := by
    apply isBigO_iff.mpr
    refine ⟨C,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa only [Real.norm_eq_abs,abs_one,mul_one] using hg y hy
  have HH := H.norm_right.mul_isBigO hb
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  simp only [zero_apply,sub_zero,hfx,zero_mul]
  exact isLittleO_norm_right.mp (by simpa only [mul_one] using HH)

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
the actual Cartesian metric has zero first derivative at the centre. The
removable angular singularity is handled by a bounded-factor argument;
no Cartesian regularity premise is added to the source hypotheses. -/
theorem cartesianMetric_first_zero {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) (X Y : Fin 3 → ℝ) :
    HasFDerivWithinAt (𝕜 := ℝ) (fun p => cartesianMetric Ω r p X Y) 0
      (cartesianDomain (regionK (c^2) K uIn)) ![t,0,0] := by
  let D := regionK (c^2) K uIn
  let E := cartesianDomain D
  let p0 : Fin 3 → ℝ := ![t,0,0]
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hdiag : {z : ℝ | (z,z) ∈ D} = Ico uIn 0 := by
    ext z
    exact ⟨fun hz => ⟨hz.1,hz.2.1⟩,
      fun hz => riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 hz⟩
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hz (z : ℝ) (hzd : (z,z) ∈ D) := (hcentre z hzd).1
  have hu := CentreExt.partialU_eq_neg_half_of_centre
    (hr1.differentiableOn one_ne_zero _ hp) hz hp
    (by rw [hdiag]; exact uniqueDiffOn_Ico uIn 0 t ht) (hcentre t hp).2.1
  obtain ⟨huu,huv,hvu,hvv⟩ := radius_second_region hΛ hc hc1 hK huIn hcut hs hcentre ht
  have hsecond := second_derivative_zero hs.2.1 hr2 hp huu huv hvu hvv
  have hRsource := normalizedRadius_hasFDeriv_zero hs.2.1 (convex_region (sq_nonneg c) hK.le)
    hr2 (fun q hq => hq.2.2.1)
    (fun q hq => centreProjection_mem_region (sq_nonneg c) hK hq)
    (fun q hq => (hcentre ((q.1+q.2)/2)
      (centreProjection_mem_region (sq_nonneg c) hK hq)).1) hp hu (hcentre t hp).2.1 hsecond
  have hRcart : HasFDerivWithinAt (𝕜 := ℝ) (cartesianRadiusRatio r) 0 E p0 := by
    convert compose_orbit_zero hRsource using 1
    funext p
    unfold normalizedRadius cartesianRadiusRatio
    have he : radialCoordinate (cartesianOrbitPoint p) = cartesianRadius p := by
      unfold radialCoordinate cartesianOrbitPoint
      ring
    rw [he]
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  obtain ⟨_,_,_,_,hΩ1,huΩ,hvΩ⟩ := hdata.2 (t,t) hp rfl
  have hΩfd : fderivWithin ℝ Ω D (t,t) = 0 := by
    rw [Calc.fderivWithin_eq_partials,huΩ,hvΩ]
    simp
  dsimp only [D] at hΩfd
  have hΩsource : HasFDerivWithinAt (𝕜 := ℝ) Ω 0 D (t,t) := by
    simpa only [hΩfd] using (hs.2.2.1.differentiableOn (by norm_num) _ hp).hasFDerivWithinAt
  have hA := compose_orbit_zero hΩsource
  have hB : HasFDerivWithinAt (𝕜 := ℝ) (fun p => cartesianRadiusRatio r p ^ 2) 0 E p0 := by
    simpa using hRcart.pow 2
  have hAB : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => Ω (cartesianOrbitPoint p)-cartesianRadiusRatio r p ^ 2) 0 E p0 := by
    simpa only [sub_zero] using hA.fun_sub hB
  have hAB0 : Ω (cartesianOrbitPoint p0)-cartesianRadiusRatio r p0 ^ 2 = 0 := by
    simp [p0,cartesianOrbitPoint,cartesianRadiusRatio,cartesianRadius,hΩ1]
  have hb (p : Fin 3 → ℝ) (_hp : p ∈ E) :
      |radialProjection p X*radialProjection p Y| ≤ (|X 1|+|X 2|)*(|Y 1|+|Y 2|) := by
    rw [abs_mul]
    exact mul_le_mul (radialProjection_bound p X) (radialProjection_bound p Y)
      (abs_nonneg _) (by positivity)
  have hRem := zero_derivative_mul_bounded hAB hAB0 hb
  have hMain := ((hA.neg.mul_const (X 0)).mul_const (Y 0)).add
    (hB.mul_const (X 1*Y 1+X 2*Y 2))
  have H := hMain.add hRem
  convert H using 1
  · funext p
    rw [cartesianMetric_split]
    simp only [Pi.add_apply,Pi.neg_apply]
    ring
  · simp

end CriticalCollapse.Riasm275.MetricBridge
