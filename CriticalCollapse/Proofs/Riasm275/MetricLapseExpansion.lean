module

public import CriticalCollapse.Proofs.Riasm275.MetricRadialQuadratic
public import CriticalCollapse.Proofs.Riasm275.MetricCentreJets

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Paper L751: differential of rho=(v-u)/2 in the two null coordinates. -/
noncomputable def radialCovector : (ℝ × ℝ) →L[ℝ] ℝ :=
  (1/2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ-ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): rho has its
constant coordinate differential, on the whole ambient plane. -/
theorem radialCoordinate_hasFDeriv (q : ℝ × ℝ) :
    HasFDerivAt radialCoordinate radialCovector q := by
  have he : radialCoordinate = radialCovector := by
    funext p
    simp [radialCoordinate,radialCovector]
    ring
  rw [he]
  exact radialCovector.hasFDerivAt

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): coordinate
addition for within-domain differentials. -/
theorem coordinatePartial_add {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D q)
    (hf : DifferentiableWithinAt ℝ f D q) (hg : DifferentiableWithinAt ℝ g D q)
    (i : Fin 3) : coordinatePartial D i (fun p => f p+g p) q =
      coordinatePartial D i f q+coordinatePartial D i g q := by
  fin_cases i <;> simp [coordinatePartial,partialU,partialV,fderivWithin_fun_add hD hf hg]

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): coordinate
subtraction for within-domain differentials. -/
theorem coordinatePartial_sub {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D q)
    (hf : DifferentiableWithinAt ℝ f D q) (hg : DifferentiableWithinAt ℝ g D q)
    (i : Fin 3) : coordinatePartial D i (fun p => f p-g p) q =
      coordinatePartial D i f q-coordinatePartial D i g q := by
  fin_cases i <;> simp [coordinatePartial,partialU,partialV,fderivWithin_fun_sub hD hf hg]

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): null
coordinate derivatives of the radial coordinate. -/
theorem coordinatePartial_radial {D : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D q) (i : Fin 3) :
    coordinatePartial D i radialCoordinate q =
      if i = 0 then -1/2 else if i = 1 then 1/2 else 0 := by
  have H := (radialCoordinate_hasFDeriv q).hasFDerivWithinAt.fderivWithin hD
  fin_cases i <;> norm_num [coordinatePartial,partialU,partialV,H,radialCovector]

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): first
within-domain derivatives of the lapse's quadratic radial model. -/
theorem coordinatePartial_quadratic {D : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D q) (a : ℝ) (i : Fin 3) :
    coordinatePartial D i (fun p => 1+a*radialCoordinate p^2) q =
      2*a*radialCoordinate q*coordinatePartial D i radialCoordinate q := by
  have hd := (radialCoordinate_hasFDeriv q).differentiableAt.differentiableWithinAt (s := D)
  have hp : DifferentiableWithinAt ℝ (fun p => radialCoordinate p^2) D q := hd.pow 2
  rw [coordinatePartial_add (f := fun _ => (1 : ℝ)) hD (differentiableWithinAt_const (1 : ℝ))
    (hp.const_mul a) i,coordinatePartial_const,
    coordinatePartial_const_mul hD hp i a]
  have H := coordinatePartial_mul hD hd hd i
  simp only [← pow_two] at H
  rw [H]
  ring

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L817-L820):
subtracting the quadratic radial model gives the expected first derivatives
of the lapse residual on the source domain. -/
theorem lapse_residual_partials {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : ContDiffOn ℝ 2 Ω D) (a : ℝ) :
    EqOn (partialU D (fun q => Ω q-(1+a*radialCoordinate q^2)))
      (fun q => partialU D Ω q+a*radialCoordinate q) D ∧
    EqOn (partialV D (fun q => Ω q-(1+a*radialCoordinate q^2)))
      (fun q => partialV D Ω q-a*radialCoordinate q) D := by
  have hm : ContDiff ℝ 2 (fun q => 1+a*radialCoordinate q^2) := by
    unfold radialCoordinate
    fun_prop
  constructor
  · intro q hq
    have H := coordinatePartial_sub (hD q hq)
      (hΩ.differentiableOn (by norm_num) q hq) ((hm.differentiable (by norm_num)) q).differentiableWithinAt 0
    rw [coordinatePartial_quadratic (hD q hq),coordinatePartial_radial (hD q hq)] at H
    simp [coordinatePartial] at H
    linarith
  · intro q hq
    have H := coordinatePartial_sub (hD q hq)
      (hΩ.differentiableOn (by norm_num) q hq) ((hm.differentiable (by norm_num)) q).differentiableWithinAt 1
    rw [coordinatePartial_quadratic (hD q hq),coordinatePartial_radial (hD q hq)] at H
    simp [coordinatePartial] at H
    linarith

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L817-L820):
matching lapse second jets make the quadratic radial residual have zero
full within-domain second derivative. This is a jet-calculus helper. -/
theorem lapse_residual_second_zero {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : ContDiffOn ℝ 2 Ω D) {a t : ℝ} (hp : (t,t) ∈ D)
    (h11 : partialU D (partialU D Ω) (t,t) = a/2)
    (h12 : partialU D (partialV D Ω) (t,t) = -a/2)
    (h21 : partialV D (partialU D Ω) (t,t) = -a/2)
    (h22 : partialV D (partialV D Ω) (t,t) = a/2) :
    fderivWithin ℝ (fderivWithin ℝ (fun q => Ω q-(1+a*radialCoordinate q^2)) D) D (t,t) = 0 := by
  have hm : ContDiff ℝ 2 (fun q => 1+a*radialCoordinate q^2) := by
    unfold radialCoordinate
    fun_prop
  have hF : ContDiffOn ℝ 2 (fun q => Ω q-(1+a*radialCoordinate q^2)) D := hΩ.sub hm.contDiffOn
  obtain ⟨hU,hV⟩ := lapse_residual_partials hD hΩ a
  have hud := (Calc.contDiffOn_partialU (n := 1) hD hΩ).differentiableOn one_ne_zero
  have hvd := (Calc.contDiffOn_partialV (n := 1) hD hΩ).differentiableOn one_ne_zero
  have hρd := (radialCoordinate_hasFDeriv (t,t)).differentiableAt.differentiableWithinAt (s := D)
  have hAU (i : Fin 3) : coordinatePartial D i (fun q => partialU D Ω q+a*radialCoordinate q) (t,t) =
      coordinatePartial D i (partialU D Ω) (t,t)+a*coordinatePartial D i radialCoordinate (t,t) := by
    rw [coordinatePartial_add (hD _ hp) (hud _ hp) (hρd.const_mul a) i,
      coordinatePartial_const_mul (hD _ hp) hρd i a]
  have hAV (i : Fin 3) : coordinatePartial D i (fun q => partialV D Ω q-a*radialCoordinate q) (t,t) =
      coordinatePartial D i (partialV D Ω) (t,t)-a*coordinatePartial D i radialCoordinate (t,t) := by
    rw [coordinatePartial_sub (hD _ hp) (hvd _ hp) (hρd.const_mul a) i,
      coordinatePartial_const_mul (hD _ hp) hρd i a]
  apply second_derivative_zero hD hF hp
  · rw [Calc.partialU_congr hU hp]
    have H := hAU 0
    rw [coordinatePartial_radial (hD _ hp)] at H
    simp [coordinatePartial] at H
    rw [h11] at H
    linarith
  · rw [Calc.partialU_congr hV hp]
    have H := hAV 0
    rw [coordinatePartial_radial (hD _ hp)] at H
    simp [coordinatePartial] at H
    rw [h12] at H
    linarith
  · rw [Calc.partialV_congr hU hp]
    have H := hAU 1
    rw [coordinatePartial_radial (hD _ hp)] at H
    simp [coordinatePartial] at H
    rw [h21] at H
    linarith
  · rw [Calc.partialV_congr hV hp]
    have H := hAV 1
    rw [coordinatePartial_radial (hD _ hp)] at H
    simp [coordinatePartial] at H
    rw [h22] at H
    linarith

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L763-L769):
the actual source lapse has its joint quadratic radial expansion at every
centre point, with coefficient 2 phi_u phi_v-Lambda. -/
theorem lapse_quadratic_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    let D := regionK (c^2) K uIn
    Tendsto (fun q => (Ω q-1)/radialCoordinate q^2)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t))
      (𝓝 (2*partialU D φ (t,t)*partialV D φ (t,t)-Λ)) := by
  let D := regionK (c^2) K uIn
  let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
  let F := fun q => Ω q-(1+a*radialCoordinate q^2)
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hm : ContDiff ℝ 2 (fun q => 1+a*radialCoordinate q^2) := by
    unfold radialCoordinate
    fun_prop
  have hF : ContDiffOn ℝ 2 F D := hs.2.2.1.sub hm.contDiffOn
  obtain ⟨hU,hV⟩ := lapse_residual_partials hs.2.1 hs.2.2.1 a
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hf0 (q : ℝ × ℝ) (hq : q ∈ D) : F (centreProjection q) = 0 := by
    have hpj := centreProjection_mem_region (sq_nonneg c) hK hq
    have hΩ1 := (hcentre ((q.1+q.2)/2) hpj).2.2.1
    simp [F,centreProjection,radialCoordinate,hΩ1]
  have hdf0 (q : ℝ × ℝ) (hq : q ∈ D) : fderivWithin ℝ F D (centreProjection q) = 0 := by
    have hpj := centreProjection_mem_region (sq_nonneg c) hK hq
    obtain ⟨_,_,_,_,_,hu,hv⟩ := hdata.2 (centreProjection q) hpj rfl
    change fderivWithin ℝ (fun q => Ω q-(1+a*radialCoordinate q^2)) D (centreProjection q) = 0
    rw [Calc.fderivWithin_eq_partials,hU hpj,hV hpj]
    dsimp only
    rw [hu,hv]
    simp [centreProjection,radialCoordinate]
  obtain ⟨h11,h12,h22⟩ := lapse_second_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
  have h21 := Calc.partialV_partialU_comm hs.2.1
    (region_subset_closure_interior (sq_nonneg c) hK huIn hP1) hs.2.2.1 hp
  have hsecond : fderivWithin ℝ (fderivWithin ℝ F D) D (t,t) = 0 := by
    apply lapse_residual_second_zero hs.2.1 hs.2.2.1 hp
    · dsimp [a,D]; linarith
    · dsimp [a,D]; linarith
    · rw [h21]; dsimp [a,D]; linarith
    · dsimp [a,D]; linarith
  have H := radial_quadratic_tendsto_zero hs.2.1 (convex_region (sq_nonneg c) hK.le) hF
    (fun q hq => centreProjection_mem_region (sq_nonneg c) hK hq) hf0 hdf0 hp hsecond
  have Ha : Tendsto (fun q => F q/radialCoordinate q^2+a)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 a) := by
    simpa only [zero_add] using H.add_const a
  change Tendsto (fun q => (Ω q-1)/radialCoordinate q^2)
    (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 a)
  apply Ha.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hρ : radialCoordinate q ≠ 0 := by unfold radialCoordinate; linarith [hq.2]
  dsimp [F]
  field_simp
  ring

end CriticalCollapse.Riasm275.MetricBridge
