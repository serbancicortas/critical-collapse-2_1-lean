module

public import CriticalCollapse.Proofs.RiBoot.GarfFourth

@[expose] public section

namespace CriticalCollapse.RiBoot

open Set GarfExact Filter Topology

/--: the square root of the explicit radius. -/
noncomputable def sqrtRadius (p : ℝ × ℝ) : ℝ := Real.sqrt (radius p)

/--: the quantity whose third outgoing derivative
is Y_G; the first scalar derivative is the frozen within-domain derivative. -/
noncomputable def garfG (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  sqrtRadius p * partialV D0 (phi c) p

/--: the actual third within-domain derivative. -/
noncomputable def garfY (c : ℝ) : ℝ × ℝ → ℝ :=
  partialV D0 (partialV D0 (partialV D0 (garfG c)))

/--, product rule, first derivative. -/
noncomputable def garfG1 (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  sqrtRadius p*phiVV c p + (1/4)*(phiV c p/sqrtRadius p)

/--, product rule, second derivative. -/
noncomputable def garfG2 (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  sqrtRadius p*phiVVV c p + (1/2)*(phiVV c p/sqrtRadius p) -
    (1/16)*(phiV c p/(sqrtRadius p)^3)

/--, product rule, third derivative. -/
noncomputable def garfG3 (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  sqrtRadius p*phiVVVV c p + 3*phiVVV c p/(4*sqrtRadius p) -
    3*phiVV c p/(16*(sqrtRadius p)^3) + 3*phiV c p/(64*(sqrtRadius p)^5)

/-- Graph node R1F-GAR4: local identities off
Gamma can be differentiated in the full frozen domain D0. -/
theorem r1fGar4_partialVLocal {f g : ℝ × ℝ → ℝ}
    (he : ∀ q ∈ D0, q.1 < q.2 → f q = g q)
    {p : ℝ × ℝ} (hp : p ∈ D0) (hstrict : p.1 < p.2) :
    partialV D0 f p = partialV D0 g p := by
  have hev : f =ᶠ[𝓝[D0] p] g := by
    have ho : {q : ℝ × ℝ | q.1 < q.2} ∈ 𝓝 p :=
      (isOpen_lt continuous_fst continuous_snd).mem_nhds hstrict
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ho] with q hq hlt
    exact he q hq hlt
  unfold partialV
  rw [hev.fderivWithin_eq_of_mem hp]

/-- Graph node R1F-GAR4: square-root
radius derivative certificate off the centre. -/
theorem r1fGar4_sqrtRadiusJet {p : ℝ × ℝ} (hp : p ∈ D0) (hstrict : p.1 < p.2) :
    Jet sqrtRadius (-(1/(4*sqrtRadius p))) (1/(4*sqrtRadius p)) p := by
  have hr : 0 < radius p := (garfExact_radius_sign hp).2.1.mpr hstrict
  have h := (garfExact_radius_jet p).sqrt hr.ne'
  have hs : Real.sqrt (radius p) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have h1 : -(1/(4*Real.sqrt (radius p))) = -(1/2)/(2*Real.sqrt (radius p)) := by
    field_simp [hs]
    norm_num
  have h2 : 1/(4*Real.sqrt (radius p)) = (1/2)/(2*Real.sqrt (radius p)) := by
    field_simp [hs]
    norm_num
  change Jet (fun q => Real.sqrt (radius q)) _ _ p
  rw [show sqrtRadius p = Real.sqrt (radius p) from rfl,h1,h2]
  exact h

/-- Graph node R1F-GAR4: the first
product-rule derivative of sqrt(r_G) phi_G,v. -/
theorem r1fGar4_gFirst (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) (hstrict : p.1 < p.2) :
    partialV D0 (garfG c) p = garfG1 c p := by
  have he : EqOn (garfG c) (fun q => sqrtRadius q*phiV c q) D0 := by
    intro q hq
    simp only [garfG,((garfExact_phi_jet c hq).partials hq).2]
  rw [DoubleNull.partialV_congr he hp]
  have h := (((r1fGar4_sqrtRadiusJet hp hstrict).mul
    (garfExact_phiV_jet c hp)).partials hp).2
  convert h using 1
  dsimp [garfG1]
  ring

/-- Graph node R1F-GAR4: the second
product-rule derivative off Gamma. -/
theorem r1fGar4_gSecond (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) (hstrict : p.1 < p.2) :
    partialV D0 (garfG1 c) p = garfG2 c p := by
  have hs := r1fGar4_sqrtRadiusJet hp hstrict
  have hsn : sqrtRadius p ≠ 0 := (Real.sqrt_pos.2
    ((garfExact_radius_sign hp).2.1.mpr hstrict)).ne'
  have h := (((hs.mul (garfExact_phiVV_jet c hp)).add
    (((garfExact_phiV_jet c hp).div hs hsn).scale (1/4))).partials hp).2
  convert h using 1
  · rfl
  · dsimp only [garfG2]
    field_simp [hsn]
    ring

/-- Graph node R1F-GAR4: the third
product-rule derivative off Gamma. -/
theorem r1fGar4_gThird (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) (hstrict : p.1 < p.2) :
    partialV D0 (garfG2 c) p = garfG3 c p := by
  have hs := r1fGar4_sqrtRadiusJet hp hstrict
  have hsn : sqrtRadius p ≠ 0 := (Real.sqrt_pos.2
    ((garfExact_radius_sign hp).2.1.mpr hstrict)).ne'
  have h := ((((hs.mul (r1fGar4_fourthJet c hp)).add
    (((garfExact_phiVV_jet c hp).div hs hsn).scale (1/2))).sub
    (((garfExact_phiV_jet c hp).div (hs.pow 3) (pow_ne_zero _ hsn)).scale (1/16))).partials hp).2
  convert h using 1
  · rfl
  · dsimp only [garfG3]
    field_simp [hsn]
    ring

/-- Graph node R1F-GAR4: the exact third
within-domain derivative equals its explicit product-rule expression. -/
theorem r1fGar4_yProduct (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) (hstrict : p.1 < p.2) :
    garfY c p = garfG3 c p := by
  have he1 := fun q hq ht => r1fGar4_gFirst c (p := q) hq ht
  have he2 : ∀ q ∈ D0, q.1 < q.2 →
      partialV D0 (partialV D0 (garfG c)) q = garfG2 c q := by
    intro q hq ht
    rw [r1fGar4_partialVLocal he1 hq ht]
    exact r1fGar4_gSecond c hq ht
  unfold garfY
  rw [r1fGar4_partialVLocal he2 hp hstrict]
  exact r1fGar4_gThird c hp hstrict

/--: normalized radius sqrt((1-y²)/2). -/
noncomputable def profileRadius (y : ℝ) : ℝ := Real.sqrt ((1-y^2)/2)

/--: the closed normalized Y_G profile.
This is the source expression with its denominator written as
64*(sqrt((1-y²)/2))^5*(1+y). -/
noncomputable def yProfile (c y : ℝ) : ℝ :=
  -3*c*(5*y^6-11*y^5-11*y^4+13*y^3+13*y^2-5*y-5)/
    (64*(profileRadius y)^5*(1+y))

/-- Graph node R1F-GAR4: exact radius scaling
in the square-root coordinate ratio y=b/a. -/
theorem r1fGar4_radiusProfile {p : ℝ × ℝ} (hp : p ∈ D0) :
    sqrtRadius p = a p*profileRadius (b p/a p) := by
  obtain ⟨ha,-,-,-⟩ := garfExact_roots hp
  have he : radius p = (a p)^2*((1-(b p/a p)^2)/2) := by
    rw [garfExact_radius_ab hp]
    field_simp
  rw [sqrtRadius,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
  rfl

/-- Graph node R1F-GAR4: the full closed
formula for the actual normalized third derivative, off Gamma. -/
theorem r1fGar4_yClosed (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) (ht : p.1 < p.2) :
    garfY c p*|p.2|^((7:ℝ)/2) = yProfile c (b p/a p) := by
  obtain ⟨ha,hb,hA,hB⟩ := garfExact_roots hp
  let y := b p/a p
  let R := profileRadius y
  have hy : 0 < y := div_pos hb ha
  have hy1 : y < 1 := by
    apply (div_lt_one ha).2
    nlinarith
  have hR : 0 < R := by
    apply Real.sqrt_pos.2
    dsimp [y] at hy hy1 ⊢
    nlinarith [sq_nonneg (b p/a p)]
  have hR2 : R^2 = (1-y^2)/2 := Real.sq_sqrt (by nlinarith [sq_nonneg y])
  have hS : sqrtRadius p = a p*R := r1fGar4_radiusProfile hp
  have hby : b p = a p*y := by dsimp [y]; field_simp
  have hw : |p.2|^((7:ℝ)/2) = (b p)^7 := by
    rw [abs_of_neg hp.2,Real.rpow_div_two_eq_sqrt _ (neg_nonneg.2 hp.2.le)]
    exact Real.rpow_natCast _ 7
  rw [r1fGar4_yProduct c hp ht,hw]
  change garfG3 c p*(b p)^7 = yProfile c y
  dsimp only [garfG3,phiVVVV,phiVVV,phiVV,phiV,yProfile]
  rw [hS,hby]
  change _ = -3*c*(5*y^6-11*y^5-11*y^4+13*y^3+13*y^2-5*y-5)/(64*R^5*(1+y))
  have hsum : 1+y ≠ 0 := by positivity
  have hasum : a p+a p*y ≠ 0 := by positivity
  field_simp [ha.ne',hR.ne',hsum,hasum]
  ring_nf
  simp only [show R^6 = (R^2)^3 by ring,show R^4 = (R^2)^2 by ring,hR2]
  ring

/-- Graph node R1F-GAR4: the
closed normalized profile has the stated exact value at y=0. -/
theorem r1fGar4_profileZero (c : ℝ) : yProfile c 0 = 15*Real.sqrt 2*c/16 := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [yProfile,profileRadius,zero_pow (by norm_num : 6 ≠ 0),
    zero_pow (by norm_num : 5 ≠ 0),zero_pow (by norm_num : 4 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0),zero_pow (by norm_num : 2 ≠ 0)]
  norm_num only
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one]
  field_simp [hs]
  rw [show (Real.sqrt 2)^4 = ((Real.sqrt 2)^2)^2 by ring,hs2]
  ring

/-- Graph node R1F-GAR4: the
normalized closed form is continuous at its limiting coordinate ratio. -/
theorem r1fGar4_profileContinuous (c : ℝ) : ContinuousAt (yProfile c) 0 := by
  unfold yProfile
  apply ContinuousAt.div
  · fun_prop
  · unfold profileRadius
    fun_prop
  · norm_num [profileRadius]

/-- Graph node R1F-GAR4: the exact
limit along every off-centre Garfinkle curve with y tending to zero. -/
theorem r1fGar4_yLimit {ι : Type*} {l : Filter ι} (c : ℝ) (p : ι → ℝ × ℝ)
    (hp : ∀ᶠ t in l, p t ∈ D0 ∧ (p t).1 < (p t).2)
    (hy : Tendsto (fun t => b (p t)/a (p t)) l (𝓝 0)) :
    Tendsto (fun t => garfY c (p t)*|(p t).2|^((7:ℝ)/2)) l
      (𝓝 (15*Real.sqrt 2*c/16)) := by
  have he : (fun t => garfY c (p t)*|(p t).2|^((7:ℝ)/2)) =ᶠ[l]
      (fun t => yProfile c (b (p t)/a (p t))) := by
    filter_upwards [hp] with t ht
    exact r1fGar4_yClosed c ht.1 ht.2
  rw [← r1fGar4_profileZero c]
  exact ((r1fGar4_profileContinuous c).tendsto.comp hy).congr' he.symm

/--: matching curve, parametrized by
U=|u|>0. The coefficient is K=4^z |Lambda|^(1/c²) in the paper. -/
noncomputable def garfMatchingCurve (c K U : ℝ) : ℝ × ℝ :=
  (-U,-K*U^(c^2+2))

/-- Graph node R1F-GAR4: the ratio
b/a tends to zero along the paper's matching curve. -/
theorem r1fGar4_matchingRatio (c K : ℝ) (hK : 0 < K) :
    Tendsto (fun U => b (garfMatchingCurve c K U)/a (garfMatchingCurve c K U))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hexp : 0 < c^2+1 := by positivity
  have ht : Tendsto (fun U : ℝ => K*U^(c^2+1)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hexp))
  have hr := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have he : (fun U => b (garfMatchingCurve c K U)/a (garfMatchingCurve c K U)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun U => Real.sqrt (K*U^(c^2+1))) := by
    filter_upwards [self_mem_nhdsWithin] with U hU
    have hUp : 0 < U := hU
    have hpow : U^(c^2+2) = U^(c^2+1)*U := by
      convert Real.rpow_add_one hUp.ne' (c^2+1) using 1
      congr 1
      ring
    dsimp [a,b,garfMatchingCurve]
    simp only [neg_neg,neg_mul]
    rw [hpow,← mul_assoc,Real.sqrt_mul (by positivity)]
    exact mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hUp).ne'
  simpa using hr.congr' he.symm

/-- Graph node R1F-GAR4: the matching
curve is inside the off-centre Garfinkle domain for sufficiently small U>0. -/
theorem r1fGar4_matchingDomain (c K : ℝ) (hK : 0 < K) :
    ∀ᶠ U in 𝓝[>] (0:ℝ), garfMatchingCurve c K U ∈ D0 ∧
      (garfMatchingCurve c K U).1 < (garfMatchingCurve c K U).2 := by
  have hexp : 0 < c^2+1 := by positivity
  have ht : Tendsto (fun U : ℝ => K*U^(c^2+1)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hexp))
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with U hU hlt
  have hUp : 0 < U := hU
  have hpow : U^(c^2+2) = U^(c^2+1)*U := by
    convert Real.rpow_add_one hUp.ne' (c^2+1) using 1
    congr 1
    ring
  have hstrict : -U < -K*U^(c^2+2) := by
    rw [hpow]
    nlinarith [mul_lt_mul_of_pos_right hlt hUp]
  have hv : -K*U^(c^2+2) < 0 := by
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hK) (Real.rpow_pos_of_pos hUp _)
  exact ⟨⟨hstrict.le,hv⟩,hstrict⟩

/-- Graph node R1F-GAR4: the requested
Y_G limit on the matching curve C, with no additional asymptotic premise. -/
theorem r1fGar4_matchingYLimit (c K : ℝ) (hK : 0 < K) :
    Tendsto (fun U => garfY c (garfMatchingCurve c K U)*
      |(garfMatchingCurve c K U).2|^((7:ℝ)/2))
      (𝓝[>] (0:ℝ)) (𝓝 (15*Real.sqrt 2*c/16)) :=
  r1fGar4_yLimit c _ (r1fGar4_matchingDomain c K hK) (r1fGar4_matchingRatio c K hK)

end CriticalCollapse.RiBoot
