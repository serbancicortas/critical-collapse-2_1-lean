module

public import CriticalCollapse.Proofs.SideS2.Continuity
public import CriticalCollapse.Proofs.SideS2.SharpBounds

/-! # GT-CT-S3a: one derivative from continuous sideways data
Source: L.228–244. Derivatives are taken within the closed domain.
-/

@[expose] public section
namespace CriticalCollapse.SideS2

open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK CriticalCollapse.SideS

/-- The full first differential assembled from the two source formulas, L.235 and L.240. -/
noncomputable def sideDifferential (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (sideSR g p) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (sideST g p)

/-- GT-CT-S3a (L.228–231): evaluation of the full sideways differential. -/
@[simp] lemma sideDifferential_apply (g : ℝ × ℝ → ℝ) (p z : ℝ × ℝ) :
    sideDifferential g p z = z.1 * sideSR g p + z.2 * sideST g p := by
  simp [sideDifferential, smul_eq_mul]

/-- GT-CT-S3a (L.244): the two continuous partial derivatives give
the full differential at every positive-radius point. -/
theorem hasFDerivAt_sideS_global {g : ℝ × ℝ → ℝ} {M : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) {p : ℝ × ℝ} (hp : 0 < p.1) :
    HasFDerivAt (sideS g) (sideDifferential g p) p := by
  have he : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.1 :=
    continuousAt_fst.eventually (Ioi_mem_nhds hp)
  have hu : ∀ᶠ q : ℝ × ℝ in 𝓝 p, HasFDerivAt (fun r => sideS g (r, q.2))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (sideSR g q)) q.1 := by
    filter_upwards [he] with q hq
    exact (hasDerivAt_sideS_radial_global hg hgM hq q.2).hasFDerivAt
  have hv : ∀ᶠ q : ℝ × ℝ in 𝓝 p, HasFDerivAt (fun t => sideS g (q.1, t))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (sideST g q)) q.2 := by
    filter_upwards [he] with q hq
    exact (hasDerivAt_sideS_time_global hg hgM hq.le q.2).hasFDerivAt
  have hcu : ContinuousAt (fun q => (1 : ℝ →L[ℝ] ℝ).smulRight (sideSR g q)) p := by
    rw [continuousAt_clm_apply]
    intro z
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul] using
      (continuousAt_sideSR_global hg hgM hp).const_mul z
  have hcv : ContinuousAt (fun q => (1 : ℝ →L[ℝ] ℝ).smulRight (sideST g q)) p := by
    rw [continuousAt_clm_apply]
    intro z
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul] using
      (continuousAt_sideST_global hg hgM hp).const_mul z
  have h := (hasStrictFDerivAt_uncurry_coprod
    (f := fun r t => sideS g (r, t))
    (f₁ := fun r t => (1 : ℝ →L[ℝ] ℝ).smulRight (sideSR g (r, t)))
    (f₂ := fun r t => (1 : ℝ →L[ℝ] ℝ).smulRight (sideST g (r, t)))
    (u := p) hu hv hcu hcv).hasFDerivAt
  convert h using 1
  · rfl
  · change sideDifferential g p =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (sideSR g p)).coprod
        ((1 : ℝ →L[ℝ] ℝ).smulRight (sideST g p))
    apply ContinuousLinearMap.ext
    intro z
    simp only [sideDifferential_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]

/-- GT-CT-S3a (L.244): a field with a linear radial bound and zero
centre value extends continuously to the closed triangle. -/
lemma continuousOn_of_radial_bound {t₀ δ C : ℝ} {f : ℝ × ℝ → ℝ}
    (hpos : ∀ p, 0 < p.1 → ContinuousAt f p) (hzero : ∀ t, f (0, t) = 0)
    (hb : ∀ p ∈ sideTriangle t₀ δ, |f p| ≤ C * p.1) :
    ContinuousOn f (sideTriangle t₀ δ) := by
  rintro ⟨r, t⟩ hp
  rcases hp.1.eq_or_lt with hr | hr
  · change 0 = r at hr
    subst r
    change Tendsto f (𝓝[sideTriangle t₀ δ] (0, t)) (𝓝 (f (0, t)))
    rw [hzero]
    refine squeeze_zero_norm' (a := fun q : ℝ × ℝ => C * q.1) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      simpa only [Real.norm_eq_abs] using hb q hq
    · have hc : ContinuousAt (fun q : ℝ × ℝ => C * q.1) (0, t) := by fun_prop
      simpa only [mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · exact (hpos (r, t) hr).continuousWithinAt

/-- GT-CT-S3a (L.244): globally continuous bounded data yield `C¹`
on any closed sideways triangle, including its centre and vertices. -/
theorem contDiffOn_sideS_global {t₀ δ M : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) :
    ContDiffOn ℝ 1 (sideS g) (sideTriangle t₀ δ) := by
  have hR : ContinuousOn (sideSR g) (sideTriangle t₀ δ) :=
    continuousOn_of_radial_bound (C := (5 / 4) * M)
      (fun p hp => continuousAt_sideSR_global hg hgM hp)
      (fun t => by simp [sideSR])
      (fun p hp => by simpa only [mul_assoc, mul_left_comm, mul_comm] using abs_sideSR_le_global hg hgM hp.1)
  have hT : ContinuousOn (sideST g) (sideTriangle t₀ δ) :=
    continuousOn_of_radial_bound (C := (4 / 3) * M)
      (fun p hp => continuousAt_sideST_global hg hgM hp)
      (fun t => by simp [sideST])
      (fun p hp => by simpa only [mul_assoc, mul_left_comm, mul_comm] using abs_sideST_le_global hg hgM hp.1)
  have hD : ContinuousOn (sideDifferential g) (sideTriangle t₀ δ) := by
    rw [continuousOn_clm_apply]
    intro z
    simp only [sideDifferential_apply]
    exact (hR.const_mul z.1).add (hT.const_mul z.2)
  have hd : ∀ p ∈ sideTriangle t₀ δ,
      HasFDerivWithinAt (sideS g) (sideDifferential g p) (sideTriangle t₀ δ) p := by
    rintro ⟨r, t⟩ hp
    rcases hp.1.eq_or_lt with hr | hr
    · change 0 = r at hr
      subst r
      have hz : sideDifferential g (0, t) = 0 := by
        apply ContinuousLinearMap.ext
        intro z
        simp [sideSR, sideST]
      rw [hz]
      exact hasFDerivWithinAt_sideS_center hg.continuousOn
    · exact (hasFDerivAt_sideS_global hg hgM hr).hasFDerivWithinAt
  apply (contDiffOn_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).2
  intro p hp
  refine ⟨sideTriangle t₀ δ, ?_, (by simp), sideDifferential g, hd, contDiffOn_zero.mpr hD⟩
  rw [insert_eq_of_mem hp]
  exact self_mem_nhdsWithin

/-- GT-CT-S3a (L.228): convexity of the source triangle. -/
lemma convex_sideTriangle (t₀ δ : ℝ) : Convex ℝ (sideTriangle t₀ δ) := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ a * x.1 + b * y.1 ∧ a * x.1 + b * y.1 ≤ δ / 2 ∧
    t₀ + (a * x.1 + b * y.1) ≤ a * x.2 + b * y.2 ∧
    a * x.2 + b * y.2 ≤ t₀ + δ - (a * x.1 + b * y.1)
  have ht : a * t₀ + b * t₀ = t₀ := by rw [← add_mul, hab, one_mul]
  have hd : a * (δ / 2) + b * (δ / 2) = δ / 2 := by rw [← add_mul, hab, one_mul]
  have htd : a * (t₀ + δ) + b * (t₀ + δ) = t₀ + δ := by rw [← add_mul, hab, one_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2.1 ha, mul_le_mul_of_nonneg_left hy.2.2.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2.2 hb]

/-- GT-CT-S3a (L.228): the within-triangle differential is
unique whenever the source triangle has positive width. -/
lemma uniqueDiffOn_sideTriangle {t₀ δ : ℝ} (hδ : 0 < δ) : UniqueDiffOn ℝ (sideTriangle t₀ δ) := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < δ / 2 ∧ t₀ + p.1 < p.2 ∧ p.2 < t₀ + δ - p.1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt (continuous_const.add continuous_fst) continuous_snd).inter
          (isOpen_lt continuous_snd (continuous_const.sub continuous_fst))))
  have hs : U ⊆ sideTriangle t₀ δ := fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
  apply uniqueDiffOn_convex (convex_sideTriangle t₀ δ)
  refine ⟨(δ / 4, t₀ + δ / 2), interior_mono hs ?_⟩
  rw [hU.interior_eq]
  change 0 < δ / 4 ∧ δ / 4 < δ / 2 ∧ t₀ + δ / 4 < t₀ + δ / 2 ∧ t₀ + δ / 2 < t₀ + δ - δ / 4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- GT-CT-S3a: for continuous data
on the closed sideways triangle, `S[g]` is `C¹` within the triangle, with
`|∂t S| ≤ (4/3)ρ ‖g‖` and `|∂ρ S| ≤ (5/4)ρ ‖g‖`. Both derivatives are
actual `fderivWithin` values, including on the closed boundary. -/
theorem gtCtS3a_oneDerivative {t₀ δ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) :
    ContDiffOn ℝ 1 (sideS g) (sideTriangle t₀ δ) ∧
    ∀ p ∈ sideTriangle t₀ δ,
      |fderivWithin ℝ (sideS g) (sideTriangle t₀ δ) p (0, 1)| ≤
        (4 / 3) * p.1 * sideC0Norm t₀ δ g ∧
      |fderivWithin ℝ (sideS g) (sideTriangle t₀ δ) p (1, 0)| ≤
        (5 / 4) * p.1 * sideC0Norm t₀ δ g := by
  by_cases hδ : 0 ≤ δ
  swap
  · have he : sideTriangle t₀ δ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      linarith [hp.1, hp.2.1]
    simp only [he, contDiffOn_empty, Set.mem_empty_iff_false, false_implies, implies_true, and_self]
  let ge : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  have hge : Continuous ge :=
    hg.comp_continuous (continuous_sideProject t₀ δ) (fun q => sideProject_mem hδ q)
  have hgeM : ∀ q, |ge q| ≤ sideC0Norm t₀ δ g :=
    fun q => abs_le_sideC0Norm hg (sideProject_mem hδ q)
  have he : EqOn ge g (sideTriangle t₀ δ) := fun q hq => by simp only [ge, sideProject_eq_self hq]
  refine ⟨(contDiffOn_sideS_global hge hgeM).congr (fun q hq => (sideS_congr he hq).symm), ?_⟩
  intro p hp
  rcases hp.1.eq_or_lt with hp0 | hp0
  · rcases p with ⟨r, t⟩
    change 0 = r at hp0
    subst r
    simp only [fderivWithin_sideS_center hg, zero_apply, abs_zero, zero_mul, mul_zero, le_refl, and_self]
  have hδpos : 0 < δ := by linarith [hp.2.1]
  have hd := (hasFDerivAt_sideS_global hge hgeM hp0).hasFDerivWithinAt
    (s := sideTriangle t₀ δ)
  have hd' := hd.congr (fun q hq => (sideS_congr he hq).symm) (sideS_congr he hp).symm
  rw [hd'.fderivWithin (uniqueDiffOn_sideTriangle hδpos p hp)]
  simp only [sideDifferential_apply, zero_mul, one_mul, zero_add, add_zero]
  exact ⟨abs_sideST_le_global hge hgeM hp0.le, abs_sideSR_le_global hge hgeM hp0.le⟩

end CriticalCollapse.SideS2
