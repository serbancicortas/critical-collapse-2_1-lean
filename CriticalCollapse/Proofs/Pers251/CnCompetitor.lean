module

public import CriticalCollapse.Proofs.Ctx202.GaugeClass
public import CriticalCollapse.Proofs.Pers251.CnReturn

@[expose] public section

/-!
# GT-CT-PERS-L#J-open: the development in the local centre-normalised gauge as the
uniqueness competitor of CTX-VC

Source: L.786-791. The datum on `{u₁} × [u₁, τ+ε₀′]` is written
in the area-radius parametrisation `χ(v) := r(u₁,v)`, `φ_c := datum ∘ χ⁻¹` (L.786), with
`χ′ = ∂_v r ≥ K⁻¹` from (K). The CTX-VC solution and the development `D`, both in the local
gauge of the cone `{u₁}`, "have the same data (`φ_c`, `r = (v−u₁)/2`, `Ω²` forced by GT-06)", so
"by GT-18′ and GT-19 it coincides with `D` there" (L.791). The `Core239.ctxVc` carries the
GT-18′/GT-19 clause as its last conjunct, quantified over classical C² solutions with regular
centre, the centre normalisation `∂_v r̄ = 1/2`, `Ω̄² = 1` on `Γ`, and the cone datum
`φ̄(u₁,v̄) = ψ(r̄(u₁,v̄))`. This file proves that the development, written in the local
centre-normalised gauge of `Δ(u₁,u₁+ℓ)` (CTX-PERS#step0 item 3, L.667), is such a competitor with
`ψ = φ_c`, and records the resulting identification.
-/

namespace CriticalCollapse.Pers251

open Set CtxGs187 Ctx202 CentreExt CextO2 BdBondi DoubleNull

/-- GT-CT-PERS-L#J-open: on a centre triangle
`Δ(u₁,u₁+ℓ) ⊆ D`, the development written in the local centre-normalised gauge with vertex `u₁`
is a classical C² double-null solution with regular centre on `Δ(u₁, u₁+δ)`, `δ` the
centre-normalised cone length, with `∂_v̄ r̄ = 1/2` and `Ω̄² = 1` on the centre. -/
theorem gtCtPersL_jOpen_cnSolution {Λ R u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D) :
    0 < cnConeLength r u₁ ℓ ∧
    IsDoubleNullSolution 2 Λ (centreTriangle u₁ (u₁+cnConeLength r u₁ ℓ))
      (cnLapseSquared Ω r u₁ ℓ) (cnField r u₁ ℓ r) (cnField r u₁ ℓ φ) ∧
    HasRegularCentreOn Λ (centreTriangle u₁ (u₁+cnConeLength r u₁ ℓ)) centerLine
      (cnLapseSquared Ω r u₁ ℓ) (cnField r u₁ ℓ r) ∧
    (∀ t ∈ Icc u₁ (u₁+cnConeLength r u₁ ℓ),
      partialV (centreTriangle u₁ (u₁+cnConeLength r u₁ ℓ)) (cnField r u₁ ℓ r) (t,t) = 1/2) ∧
    (∀ t ∈ Icc u₁ (u₁+cnConeLength r u₁ ℓ), cnLapseSquared Ω r u₁ ℓ (t,t) = 1) := by
  have hcb : u₁ < u₁+ℓ := by linarith
  have hQ : UniqueDiffOn ℝ (centreTriangle u₁ (u₁+ℓ)) := uniqueDiffOn_centreTriangle hcb
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨-, -, hend, -, -, htri, hnew, hRC, hnorm⟩ :=
    C3Gauge.loc4Gauge_transport hcb hsQ hcQ
  change u₁ < coneGauge r u₁ ℓ (u₁+ℓ) at hend
  change cnNullDomain r u₁ ℓ = centreTriangle u₁ (coneGauge r u₁ ℓ (u₁+ℓ)) at htri
  change IsDoubleNullSolution 2 Λ (cnNullDomain r u₁ ℓ) (cnLapseSquared Ω r u₁ ℓ)
    (cnField r u₁ ℓ r) (cnField r u₁ ℓ φ) at hnew
  change HasRegularCentreOn Λ (cnNullDomain r u₁ ℓ) centerLine
    (cnLapseSquared Ω r u₁ ℓ) (cnField r u₁ ℓ r) at hRC
  change ∀ t ∈ Icc u₁ (coneGauge r u₁ ℓ (u₁+ℓ)),
    partialV (cnNullDomain r u₁ ℓ) (cnField r u₁ ℓ r) (t,t) = 1/2 ∧
      cnLapseSquared Ω r u₁ ℓ (t,t) = 1 at hnorm
  have he : u₁+cnConeLength r u₁ ℓ = coneGauge r u₁ ℓ (u₁+ℓ) := by
    unfold cnConeLength
    ring
  have htri' : cnNullDomain r u₁ ℓ = centreTriangle u₁ (u₁+cnConeLength r u₁ ℓ) := by
    rw [he]
    exact htri
  rw [htri'] at hnew hRC hnorm
  refine ⟨sub_pos.mpr hend, hnew, hRC, fun t ht => (hnorm t (by rwa [he] at ht)).1,
    fun t ht => (hnorm t (by rwa [he] at ht)).2⟩

/-- GT-CT-PERS-L#J-open: `χ(v) := r(u₁,v)` is strictly increasing
on an outgoing segment `{u₁} × [u₁,b]` inside the region, since `χ′ = ∂_v r ≥ K⁻¹ > 0` by (K). -/
theorem gtCtPersL_jOpen_coneRadius_strictMono {Λ R a K u₁ b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hseg : ∀ v ∈ Icc u₁ b, (u₁, v) ∈ lowerRegion a D) :
    StrictMonoOn (fun v => r (u₁,v)) (Icc u₁ b) := by
  have hs := hdev.2.2.2.2.2.1
  have hr1 : DifferentiableOn ℝ r D := hs.2.2.2.1.differentiableOn (by norm_num)
  have hsegD : ∀ v ∈ Icc u₁ b, (u₁, v) ∈ D := fun v hv => (hseg v hv).2.2.2
  apply strictMonoOn_of_deriv_pos (convex_Icc u₁ b)
  · exact hr1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => hsegD v hv)
  · intro x hx
    rw [interior_Icc] at hx
    have hxI : x ∈ Icc u₁ b := Ioo_subset_Icc_self hx
    have hp : HasDerivWithinAt (fun s : ℝ => ((u₁,s) : ℝ × ℝ)) (0,1) (Icc u₁ b) x := by
      simpa using ((hasDerivAt_const x u₁).prodMk (hasDerivAt_id x)).hasDerivWithinAt
    have hd : HasDerivWithinAt (fun s => r (u₁,s)) (partialV D r (u₁,x)) (Icc u₁ b) x :=
      (hr1 (u₁,x) (hsegD x hxI)).hasFDerivWithinAt.comp_hasDerivWithinAt x hp hsegD
    rw [(hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
    exact lt_of_lt_of_le (inv_pos.mpr hK) (hb.radiusVLower _ (hseg x hxI))

/-- GT-CT-PERS-L#J-open: `χ(v) := r(u₁,v)` is injective on
`[u₁,b]` when `Δ(u₁,b)` lies in the region (it contains the segment `{u₁} × [u₁,b]`). -/
theorem gtCtPersL_jOpen_coneRadius_injOn {Λ R a K u₁ b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hsub : centreTriangle u₁ b ⊆ lowerRegion a D) :
    InjOn (fun v => r (u₁,v)) (Icc u₁ b) :=
  (gtCtPersL_jOpen_coneRadius_strictMono hK hdev hb
    (fun _ hv => hsub ⟨le_rfl, hv.1, hv.2⟩)).injOn

/--: `χ(v) := r(u₁,v)` and `φ_c := datum ∘ χ⁻¹`: the datum on the outgoing
segment `{u₁} × [u₁,b]` as a function of the area radius (the inverse is `invFunOn χ [u₁,b]`,
evaluated only on `χ([u₁,b])`, where `χ` is injective). -/
noncomputable def areaRadiusDatum (r φ : ℝ × ℝ → ℝ) (u₁ b : ℝ) : ℝ → ℝ :=
  fun x => φ (u₁, Function.invFunOn (fun v => r (u₁,v)) (Icc u₁ b) x)

/-- GT-CT-PERS-L#J-open: on the segment, the model datum is
`φ_c` composed with the area radius. -/
theorem gtCtPersL_jOpen_modelDatum_eq {r φ : ℝ × ℝ → ℝ} {u₁ b : ℝ}
    (hinj : InjOn (fun v => r (u₁,v)) (Icc u₁ b)) {v : ℝ} (hv : v ∈ Icc u₁ b) :
    φ (u₁, v) = areaRadiusDatum r φ u₁ b (r (u₁,v)) := by
  have h : Function.invFunOn (fun v => r (u₁,v)) (Icc u₁ b) (r (u₁,v)) = v :=
    hinj.leftInvOn_invFunOn hv
  simp only [areaRadiusDatum, h]

/-- GT-CT-PERS-L#J-open: in the local centre-normalised gauge
of `Δ(u₁,u₁+ℓ) ⊆ D`, the cone datum of the development is `φ_c` composed with the barred area
radius, `φ̄(u₁,v̄) = φ_c(r̄(u₁,v̄))` on `[u₁, u₁+δ]`, provided `[u₁,u₁+ℓ] ⊆ [u₁,b]` and `χ` is
injective on `[u₁,b]` (the area radius is gauge invariant). -/
theorem gtCtPersL_jOpen_cnDatum_eq {Λ R u₁ ℓ b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D)
    (hℓb : u₁ + ℓ ≤ b) (hinj : InjOn (fun v => r (u₁,v)) (Icc u₁ b)) :
    ∀ v ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ),
      cnField r u₁ ℓ φ (u₁, v) = areaRadiusDatum r φ u₁ b (cnField r u₁ ℓ r (u₁, v)) := by
  intro v hv
  have hcb : u₁ < u₁+ℓ := by linarith
  have hQ : UniqueDiffOn ℝ (centreTriangle u₁ (u₁+ℓ)) := uniqueDiffOn_centreTriangle hcb
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hdif, hfix, -, -⟩ := C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ
  change IsIncrDiffeoOn 3 (coneGauge r u₁ ℓ)
    (Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) (Icc u₁ (u₁+ℓ))
    (coneGauge r u₁ ℓ '' Icc u₁ (u₁+ℓ)) at hdif
  change coneGauge r u₁ ℓ u₁ = u₁ at hfix
  have hcont : ContinuousOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) := hdif.contDiffOn.continuousOn
  have hv' : v ∈ coneGauge r u₁ ℓ '' Icc u₁ (u₁+ℓ) := by
    have hv2 : v ∈ Icc (coneGauge r u₁ ℓ u₁) (coneGauge r u₁ ℓ (u₁+ℓ)) := by
      rw [hfix]
      refine ⟨hv.1, ?_⟩
      have h2 := hv.2
      unfold cnConeLength at h2
      linarith
    exact intermediate_value_Icc hcb.le hcont hv2
  have hw : Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ∈ Icc u₁ (u₁+ℓ) :=
    hdif.mapsTo_inv hv'
  have hu : Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) u₁ = u₁ := by
    have h := hdif.leftInvOn (left_mem_Icc.mpr hcb.le)
    rw [hfix] at h
    exact h
  have hwb : Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ∈ Icc u₁ b :=
    ⟨hw.1, hw.2.trans hℓb⟩
  simp only [cnField, hu]
  exact gtCtPersL_jOpen_modelDatum_eq hinj hwb

/-- GT-CT-PERS-L#J-open ("by GT-18′ and GT-19 it coincides with
`D` there"): if `(Y₁,Y₂,Y₃)` (radius, lapse squared, scalar in null coordinates) satisfies the
uniqueness clause of CTX-VC on `Δ(u₁, u₁+δ)` with cone datum `ψ = φ_c`, `δ` the
centre-normalised cone length of `Δ(u₁,u₁+ℓ)`, then the development written in the local
centre-normalised gauge coincides with it on `Δ(u₁, u₁+δ)`. -/
theorem gtCtPersL_jOpen_cnFields_eq_of_unique {Λ R u₁ ℓ b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ Y₁ Y₂ Y₃ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D)
    (hℓb : u₁ + ℓ ≤ b) (hinj : InjOn (fun v => r (u₁,v)) (Icc u₁ b))
    (huniq : ∀ (O r' φ' : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) O r' φ' →
      HasRegularCentreOn Λ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) centerLine O r' →
      (∀ t ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ),
        partialV (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) r' (t, t) = 1 / 2) →
      (∀ t ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ), O (t, t) = 1) →
      (∀ v ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ),
        φ' (u₁, v) = areaRadiusDatum r φ u₁ b (r' (u₁, v))) →
      EqOn r' Y₁ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) ∧
      EqOn O Y₂ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) ∧
      EqOn φ' Y₃ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ))) :
    EqOn (cnField r u₁ ℓ r) Y₁ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) ∧
    EqOn (cnLapseSquared Ω r u₁ ℓ) Y₂ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) ∧
    EqOn (cnField r u₁ ℓ φ) Y₃ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) := by
  obtain ⟨-, hsol, hRC, hn, hO⟩ := gtCtPersL_jOpen_cnSolution hdev hℓ hQD
  exact huniq _ _ _ hsol hRC hn hO (gtCtPersL_jOpen_cnDatum_eq hdev hℓ hQD hℓb hinj)

end CriticalCollapse.Pers251
