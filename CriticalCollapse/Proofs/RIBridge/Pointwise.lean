module

public import CriticalCollapse.Proofs.FrontierSEG2.Main
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.BackgroundTransfer
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.ChartGeometry

@[expose] public section

namespace CriticalCollapse.RIBridge

open Set B0 B0x287 DoubleNull Elem GammaCe NCData Ri211 RiEps

set_option autoImplicit false

/-- Graph node P:region-i-epsilon-proposition#c2-pointwise-difference-in-uv (L2522–2529).
The pointwise block of the parent skeleton holds on any identified Region I
source with the prescribed cone data, including its smaller outgoing ratio loss. -/
theorem regionI_pointwiseOnIdentified (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀,
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 > 0, ∀ Cbg > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let c := b0c n
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      IsSection3to5Background n c Λ uIn V0 Cbg Ω r φ Ωb rb φb →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps ε
      let D := regionIEps uIn t c Λ ε
      ∀ S : NonCollapsingSolutionData t (vCurveEps c Λ ε t) ε Λ,
      S.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      S.domainEps = D →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData D (phiCenterLog (cEps c ε)) S.OmegaEpsSq S.radiusEps S.phiEps →
      (∀ v, (t, v) ∈ D →
        Real.log (Model2.renormLapse D S.OmegaEpsSq S.radiusEps (t, v)) -
          Real.log (garfinkleGamma (cEps c ε) (t, v)) =
        (1 - ε)^2 * (Real.log (Model2.renormLapse S.domain S.OmegaSq S.radius (t, v)) -
          Real.log (garfinkleGamma c (t, v)))) →
      let δφ := scalarDifference φ S.phiEps ε
      let δr := radiusDifference r S.radiusEps
      let α := alphaC c
      let δ₁ := 1 + α / (2 * c^2) - α
      let θ := η / (40 * (n : ℝ))
      let loss := η / (10 * (n : ℝ))
      ∀ p ∈ D,
          let r := r p
          let u := |p.1|
          let v := |p.2|
          let X := |p.1 / p.2|
          let Z := u^(c^2 - (1 / 2 : ℝ)) * v^(-c^2 - (1 / 2 : ℝ)) * X^loss
          |δφ p| ≤ C * ε * min (r * u^(δ₁ - loss)) (min (r^3 * Z) (r^2 * Z * v)) ∧
          |partialU D δφ p| ≤ C * ε * min (u^(δ₁ - loss)) (min (r^2 * Z) (r * Z * v)) ∧
          |partialV D δφ p| ≤ C * ε * r^2 * Z ∧
          |partialV D δφ p| ≤ C * ε * (u * X^(c^2 + θ) + u^(δ₁ - loss)) ∧
          |partialU D (partialV D δφ) p| ≤ C * ε * r * Z ∧
          |partialV D (partialV D δφ) p| ≤ C * ε * r * X^(c^2 + loss) / v ∧
          |partialU D (partialU D δφ) p| ≤
            C * ε * u^(-2 : ℝ) * X^((1 / 2 : ℝ) + loss) ∧
          |partialU D (partialV D (partialV D δφ)) p| ≤ C * ε * X^(c^2 + loss) / v ∧
          |δr p| ≤ C * ε * min (r^3 * X^(c^2 + loss)) (r^2 * u) ∧
          |partialU D δr p| ≤ C * ε * min (r^2 * X^(c^2 + loss)) (r * u) ∧
          |partialV D δr p| ≤ C * ε * r^2 * X^(c^2 + loss) ∧
          |partialU D (partialV D δr) p| ≤ C * ε * r * X^(c^2 + loss) ∧
          |partialV D (partialV D δr) p| ≤ C * ε * r * X^(c^2 + 1 + loss) ∧
          |partialU D (partialU D δr) p| ≤ C * ε * u^(1 - loss) ∧
          |partialU D (partialV D (partialV D δr)) p| ≤ C * ε * X^(c^2 + 1 + loss) := by
  obtain ⟨η₀, hη₀, H⟩ := FrontierSEG2.regionIEpsilonProposition_c2PointwiseDifferenceInUv n hn Λ hΛ
  obtain ⟨UT, hUT, transfer⟩ := Cond.frozenRegionI_background_to_skeleton n hn Λ hΛ
  obtain ⟨UG, hUG, hUGhalf, geom⟩ := Cond.epsilonRegion_subset_original hn hΛ
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη
  have hηq : η / 4 ∈ Ioc (0 : ℝ) η₀ :=
    ⟨by linarith only [hη.1], by linarith only [hη.1, hη.2]⟩
  obtain ⟨UP, hUP, e, he, _, C, hC, points⟩ := H (η / 4) hηq
  let U := min UT (min UG UP)
  refine ⟨U, lt_min hUT (lt_min hUG hUP), min e (1/16), lt_min he (by norm_num), C, hC, ?_⟩
  intro uIn hu V0 hV0 Cbg hCbg Ωb rb φb c Ω r φ bg ε hε t D S hB hD hCB hCD signed
  have restrictU {a : ℝ} (h : U ≤ a) : uIn ∈ Ico (-a) 0 :=
    ⟨(neg_le_neg h).trans hu.1, hu.2⟩
  have hεP : ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have hεG : ε ∈ Ioo (0 : ℝ) (1/16) :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hsub : D ⊆ S.domain :=
    hB.symm ▸ geom uIn (restrictU ((min_le_right _ _).trans (min_le_left _ _))) ε hεG
  have hc : c ≠ 0 := (b0Par_c_pos n hn).ne'
  have agree := Cond.frozenRegionI_source_eq hc hΛ bg
    (hB ▸ LocRi191.gtContU_solution_two S.solution) (hB ▸ hCB)
  rw [Cond.frozenRegionI_eq_regionK hc, ← hB] at agree
  obtain ⟨V, hV, O, R, F, hsol, hcentre, eq⟩ :=
    transfer uIn (restrictU (min_le_left _ _)) bg
  have matchCone (v : ℝ) (hv : (t, v) ∈ D) :
      S.OmegaSq (t, v) = paperLapse n O (t, v) ∧
      S.radius (t, v) = R (toUV n (t, v)) ∧ S.phi (t, v) = F (toUV n (t, v)) := by
    have hmem := hsub hv
    have hb := eq (t, v) (Or.inl ((Cond.frozenRegionI_eq_regionK hc Λ uIn).symm ▸ (hB ▸ hmem)))
    exact ⟨(agree _ hmem).1.trans hb.1.symm, (agree _ hmem).2.1.trans hb.2.1.symm,
      (agree _ hmem).2.2.trans hb.2.2.symm⟩
  have point := points uIn (restrictU ((min_le_right _ _).trans (min_le_right _ _)))
    V hV O R F hsol hcentre ε hεP S hB hD hCB hCD matchCone signed
  have dφ : EqOn (scalarDifference S.phi S.phiEps ε) (scalarDifference φ S.phiEps ε) D :=
    fun q hq => by rw [scalarDifference, scalarDifference, (agree _ (hsub hq)).2.2]
  have dr : EqOn (radiusDifference S.radius S.radiusEps) (radiusDifference r S.radiusEps) D :=
    fun q hq => by rw [radiusDifference, radiusDifference, (agree _ (hsub hq)).2.1]
  have du {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) : EqOn (partialU D f) (partialU D g) D :=
    fun _ hp => partialU_congr h hp
  have dv {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) : EqOn (partialV D f) (partialV D g) D :=
    fun _ hp => partialV_congr h hp
  intro δφ δr α δ₁ θ loss p hp R' u v X Z
  have hpu : p.1 < 0 := hp.2.1.trans_lt (uEps_neg hε.1)
  have hcv : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [hεG.2]) hc
  have hpv : p.2 < 0 := hp.2.2.2.trans_lt (vCurveEps_neg c Λ ε p.1 hΛ hcv hpu)
  have hu0 : 0 < u := abs_pos.mpr hpu.ne
  have hv0 : 0 < v := abs_pos.mpr hpv.ne
  have hu1 : u ≤ 1 := by
    change |p.1| ≤ 1
    rw [abs_of_neg hpu]
    have hh := (neg_le.mp ((restrictU ((min_le_right _ _).trans (min_le_left _ _))).1.trans hp.1))
    linarith only [hh, hUGhalf]
  have hX : 1 ≤ X := by
    change 1 ≤ |p.1 / p.2|
    rw [abs_div, one_le_div (abs_pos.mpr hpv.ne), abs_of_neg hpv, abs_of_neg hpu]
    exact neg_le_neg hp.2.2.1
  have hR : 0 ≤ R' := by
    change 0 ≤ r p
    rw [← (agree p (hsub hp)).2.1]
    exact (hCB.1 p (hsub hp)).1
  have hθ : θ ≤ loss := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp [θ, loss]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hη.1, hn0, mul_nonneg hη.1.le hn0.le]
  have heq : η / 4 / (10 * (n : ℝ)) = θ := by dsimp [θ]; ring
  have hx {a : ℝ} : X^(a + θ) ≤ X^(a + loss) :=
    Real.rpow_le_rpow_of_exponent_le hX (add_le_add_right hθ a)
  have hu' {a : ℝ} : u^(a - θ) ≤ u^(a - loss) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (sub_le_sub_left hθ a)
  have hz : u^(c^2 - (1 / 2 : ℝ)) * v^(-c^2 - (1 / 2 : ℝ)) * X^θ ≤ Z := by
    dsimp only [Z]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hθ) (by positivity)
  have data := point p hp
  simp only [heq, (agree p (hsub hp)).2.1] at data
  rw [show δφ = scalarDifference φ S.phiEps ε from rfl,
    show δr = radiusDifference r S.radiusEps from rfl,
    ← du (dv (dv dφ)) hp, ← du (dv (dv dr)) hp,
    ← du (dv dφ) hp, ← dv (dv dφ) hp, ← du (du dφ) hp,
    ← du (dv dr) hp, ← dv (dv dr) hp, ← du (du dr) hp,
    ← du dφ hp, ← dv dφ hp, ← du dr hp, ← dv dr hp, ← dφ hp, ← dr hp]
  obtain ⟨f0, fu, fv, fv', fuv, fvv, fuu, fuvv, r0, ru, rv, ruv, rvv, ruu, ruvv⟩ := data
  have hcε : 0 ≤ C * ε := mul_nonneg hC.le hε.1.le
  have scale {a b : ℝ} (h : a ≤ b) : C * ε * a ≤ C * ε * b :=
    mul_le_mul_of_nonneg_left h hcε
  have left {a b k : ℝ} (hk : 0 ≤ k) (h : a ≤ b) : k * a ≤ k * b :=
    mul_le_mul_of_nonneg_left h hk
  have right {a b k : ℝ} (hk : 0 ≤ k) (h : a ≤ b) : a * k ≤ b * k :=
    mul_le_mul_of_nonneg_right h hk
  have divided {a b : ℝ} (h : a ≤ b) : a / v ≤ b / v :=
    div_le_div_of_nonneg_right h hv0.le
  have hR2 : 0 ≤ R'^2 := sq_nonneg _
  have hR3 : 0 ≤ R'^3 := pow_nonneg hR _
  refine ⟨f0.trans (scale (min_le_min (left hR hu')
      (min_le_min (left hR3 hz) (right hv0.le (left hR2 hz))))),
    fu.trans (scale (min_le_min hu' (min_le_min (left hR2 hz) (right hv0.le (left hR hz))))),
    fv.trans (left (mul_nonneg hcε hR2) hz),
    fv'.trans (scale (add_le_add_right hu' _)),
    fuv.trans (left (mul_nonneg hcε hR) hz),
    fvv.trans (divided (left (mul_nonneg hcε hR) hx)),
    fuu.trans (left (mul_nonneg hcε (Real.rpow_nonneg hu0.le _)) hx),
    fuvv.trans (divided (scale hx)),
    r0.trans (scale (min_le_min (left hR3 hx) le_rfl)),
    ru.trans (scale (min_le_min (left hR2 hx) le_rfl)),
    rv.trans (left (mul_nonneg hcε hR2) hx),
    ruv.trans (left (mul_nonneg hcε hR) hx),
    rvv.trans (left (mul_nonneg hcε hR) hx),
    ruu.trans (scale hu'), ruvv.trans (scale hx)⟩

end CriticalCollapse.RIBridge
