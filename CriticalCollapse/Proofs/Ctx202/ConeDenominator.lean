module

public import CriticalCollapse.Proofs.Ctx202.ConeJets

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set CtxGs187 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull

/-- Graph node CTX-GC(a): the normalized
cone-radius derivative at Psi(v) is bounded below by K inverse squared.
This proves the denominator is nonzero from (K), rather than assuming it. -/
theorem ctxGc_cone_denominator_lower {Λ R a K u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    ∀ v ∈ Icc u₁ (u₁+ℓ),
      K⁻¹^2 ≤ derivWithin (cnConeRadius r u₁ ℓ) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
        (coneGauge r u₁ ℓ v) := by
  let Q := centreTriangle u₁ (u₁+ℓ)
  let Ψ := coneGauge r u₁ ℓ
  let I := Icc u₁ (u₁+ℓ)
  let J := Icc u₁ (u₁+cnConeLength r u₁ ℓ)
  let χ := Function.invFunOn Ψ I
  have hK : 0 < K := by linarith [ctxPersStep0_one_le_K hdev ha hb]
  have hcb : u₁ < u₁+ℓ := by linarith
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hΨ,hfix,_,hpos⟩ := C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ
  change IsIncrDiffeoOn 3 Ψ χ I (Ψ '' I) at hΨ
  change Ψ u₁ = u₁ at hfix
  change ∀ t ∈ I, 0 < derivWithin Ψ I t at hpos
  have he : u₁+cnConeLength r u₁ ℓ = Ψ (u₁+ℓ) := by dsimp [Ψ,cnConeLength]; ring
  have him : Ψ '' I = J := by
    have hh := hΨ.contDiffOn.continuousOn.image_Icc_of_monotoneOn hcb.le hΨ.strictMonoOn.monotoneOn
    simpa only [hfix,← he] using hh
  have hχreg : ContDiffOn ℝ 3 χ J := by rw [← him]; exact hΨ.contDiffOn_inv
  have hχmap : MapsTo χ J I := by rw [← him]; exact hΨ.mapsTo_inv
  have h0 : u₁ ∈ I := ⟨le_rfl,hcb.le⟩
  have hinv0 : χ u₁ = u₁ := by have hh := hΨ.leftInvOn h0; rwa [hfix] at hh
  have hcone : MapsTo (fun v : ℝ => (u₁,v)) I Q := fun v hv => ⟨le_rfl,hv.1,hv.2⟩
  have hHmreg : ContDiffOn ℝ 3 (modelConeRadius r u₁) I :=
    contDiffOn_const.mul (hsQ.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hcone)
  have hHmderiv (v : ℝ) (hv : v ∈ I) :
      HasDerivWithinAt (modelConeRadius r u₁) (2*partialV D r (u₁,v)) I v := by
    have hp := hcone hv
    have hline : HasDerivWithinAt (fun v : ℝ => (u₁,v)) (0,1) I v :=
      (hasDerivWithinAt_const v I u₁).prodMk (hasDerivWithinAt_id v I)
    have hh := ((hsQ.2.2.2.1.differentiableOn (by norm_num) (u₁,v) hp).hasFDerivWithinAt.comp_hasDerivWithinAt
      v hline hcone).const_mul 2
    change HasDerivWithinAt (modelConeRadius r u₁) (2*partialV Q r (u₁,v)) I v at hh
    rw [Model2.partialV_subset hQD hQ hp (hs.2.2.2.1.differentiableOn (by norm_num) _ (hQD hp))] at hh
    exact hh
  have hEq : EqOn (cnConeRadius r u₁ ℓ) (modelConeRadius r u₁ ∘ χ) J := by
    intro v _hv
    change 2*r (χ u₁,χ v) = 2*r (u₁,χ v)
    rw [hinv0]
  have hjets := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  intro v hv
  have hvJ : Ψ v ∈ J := by rw [← him]; exact hΨ.mapsTo hv
  have hleft : χ (Ψ v) = v := hΨ.leftInvOn hv
  have hinv := hΨ.derivWithin_inv_eq (by norm_num) (hΨ.mapsTo hv)
  rw [him,hleft] at hinv
  have hchain := derivWithin_comp (Ψ v)
    (hHmreg.differentiableOn (by norm_num) (χ (Ψ v)) (hχmap hvJ))
    (hχreg.differentiableOn (by norm_num) (Ψ v) hvJ) hχmap
  have hformula : derivWithin (cnConeRadius r u₁ ℓ) J (Ψ v) =
      (2*partialV D r (u₁,v))*(derivWithin Ψ I v)⁻¹ := by
    rw [derivWithin_congr hEq (hEq hvJ),hchain,hleft,hinv,
      (hHmderiv v hv).derivWithin (uniqueDiffOn_Icc hcb v hv)]
  rw [hformula]
  have hrlo : 2/K ≤ 2*partialV D r (u₁,v) := by
    have hh := hb.radiusVLower (u₁,v) (hsub (hcone hv))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have hp : 0 < derivWithin Ψ I v := hpos v hv
  have hhi : derivWithin Ψ I v ≤ 2*K := (hjets.2.2.1 v hv).2.2
  have hinvlo : (2*K)⁻¹ ≤ (derivWithin Ψ I v)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hp hhi
  have hrv : 0 ≤ 2*partialV D r (u₁,v) := (by positivity : 0 ≤ 2/K).trans hrlo
  have hh := mul_le_mul hrlo hinvlo (by positivity : 0 ≤ (2*K)⁻¹) hrv
  have hc : (2/K)*(2*K)⁻¹ = K⁻¹^2 := by field_simp [hK.ne']
  exact hc ▸ hh

/-- Graph node CTX-GC(a): both exact
quotient identities for the actual second and third gauge jets. All
regularity, the cone identity, and nonvanishing of Hc-prime are derived
from the source hypotheses. The quantitative Holder bounds remain separate. -/
theorem ctxGc_cone_jet_quotients {Λ R a K u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    let I := Icc u₁ (u₁+ℓ)
    let J := Icc u₁ (u₁+cnConeLength r u₁ ℓ)
    let Ψ := coneGauge r u₁ ℓ
    let Hm := modelConeRadius r u₁
    let Hc := cnConeRadius r u₁ ℓ
    ∀ v ∈ I,
      iteratedDerivWithin 2 Ψ I v =
        (iteratedDerivWithin 2 Hm I v-iteratedDerivWithin 2 Hc J (Ψ v)*iteratedDerivWithin 1 Ψ I v^2)/
          iteratedDerivWithin 1 Hc J (Ψ v) ∧
      iteratedDerivWithin 3 Ψ I v =
        (iteratedDerivWithin 3 Hm I v-iteratedDerivWithin 3 Hc J (Ψ v)*iteratedDerivWithin 1 Ψ I v^3-
          3*iteratedDerivWithin 2 Hc J (Ψ v)*iteratedDerivWithin 1 Ψ I v*iteratedDerivWithin 2 Ψ I v)/
          iteratedDerivWithin 1 Hc J (Ψ v) := by
  dsimp only
  have hK : 0 < K := by linarith [ctxPersStep0_one_le_K hdev ha hb]
  intro v hv
  have hlo := ctxGc_cone_denominator_lower ha hdev hb hℓ hsub v hv
  have hpos : 0 < iteratedDerivWithin 1 (cnConeRadius r u₁ ℓ)
      (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) (coneGauge r u₁ ℓ v) := by
    simpa only [iteratedDerivWithin_one] using (show 0 < K⁻¹^2 by positivity).trans_le hlo
  have hh := ctxGc_cone_jet_identities hΛ hdev hℓ hsub v hv
  constructor
  · apply (eq_div_iff hpos.ne').2
    nlinarith [hh.1]
  · apply (eq_div_iff hpos.ne').2
    nlinarith [hh.2]

end CriticalCollapse.Ctx202
