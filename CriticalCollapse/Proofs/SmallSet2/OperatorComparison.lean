module

public import CriticalCollapse.Proofs.Loc4D3.Main
public import CriticalCollapse.Proofs.SideS3.S0Main
public import CriticalCollapse.Proofs.S0R.Representation

@[expose] public section
namespace CriticalCollapse.SmallSet2
open Set Abel Loc4 Loc4b Loc4D3 SideS SideS2 SideS3 D1K0
open _root_.CriticalCollapse.Inv

/-- Graph node GT-CT-14#uniqueness:
pointwise bounds on both first partials control the landed first-order seminorm. -/
theorem gtCt14Uniqueness_orderOneNorm {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ p ∈ D, |partialU D f p| ≤ M ∧ |partialV D f p| ≤ M) :
    fieldOrderNorm 1 D f ≤ M := by
  apply Loc4D2.fieldOrderNorm_le_of_pointwise 1 D f M hM
  intro d p hp
  rw [fieldPartial_succ_right hu hf hp d]
  change |dirD D (coordDir (d 0)) f p| ≤ M
  have hc : d 0=0 ∨ d 0=1 := by omega
  rcases hc with hc | hc
  · rw [hc]
    exact (hb p hp).1
  · rw [hc]
    exact (hb p hp).2

/-- Graph node GT-CT-14#uniqueness:
pointwise bounds on the four second partials control the landed exact second
seminorm, including arbitrary ordering of the two derivative directions. -/
theorem gtCt14Uniqueness_orderTwoNorm {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ p ∈ D,
      |partialU D (partialU D f) p| ≤ M ∧ |partialV D (partialU D f) p| ≤ M ∧
      |partialU D (partialV D f) p| ≤ M ∧ |partialV D (partialV D f) p| ≤ M) :
    fieldOrderNorm 2 D f ≤ M := by
  apply Loc4D2.fieldOrderNorm_le_of_pointwise 2 D f M hM
  intro d p hp
  have hd : ContDiffOn ℝ 1 (dirD D (coordDir (d 1)) f) D := contDiffOn_dirD hu hf
  rw [fieldPartial_succ_right hu hf hp d]
  change |fieldPartial 1 D (dirD D (coordDir (d 1)) f) p (Fin.init d)| ≤ M
  rw [fieldPartial_succ_right hu hd hp (Fin.init d)]
  change |dirD D (coordDir (d 0)) (dirD D (coordDir (d 1)) f) p| ≤ M
  have hc (i : Fin 2) : i=0 ∨ i=1 := by omega
  rcases hc (d 0) with h0 | h0 <;> rcases hc (d 1) with h1 | h1
  · rw [h0,h1]
    exact (hb p hp).1
  · rw [h0,h1]
    exact (hb p hp).2.2.1
  · rw [h0,h1]
    exact (hb p hp).2.1
  · rw [h0,h1]
    exact (hb p hp).2.2.2

/-- Graph node GT-CT-14#uniqueness:
the Duhamel wave operator has the first-order gain delta/2 on a bounded
continuous source, in the landed exact-order seminorm. -/
theorem gtCt14Uniqueness_waveOrderOne {t₀ δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (sideTriangle t₀ δ))
    (hb : ∀ p ∈ sideTriangle t₀ δ, |H p| ≤ M) :
    fieldOrderNorm 1 (sideTriangle t₀ δ) (sideD H) ≤ (δ/2)*M := by
  apply gtCt14Uniqueness_orderOneNorm (uniqueDiffOn_sideTriangle hδ)
    (gtCtD1_k0_contDiffOn t₀ hδ hH) (by positivity)
  intro p hp
  have hh := gtCtD1_k0_firstOrderBound t₀ hδ hH hb hp
  have hg := mul_le_mul_of_nonneg_right hp.2.1 hM
  exact ⟨hh.1.trans hg,hh.2.trans hg⟩

/-- Graph node GT-CT-14#uniqueness:
the sideways EPD operator has the first-order gain 2 delta/3 on a bounded
continuous source, with both derivative directions treated within the domain. -/
theorem gtCt14Uniqueness_epdOrderOne {t₀ δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (sideTriangle t₀ δ))
    (hb : ∀ p ∈ sideTriangle t₀ δ, |g p| ≤ M) :
    fieldOrderNorm 1 (sideTriangle t₀ δ) (sideS g) ≤ (2/3)*δ*M := by
  have hnorm : sideC0Norm t₀ δ g ≤ M := by
    apply Real.sSup_le
    · rintro z ⟨p,hp,rfl⟩
      exact hb p hp
    · exact hM
  apply gtCt14Uniqueness_orderOneNorm (uniqueDiffOn_sideTriangle hδ)
    (gtCtS3a_oneDerivative hg).1 (by positivity)
  intro p hp
  have ht := (gtCtS3a_oneDerivative hg).2 p hp
  have hp0 := hp.1
  have hb0 : 0 ≤ sideC0Norm t₀ δ g := (abs_nonneg _).trans (abs_le_sideC0Norm hg hp)
  have hT : (4/3)*p.1*sideC0Norm t₀ δ g ≤ (2/3)*δ*M := by
    have hh := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ (4/3)*p.1 by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hp.2.1 hM]
  have hR : (5/4)*p.1*sideC0Norm t₀ δ g ≤ (2/3)*δ*M := by
    have hh := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ (5/4)*p.1 by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hp.2.1 hM]
  exact ⟨ht.2.trans hR,ht.1.trans hT⟩

/-- Graph node GT-CT-14#uniqueness:
a source whose value gains rho squared and first jet gains rho gives the
second-order Duhamel bound delta squared/2, exactly the gain needed for the
low-order nonlinear radius comparison. The source bounds are analytic lemma
inputs, supplied for actual solutions by radiusSourceDifference. -/
theorem gtCt14Uniqueness_waveOrderTwo {t₀ δ C A : ℝ} (hδ : 0 < δ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 H (sideTriangle t₀ δ))
    (hb : ∀ p ∈ sideTriangle t₀ δ, |H p| ≤ p.1^2*C*A ∧
      |partialU (sideTriangle t₀ δ) H p| ≤ p.1*C*A ∧
      |partialV (sideTriangle t₀ δ) H p| ≤ p.1*C*A) :
    fieldOrderNorm 2 (sideTriangle t₀ δ) (sideD H) ≤ (δ^2/2)*C*A := by
  let M₀ := (δ/2)^2*C*A
  let M₁ := (δ/2)*C*A
  have h0 : ∀ p ∈ sideTriangle t₀ δ, |H p| ≤ M₀ := by
    intro p hp
    refine (hb p hp).1.trans ?_
    dsimp only [M₀]
    have hp0 := hp.1
    gcongr
    exact hp.2.1
  have h1 : ∀ p ∈ sideTriangle t₀ δ,
      |partialU (sideTriangle t₀ δ) H p| ≤ M₁ ∧ |partialV (sideTriangle t₀ δ) H p| ≤ M₁ := by
    intro p hp
    have he : p.1*C*A ≤ M₁ := by dsimp only [M₁]; gcongr; exact hp.2.1
    exact ⟨(hb p hp).2.1.trans he,(hb p hp).2.2.trans he⟩
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  apply gtCt14Uniqueness_orderTwoNorm (uniqueDiffOn_sideTriangle hδ)
    (gtCtD1_kge1 t₀ hδ 0 hH).1 (by positivity)
  intro p hp
  have he := gtCtD1_secondOrderBound t₀ hδ 0 hH h0 h1 hp
  have hmax : M₀+p.1*M₁ ≤ (δ^2/2)*C*A := by
    calc _ ≤ M₀+(δ/2)*M₁ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hp.2.1 hM₁)
      _ = _ := by dsimp only [M₀,M₁]; ring
  exact ⟨he.1.trans hmax,he.2.1.trans hmax,he.2.2.1.trans hmax,he.2.2.2.trans hmax⟩


/-- Graph node GT-CT-14#uniqueness:
within-domain exact-order seminorms depend only on the function on that domain. -/
theorem gtCt14Uniqueness_orderNorm_congr {D : Set (ℝ × ℝ)} (n : ℕ)
    {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g D) : fieldOrderNorm n D f=fieldOrderNorm n D g := by
  have hs : fieldOrderSet n D f=fieldOrderSet n D g := by
    ext z
    constructor
    · rintro ⟨d,p,hp,hz⟩
      refine ⟨d,p,hp,?_⟩
      rw [hz,fieldPartial_congr_on hfg n hp d]
    · rintro ⟨d,p,hp,hz⟩
      refine ⟨d,p,hp,?_⟩
      rw [hz,fieldPartial_congr_on hfg.symm n hp d]
  exact congrArg sSup hs

/-- Graph node GT-CT-14#uniqueness,
linear comparison intermediate: a three-component difference system with zero
centre data inherits the complete low-order jet estimate from D1 and S0R.
The source and equation inputs here are the scalar conclusions proved separately
for differences of actual classUJ solutions; this is not the target theorem. -/
theorem gtCt14Uniqueness_differenceEstimate {t₀ δ Cr Cw Cn A B C : ℝ}
    (hδ : 0 < δ) (hCr : 0 ≤ Cr) (hCw : 0 ≤ Cw) (hCn : 0 ≤ Cn)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {r w φ Hr Hw N : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (sideTriangle t₀ δ))
    (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hφ : ContDiffOn ℝ 2 φ (sideTriangle t₀ δ))
    (hHr : ContDiffOn ℝ 1 Hr (sideTriangle t₀ δ))
    (hHw : ContDiffOn ℝ 1 Hw (sideTriangle t₀ δ))
    (hN : ContinuousOn N (sideTriangle t₀ δ))
    (hreq : ∀ p ∈ sideTriangle t₀ δ, partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) r) p-
      partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) r) p=Hr p)
    (hweq : ∀ p ∈ sideTriangle t₀ δ, partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) w) p-
      partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) w) p=Hw p)
    (hφeq : EqOn (S0R.flatL0 (sideTriangle t₀ δ) φ) N (sideTriangle t₀ δ))
    (hr0 : ∀ t, (0,t) ∈ sideTriangle t₀ δ → r (0,t)=0 ∧ partialU (sideTriangle t₀ δ) r (0,t)=0)
    (hw0 : ∀ t, (0,t) ∈ sideTriangle t₀ δ → w (0,t)=0 ∧ partialU (sideTriangle t₀ δ) w (0,t)=0)
    (hφ0 : ∀ t, (0,t) ∈ sideTriangle t₀ δ → φ (0,t)=0 ∧ partialU (sideTriangle t₀ δ) φ (0,t)=0)
    (hbr : ∀ p ∈ sideTriangle t₀ δ, |Hr p| ≤ p.1^2*Cr*A ∧
      |partialU (sideTriangle t₀ δ) Hr p| ≤ p.1*Cr*A ∧
      |partialV (sideTriangle t₀ δ) Hr p| ≤ p.1*Cr*A)
    (hbw : ∀ p ∈ sideTriangle t₀ δ, |Hw p| ≤ Cw*B)
    (hbn : ∀ p ∈ sideTriangle t₀ δ, |N p| ≤ Cn*C) :
    fieldOrderNorm 2 (sideTriangle t₀ δ) r+
      fieldOrderNorm 1 (sideTriangle t₀ δ) w+fieldOrderNorm 1 (sideTriangle t₀ δ) φ ≤
        (δ^2/2)*Cr*A+(δ/2)*Cw*B+(2/3)*δ*Cn*C := by
  have hre := (gtCtD1_kge1 t₀ hδ 0 hHr).2.2.2.1 r hr hreq hr0
  have hwe := (gtCtD1_kge1 t₀ hδ 0 hHw).2.2.2.1 w hw hweq hw0
  have hφe : EqOn φ (sideS N) (sideTriangle t₀ δ) := by
    intro p hp
    exact (S0R.gtCtS0R_representation_positiveWidth hδ hφ hφ0 hp).trans (Abel.sideS_congr hφeq hp)
  rw [gtCt14Uniqueness_orderNorm_congr 2 hre,gtCt14Uniqueness_orderNorm_congr 1 hwe,
    gtCt14Uniqueness_orderNorm_congr 1 hφe]
  have h1 := gtCt14Uniqueness_waveOrderTwo hδ hCr hA hHr hbr
  have h2 := gtCt14Uniqueness_waveOrderOne hδ (mul_nonneg hCw hB) hHw.continuousOn hbw
  have h3 := gtCt14Uniqueness_epdOrderOne hδ (mul_nonneg hCn hC) hN hbn
  nlinarith [h1,h2,h3]

end CriticalCollapse.SmallSet2
