module
public import CriticalCollapse.Proofs.Loc4b.D1Main
public import CriticalCollapse.Proofs.Loc4b.D1Bounds
public import CriticalCollapse.Proofs.S0R.Representation
public import CriticalCollapse.Proofs.Gt05b.WaveForm
public import CriticalCollapse.Proofs.Gt13.Canonical
public import CriticalCollapse.Proofs.Goursat.Nonlinearity
public import CriticalCollapse.Proofs.FlaCm3.Local
public import CriticalCollapse.Proofs.DsS3.SecondOrder
public import CriticalCollapse.Proofs.Loc4D3.WordCalculus
public import CriticalCollapse.Proofs.Loc4D3.Commutation
public import CriticalCollapse.Proofs.Goursat.GT17
public import CriticalCollapse.Proofs.Gt05b.TriangleWave
public import CriticalCollapse.Proofs.Loc4D3.Main
public import CriticalCollapse.Proofs.SideS3.S0Main
@[expose] public section
namespace CriticalCollapse.SmallSet2.Unique
open Set Abel Loc4 Loc4b SideS SideS2 SideS3 S0R Flat Loc4D3 CentreExt Goursat D1K0
open _root_.CriticalCollapse.Inv
/-- : the radius source in the centre-normalised sideways equations. -/
noncomputable def radiusSource (Λ : ℝ) (X : (ℝ × ℝ → ℝ) ×
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ :=
  2 * |Λ| * Real.exp (X.2.1 p) * X.1 p
/-- : the lapse source, with both coordinate derivatives taken within the prescribed triangle. -/
noncomputable def lapseSource (Λ t₀ δ : ℝ) (X : (ℝ × ℝ → ℝ) ×
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ :=
  partialV (deltaJ t₀ δ) X.2.2 p ^ 2 - partialU (deltaJ t₀ δ) X.2.2 p ^ 2 +
    2 * |Λ| * Real.exp (X.2.1 p)
/--: the regular scalar source QW, where R is the landed radial average of the radius derivative. -/
noncomputable def scalarSource (t₀ δ : ℝ) (X : (ℝ × ℝ → ℝ) ×
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ :=
  (loc4R t₀ δ X.1 p)⁻¹ *
    (-partialU (deltaJ t₀ δ) (loc4R t₀ δ X.1) p * partialU (deltaJ t₀ δ) X.2.2 p +
      partialV (deltaJ t₀ δ) (loc4R t₀ δ X.1) p * partialV (deltaJ t₀ δ) X.2.2 p)
/-- Graph node CTX-REPR: the source radius factors as rho R, with R positive and C² throughout the triangle. -/
theorem ctxRepr_radiusFactor {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) : ContDiffOn ℝ 2 (loc4R t₀ δ X.1) (deltaJ t₀ δ) ∧ EqOn X.1 (fun p => p.1 * loc4R t₀ δ X.1 p) (deltaJ t₀ δ) ∧ (∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p) := by
  rcases hX with ⟨hr, _hω, _hφ, hrpos, _hφeq, _hreq, _hωeq, hc⟩
  have hreg := (loc4Prod_R t₀ hδ 2 hr).1
  have hfac : EqOn X.1 (fun p => p.1 * loc4R t₀ δ X.1 p) (deltaJ t₀ δ) := by
    intro p hp
    rw [loc4R_eq_avgI]
    exact radial_primitive hδ (hr.of_le (by norm_num))
      (fun t ht => (hc (0,t) ⟨ht,rfl⟩).1) hp
  refine ⟨hreg,hfac,?_⟩
  intro p hp
  by_cases hρ : p.1 = 0
  · have ep : p = (0,p.2) := Prod.ext hρ rfl
    have hj := (hc p ⟨hp,hρ⟩).2.1
    rw [ep] at hj ⊢
    simp only [loc4R, mul_zero, hj, intervalIntegral.integral_const, sub_zero, one_smul]
    norm_num
  · have hp' : p ∈ deltaJ t₀ δ \ centreGamma := ⟨hp,hρ⟩
    have hrp := hrpos p hp'
    rw [hfac hp] at hrp
    exact (mul_pos_iff.mp hrp).resolve_right (by intro hh; linarith [hp.1]) |>.2
/-- Graph node CTX-REPR: the regular scalar source is C¹, and equals the continuously extended flat EPD operator on the scalar. -/
theorem ctxRepr_scalarEquation {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) : ContDiffOn ℝ 1 (scalarSource t₀ δ X) (deltaJ t₀ δ) ∧ EqOn (flatL0 (deltaJ t₀ δ) X.2.2) (scalarSource t₀ δ X) (deltaJ t₀ δ) := by
  obtain ⟨hR,hfac,hRpos⟩ := ctxRepr_radiusFactor hδ hX
  rcases hX with ⟨hr, _hω, hφ, hrpos, hφeq, _hreq, _hωeq, hc⟩
  let D := deltaJ t₀ δ
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hR1 : ContDiffOn ℝ 1 (loc4R t₀ δ X.1) D := hR.of_le (by norm_num)
  have hRU : ContDiffOn ℝ 1 (partialU D (loc4R t₀ δ X.1)) D := contDiffOn_dirD hu hR
  have hRV : ContDiffOn ℝ 1 (partialV D (loc4R t₀ δ X.1)) D := contDiffOn_dirD hu hR
  have hφU : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD hu hφ
  have hφV : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hφ
  have hN : ContDiffOn ℝ 1 (scalarSource t₀ δ X) D :=
    (hR1.inv (fun p hp => (hRpos p hp).ne')).mul
      (((hRU.neg).mul hφU).add (hRV.mul hφV))
  refine ⟨hN,?_⟩
  have he : EqOn (flatL0 D X.2.2) (scalarSource t₀ δ X) (interior D) := by
    intro p hp
    have hpD := interior_subset hp
    have hρ := (SideS3.interior_sideTriangle_facts hp).1
    have hp' : p ∈ D \ centreGamma := ⟨hpD,hρ.ne'⟩
    have hreq := hφeq p hp'
    have hmult : X.1 p * (partialU D (partialU D X.2.2) p -
        partialV D (partialV D X.2.2) p) + partialU D X.1 p * partialU D X.2.2 p =
        partialV D X.1 p * partialV D X.2.2 p := by
      field_simp [(hrpos p hp').ne'] at hreq
      nlinarith [hreq]
    have hd := Gt05b.gt05_waveEquation_divide hfac hpD (hu p hpD)
      (hR1.differentiableOn one_ne_zero p hpD) hρ.ne' (hRpos p hpD).ne' hmult
    change (if p.1 = 0 then _ else _) = _
    rw [ite_eq_right hρ.ne']
    dsimp only [scalarSource]
    rw [div_eq_mul_inv] at hd ⊢
    linear_combination hd
  exact he.of_subset_closure
    (continuousOn_flatL0 hδ hφ (fun t ht => (hc (0,t) ⟨ht,rfl⟩).2.2.2.2.2))
    hN.continuousOn interior_subset (subset_closure_interior_deltaJ t₀ hδ)
/-- Graph node GT-CT-14#uniqueness: a constant centre trace has zero frozen temporal partial at both endpoints too. -/
theorem gtCt14Uniqueness_centreConstant {t₀ δ c : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (sideTriangle t₀ δ)) (hc : ∀ t, (0,t) ∈ sideTriangle t₀ δ → f (0,t)=c) {t : ℝ} (ht : (0,t) ∈ sideTriangle t₀ δ) : partialV (sideTriangle t₀ δ) f (0,t) = 0 := by
  have hz := centre_tangent_zero hδ ((hf.sub contDiffOn_const).differentiableOn one_ne_zero)
    (fun t ht => sub_eq_zero.mpr (hc t ht)) ht
  have he := partialV_sub (uniqueDiffOn_deltaJ t₀ hδ)
    (hf.differentiableOn one_ne_zero) (differentiableOn_const c) ht
  change partialV (sideTriangle t₀ δ) (fun p => f p-c) (0,t) = _ at he
  rw [he] at hz
  simpa only [partialV, fderivWithin_const_apply, zero_apply,sub_zero,sideTriangle,deltaJ] using hz
/-- Graph node GT-CT-14#uniqueness: radial and temporal first derivatives of the radius difference have the small factor rho times its second-order seminorm, derived from the common centre jet. -/
theorem gtCt14Uniqueness_radiusDifferenceFirst {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) :
    let D := deltaJ t₀ δ
    let d := fun p => X.1 p-Y.1 p
    let K := fieldOrderNorm 2 D d
    ∀ p ∈ D, |partialU D d p| ≤ p.1*K ∧ |partialV D d p| ≤ p.1*K := by
  dsimp only
  let D := deltaJ t₀ δ
  let d := fun p => X.1 p-Y.1 p
  let K := fieldOrderNorm 2 D d
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hd : ContDiffOn ℝ 3 d D := hX.1.sub hY.1
  have hd2 : ContDiffOn ℝ 2 d D := hd.of_le (by norm_num)
  have hdU : ContDiffOn ℝ 1 (partialU D d) D := contDiffOn_dirD hu hd2
  have hdV : ContDiffOn ℝ 1 (partialV D d) D := contDiffOn_dirD hu hd2
  have hcX := hX.2.2.2.2.2.2.2
  have hcY := hY.2.2.2.2.2.2.2
  have hz : ∀ t, (0,t) ∈ D → d (0,t)=0 := by
    intro t ht
    exact sub_eq_zero.mpr ((hcX (0,t) ⟨ht,rfl⟩).1.trans ((hcY (0,t) ⟨ht,rfl⟩).1.symm))
  have hUz : ∀ t, (0,t) ∈ D → partialU D d (0,t)=0 := by
    intro t ht
    have he := partialU_sub hu (hX.1.differentiableOn (by norm_num))
      (hY.1.differentiableOn (by norm_num)) ht
    change partialU D d (0,t) = partialU D X.1 (0,t)-partialU D Y.1 (0,t) at he
    rw [he]
    exact sub_eq_zero.mpr ((hcX (0,t) ⟨ht,rfl⟩).2.1.trans ((hcY (0,t) ⟨ht,rfl⟩).2.1.symm))
  have hVz : ∀ t, (0,t) ∈ D → partialV D d (0,t)=0 :=
    fun t ht => gtCt14Uniqueness_centreConstant hδ (hd.of_le (by norm_num)) hz ht
  have hbound : ∀ a b : ℕ, a+b=2 → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] d) p| ≤ K := by
    intro a b hab p hp
    have hdab : ContDiffOn ℝ (a+b : ℕ) d D :=
      hd2.of_le (by exact_mod_cast hab.le)
    obtain ⟨w,_hw,he⟩ := mixed_word hu a b hdab
    have he' := he hp
    dsimp only at he'
    rw [← he']
    have hb := abs_fieldPartial_le_orderNorm (isCompact_deltaJ t₀ δ) hu hdab hp w
    simpa only [hab,K] using hb
  have hUU : ∀ q ∈ D, |partialU D (partialU D d) q| ≤ K := by
    intro q hq
    simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using hbound 2 0 rfl q hq
  have hUV : ∀ q ∈ D, |partialU D (partialV D d) q| ≤ K := by
    intro q hq
    simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using hbound 1 1 rfl q hq
  intro p hp
  have heU := radial_primitive hδ hdU hUz hp
  have heV := radial_primitive hδ hdV hVz hp
  change partialU D d p=p.1*avgI 0 (partialU D (partialU D d)) p at heU
  change partialV D d p=p.1*avgI 0 (partialU D (partialV D d)) p at heV
  change |partialU D d p| ≤ p.1*K ∧ |partialV D d p| ≤ p.1*K
  rw [heU,heV,abs_mul,abs_mul,abs_of_nonneg hp.1]
  exact ⟨mul_le_mul_of_nonneg_left (abs_avgI_le (rhoStar_deltaJ t₀ δ) 0 hUU hp) hp.1,
    mul_le_mul_of_nonneg_left (abs_avgI_le (rhoStar_deltaJ t₀ δ) 0 hUV hp) hp.1⟩
/-- Graph node GT-CT-14#uniqueness: the radial averaging operator respects subtraction of continuous functions. -/
theorem gtCt14Uniqueness_avgSub {D : Set (ℝ × ℝ)} (hstar : RhoStar D) (a : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f D) (hg : ContinuousOn g D) : EqOn (avgI a (fun p => f p-g p)) (fun p => avgI a f p-avgI a g p) D := by
  intro p hp
  dsimp only [avgI]
  simp only [mul_sub]
  exact intervalIntegral.integral_sub (intI hstar a hf hp) (intI hstar a hg hp)
/-- Graph node GT-CT-14#uniqueness: R_X-R_Y is exactly the radial average of the first radius difference. -/
theorem gtCt14Uniqueness_factorDifference_eq {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) : EqOn (loc4R t₀ δ (fun p => X.1 p-Y.1 p)) (fun p => loc4R t₀ δ X.1 p-loc4R t₀ δ Y.1 p) (deltaJ t₀ δ) := by
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hxU : ContDiffOn ℝ 2 (partialU D X.1) D := contDiffOn_dirD hu hX.1
  have hyU : ContDiffOn ℝ 2 (partialU D Y.1) D := contDiffOn_dirD hu hY.1
  have hsub := partialU_sub hu (hX.1.differentiableOn (by norm_num))
    (hY.1.differentiableOn (by norm_num))
  have havg := avgI_congr_on (rhoStar_deltaJ t₀ δ) 0 hsub
  have hlin := gtCt14Uniqueness_avgSub (rhoStar_deltaJ t₀ δ) 0 hxU.continuousOn hyU.continuousOn
  intro p hp
  rw [loc4R_eq_avgI,loc4R_eq_avgI,loc4R_eq_avgI]
  exact (havg hp).trans (hlin hp)
/-- Graph node GT-CT-14#uniqueness: the radius-factor difference is controlled in C¹ by the second radius-difference seminorm, and its value gains the small factor delta/2. -/
theorem gtCt14Uniqueness_factorDifferenceBounds {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) :
    let D := deltaJ t₀ δ
    let K := fieldOrderNorm 2 D (fun p => X.1 p-Y.1 p)
    ∀ p ∈ D,
      |loc4R t₀ δ X.1 p-loc4R t₀ δ Y.1 p| ≤ (δ/2)*K ∧
      |partialU D (loc4R t₀ δ X.1) p-partialU D (loc4R t₀ δ Y.1) p| ≤ K ∧
      |partialV D (loc4R t₀ δ X.1) p-partialV D (loc4R t₀ δ Y.1) p| ≤ K := by
  dsimp only
  let D := deltaJ t₀ δ
  let d := fun p => X.1 p-Y.1 p
  let K := fieldOrderNorm 2 D d
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hd : ContDiffOn ℝ 3 d D := hX.1.sub hY.1
  have hd2 : ContDiffOn ℝ 2 d D := hd.of_le (by norm_num)
  have hK : 0 ≤ K := fieldOrderNorm_nonneg _ _ _
  have hbound : ∀ a b : ℕ, a+b=2 → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] d) p| ≤ K := by
    intro a b hab p hp
    have hdab : ContDiffOn ℝ (a+b : ℕ) d D := hd2.of_le (by exact_mod_cast hab.le)
    obtain ⟨w,_hw,he⟩ := mixed_word hu a b hdab
    have he' := he hp
    dsimp only at he'
    rw [← he']
    have hb := abs_fieldPartial_le_orderNorm (isCompact_deltaJ t₀ δ) hu hdab hp w
    simpa only [hab,K] using hb
  have hRbound := (loc4Prod_R t₀ hδ 2 hd).2 1 (by decide) K hbound
  have hRX := (ctxRepr_radiusFactor hδ hX).1
  have hRY := (ctxRepr_radiusFactor hδ hY).1
  have hReq := gtCt14Uniqueness_factorDifference_eq hδ hX hY
  have hUeq := partialU_sub hu (hRX.differentiableOn two_ne_zero) (hRY.differentiableOn two_ne_zero)
  have hVeq := partialV_sub hu (hRX.differentiableOn two_ne_zero) (hRY.differentiableOn two_ne_zero)
  have hRdU : ∀ p ∈ D, partialU D (loc4R t₀ δ d) p =
      partialU D (loc4R t₀ δ X.1) p-partialU D (loc4R t₀ δ Y.1) p :=
    fun p hp => (partialU_congr hReq hp).trans (hUeq hp)
  have hRdV : ∀ p ∈ D, partialV D (loc4R t₀ δ d) p =
      partialV D (loc4R t₀ δ X.1) p-partialV D (loc4R t₀ δ Y.1) p :=
    fun p hp => (partialV_congr hReq hp).trans (hVeq hp)
  intro p hp
  have hfirst : ∀ q ∈ D, |partialU D d q| ≤ (δ/2)*K := by
    intro q hq
    exact ((gtCt14Uniqueness_radiusDifferenceFirst hδ hX hY q hq).1).trans
      (mul_le_mul_of_nonneg_right hq.2.1 hK)
  have hRval : |loc4R t₀ δ d p| ≤ (δ/2)*K := by
    rw [loc4R_eq_avgI]
    exact abs_avgI_le (rhoStar_deltaJ t₀ δ) 0 hfirst hp
  have hbU := hRbound 1 0 rfl p hp
  have hbV := hRbound 0 1 rfl p hp
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hbU hbV
  change |loc4R t₀ δ X.1 p-loc4R t₀ δ Y.1 p| ≤ (δ/2)*K ∧
    |partialU D (loc4R t₀ δ X.1) p-partialU D (loc4R t₀ δ Y.1) p| ≤ K ∧
    |partialV D (loc4R t₀ δ X.1) p-partialV D (loc4R t₀ δ Y.1) p| ≤ K
  have hReq' : loc4R t₀ δ d p=loc4R t₀ δ X.1 p-loc4R t₀ δ Y.1 p := hReq hp
  change |partialU D (loc4R t₀ δ d) p| ≤ K at hbU
  change |partialV D (loc4R t₀ δ d) p| ≤ K at hbV
  rw [hReq'] at hRval
  rw [hRdU p hp] at hbU
  rw [hRdV p hp] at hbV
  exact ⟨hRval,hbU,hbV⟩
/-- Graph node GT-CT-14#uniqueness: the first differences of either scalar component are bounded by their actual within-domain first-order difference seminorm. -/
theorem gtCt14Uniqueness_firstDifference {t₀ δ : ℝ} (hδ : 0 < δ) {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ)) (hg : ContDiffOn ℝ 1 g (deltaJ t₀ δ)) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) : |partialU (deltaJ t₀ δ) f p-partialU (deltaJ t₀ δ) g p| ≤ fieldOrderNorm 1 (deltaJ t₀ δ) (fun q => f q-g q) ∧ |partialV (deltaJ t₀ δ) f p-partialV (deltaJ t₀ δ) g p| ≤ fieldOrderNorm 1 (deltaJ t₀ δ) (fun q => f q-g q) := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hd := hf.sub hg
  have hbU := abs_fieldPartial_le_orderNorm (isCompact_deltaJ t₀ δ) hu hd hp (fun _ => 0)
  have hbV := abs_fieldPartial_le_orderNorm (isCompact_deltaJ t₀ δ) hu hd hp (fun _ => 1)
  rw [fieldPartial_rho hu 1 hd hp] at hbU
  rw [fieldPartial_t hu 1 hd hp] at hbV
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hbU hbV
  have heU := partialU_sub hu (hf.differentiableOn one_ne_zero) (hg.differentiableOn one_ne_zero) hp
  have heV := partialV_sub hu (hf.differentiableOn one_ne_zero) (hg.differentiableOn one_ne_zero) hp
  change partialU _ (fun q => f q-g q) p=partialU _ f p-partialU _ g p at heU
  change partialV _ (fun q => f q-g q) p=partialV _ f p-partialV _ g p at heV
  rw [heU] at hbU
  rw [heV] at hbV
  exact ⟨hbU,hbV⟩
/-- Graph node GT-CT-14#uniqueness: product differences split into one difference in each factor. -/
theorem gtCt14Uniqueness_productDifference (a b c d : ℝ) : |a*b-c*d| ≤ |a| * |b-d|+|d| * |a-c| := by
  have he : a*b-c*d=a*(b-d)+(a-c)*d := by ring
  rw [he]
  calc _ ≤ |a*(b-d)|+|(a-c)*d| := abs_add_le _ _
    _ = _ := by rw [abs_mul,abs_mul]; ring
/-- Graph node GT-CT-14#uniqueness: positive reciprocal differences have the exact algebraic denominator bound. -/
theorem gtCt14Uniqueness_inverseDifference {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : |A⁻¹-B⁻¹|=A⁻¹*B⁻¹*|A-B| := by
  have he : A⁻¹-B⁻¹=(B-A)*(A⁻¹*B⁻¹) := by field_simp
  rw [he,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hA),abs_of_pos (inv_pos.mpr hB),abs_sub_comm]
  ring
/-- Graph node GT-CT-14#uniqueness: the scalar-source comparison is Lipschitz in the radius factor C¹ jet and the scalar C¹ jet. All coefficients remain explicit for later compactness bounds. -/
theorem gtCt14Uniqueness_scalarAlgebra {A B u v x y a b c d K L τ : ℝ} (hA : 0 < A) (hB : 0 < B) (hK : 0 ≤ K) (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hAB : |A-B| ≤ τ*K) (hu : |u-x| ≤ K) (hv : |v-y| ≤ K) (ha : |a-c| ≤ L) (hb : |b-d| ≤ L) : |A⁻¹*(-u*a+v*b)-B⁻¹*(-x*c+y*d)| ≤ (A⁻¹*(|u|+|v|+|c|+|d|)+A⁻¹*B⁻¹*|-x*c+y*d| * τ)*(K+L) := by
  have hAi : 0 ≤ A⁻¹ := (inv_pos.mpr hA).le
  have hBi : 0 ≤ B⁻¹ := (inv_pos.mpr hB).le
  have hW : |(-u*a+v*b)-(-x*c+y*d)| ≤ (|u|+|v|)*L+(|c|+|d|)*K := by
    have he : (-u*a+v*b)-(-x*c+y*d)=-(u*a-x*c)+(v*b-y*d) := by ring
    rw [he]
    calc _ ≤ |u*a-x*c|+|v*b-y*d| := by simpa only [abs_neg] using abs_add_le (-(u*a-x*c)) (v*b-y*d)
      _ ≤ (|u| * |a-c|+|c| * |u-x|)+(|v| * |b-d|+|d| * |v-y|) :=
        add_le_add (gtCt14Uniqueness_productDifference u a x c) (gtCt14Uniqueness_productDifference v b y d)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left ha (abs_nonneg u),
        mul_le_mul_of_nonneg_left hu (abs_nonneg c),mul_le_mul_of_nonneg_left hb (abs_nonneg v),
        mul_le_mul_of_nonneg_left hv (abs_nonneg d)]
  let C₁ := A⁻¹*(|u|+|v|)
  let C₂ := A⁻¹*(|c|+|d|)+A⁻¹*B⁻¹*|-x*c+y*d| * τ
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  calc _ ≤ |A⁻¹| * |(-u*a+v*b)-(-x*c+y*d)|+|-x*c+y*d| * |A⁻¹-B⁻¹| :=
      gtCt14Uniqueness_productDifference _ _ _ _
    _ = A⁻¹*|(-u*a+v*b)-(-x*c+y*d)|+|-x*c+y*d| * (A⁻¹*B⁻¹*|A-B|) := by
      rw [abs_of_pos (inv_pos.mpr hA),gtCt14Uniqueness_inverseDifference hA hB]
    _ ≤ A⁻¹*((|u|+|v|)*L+(|c|+|d|)*K)+|-x*c+y*d| * (A⁻¹*B⁻¹*(τ*K)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hW hAi)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAB (mul_nonneg hAi hBi)) (abs_nonneg _))
    _ = C₂*K+C₁*L := by dsimp only [C₁,C₂]; ring
    _ ≤ (C₁+C₂)*(K+L) := by nlinarith [mul_nonneg hC₁ hK,mul_nonneg hC₂ hL]
    _ = _ := by dsimp only [C₁,C₂]; ring
/-- (the difference comparison of step 5): an explicit continuous coefficient controlling the nonlinear scalar source in the low-order difference jets. Its inverse factors are legitimate by r>0 and RC. -/
noncomputable def scalarComparisonCoefficient (t₀ δ : ℝ)
    (X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ :=
  let D := deltaJ t₀ δ
  let R := loc4R t₀ δ X.1
  let T := loc4R t₀ δ Y.1
  (R p)⁻¹*(|partialU D R p|+|partialV D R p|+|partialU D Y.2.2 p|+|partialV D Y.2.2 p|)+
    (R p)⁻¹*(T p)⁻¹*|-partialU D T p*partialU D Y.2.2 p+
      partialV D T p*partialV D Y.2.2 p| * (δ/2)
/-- Graph node GT-CT-14#uniqueness: the explicit scalar-source comparison coefficient is continuous on the original closed triangle; compactness therefore supplies its finite global bound. -/
theorem gtCt14Uniqueness_comparisonCoefficientContinuous {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) : ContinuousOn (scalarComparisonCoefficient t₀ δ X Y) (deltaJ t₀ δ) := by
  let D := deltaJ t₀ δ
  obtain ⟨hR,_hRfac,hRpos⟩ := ctxRepr_radiusFactor hδ hX
  obtain ⟨hT,_hTfac,hTpos⟩ := ctxRepr_radiusFactor hδ hY
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hRU : ContinuousOn (partialU D (loc4R t₀ δ X.1)) D := (contDiffOn_dirD hu hR).continuousOn
  have hRV : ContinuousOn (partialV D (loc4R t₀ δ X.1)) D := (contDiffOn_dirD hu hR).continuousOn
  have hTU : ContinuousOn (partialU D (loc4R t₀ δ Y.1)) D := (contDiffOn_dirD hu hT).continuousOn
  have hTV : ContinuousOn (partialV D (loc4R t₀ δ Y.1)) D := (contDiffOn_dirD hu hT).continuousOn
  have hφU : ContinuousOn (partialU D Y.2.2) D := (contDiffOn_dirD hu hY.2.2.1).continuousOn
  have hφV : ContinuousOn (partialV D Y.2.2) D := (contDiffOn_dirD hu hY.2.2.1).continuousOn
  have hRi := hR.continuousOn.inv₀ (fun p hp => (hRpos p hp).ne')
  have hTi := hT.continuousOn.inv₀ (fun p hp => (hTpos p hp).ne')
  exact (hRi.mul (((hRU.abs.add hRV.abs).add hφU.abs).add hφV.abs)).add
    ((((hRi.mul hTi).mul (((hTU.neg.mul hφU).add (hTV.mul hφV)).abs)).mul continuousOn_const))
/-- Graph node GT-CT-14#uniqueness: for two arbitrary source solutions, the nonlinear scalar-source difference is bounded by a finite coefficient times the C² radius and C¹ scalar difference jets. The coefficient is chosen after the solutions; there is no extra bound hypothesis. -/
theorem gtCt14Uniqueness_scalarSourceDifference {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) : ∃ C : ℝ, C=SideS.sideC0Norm t₀ δ (scalarComparisonCoefficient t₀ δ X Y) ∧ 0 ≤ C ∧ ∀ p ∈ deltaJ t₀ δ, |scalarSource t₀ δ X p-scalarSource t₀ δ Y p| ≤ C*(fieldOrderNorm 2 (deltaJ t₀ δ) (fun q => X.1 q-Y.1 q)+ fieldOrderNorm 1 (deltaJ t₀ δ) (fun q => X.2.2 q-Y.2.2 q)) := by
  let D := deltaJ t₀ δ
  let Kr := fieldOrderNorm 2 D (fun q => X.1 q-Y.1 q)
  let Kφ := fieldOrderNorm 1 D (fun q => X.2.2 q-Y.2.2 q)
  let C := SideS.sideC0Norm t₀ δ (scalarComparisonCoefficient t₀ δ X Y)
  have hcont := gtCt14Uniqueness_comparisonCoefficientContinuous hδ hX hY
  have hKr : 0 ≤ Kr := fieldOrderNorm_nonneg _ _ _
  have hKφ : 0 ≤ Kφ := fieldOrderNorm_nonneg _ _ _
  refine ⟨C,rfl,?_,?_⟩
  · exact (abs_nonneg _).trans (SideS.abs_le_sideC0Norm hcont
      (show (0,t₀) ∈ sideTriangle t₀ δ from ⟨le_rfl,by linarith,by simp,by simp; linarith⟩))
  · intro p hp
    have hRb := gtCt14Uniqueness_factorDifferenceBounds hδ hX hY p hp
    have hφb := gtCt14Uniqueness_firstDifference hδ
      (hX.2.2.1.of_le (by norm_num)) (hY.2.2.1.of_le (by norm_num)) hp
    have hRp := (ctxRepr_radiusFactor hδ hX).2.2 p hp
    have hTp := (ctxRepr_radiusFactor hδ hY).2.2 p hp
    have hb := gtCt14Uniqueness_scalarAlgebra hRp hTp hKr hKφ (show 0 ≤ δ/2 by linarith)
      hRb.1 hRb.2.1 hRb.2.2 hφb.1 hφb.2
    change |scalarSource t₀ δ X p-scalarSource t₀ δ Y p| ≤
      scalarComparisonCoefficient t₀ δ X Y p*(Kr+Kφ) at hb
    have hc : scalarComparisonCoefficient t₀ δ X Y p ≤ C :=
      (le_abs_self _).trans (SideS.abs_le_sideC0Norm hcont hp)
    exact hb.trans (mul_le_mul_of_nonneg_right hc (add_nonneg hKr hKφ))
/-- Graph node GT-CT-14#uniqueness: common centre values force the value difference to gain rho against the first within-domain difference seminorm. -/
theorem gtCt14Uniqueness_zeroCentreDifference {t₀ δ : ℝ} (hδ : 0 < δ) {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ)) (hg : ContDiffOn ℝ 1 g (deltaJ t₀ δ)) (hc : ∀ t, (0,t) ∈ deltaJ t₀ δ → f (0,t)=g (0,t)) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) : |f p-g p| ≤ p.1*fieldOrderNorm 1 (deltaJ t₀ δ) (fun q => f q-g q) := by
  let D := deltaJ t₀ δ
  let d := fun q => f q-g q
  let K := fieldOrderNorm 1 D d
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hd : ContDiffOn ℝ 1 d D := hf.sub hg
  have he := radial_primitive hδ hd (fun t ht => sub_eq_zero.mpr (hc t ht)) hp
  have hbound : ∀ q ∈ D, |partialU D d q| ≤ K := by
    intro q hq
    have hb := abs_fieldPartial_le_orderNorm (isCompact_deltaJ t₀ δ) hu hd hq (fun _ => 0)
    rw [fieldPartial_rho hu 1 hd hq] at hb
    simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using hb
  change |d p| ≤ p.1*K
  change d p=p.1*avgI 0 (partialU D d) p at he
  rw [he,abs_mul,abs_of_nonneg hp.1]
  exact mul_le_mul_of_nonneg_left (abs_avgI_le (rhoStar_deltaJ t₀ δ) 0 hbound hp) hp.1
/-- Graph node GT-CT-14#uniqueness: the elementary square-difference bound used for the lapse source. -/
theorem gtCt14Uniqueness_squareDifference (a b : ℝ) : |a^2-b^2| ≤ (|a|+|b|)*|a-b| := by
  have he := gtCt14Uniqueness_productDifference a a b b
  simpa only [pow_two,add_mul] using he
/-- Graph node GT-CT-14#uniqueness: the lapse-source comparison in real jet variables, including the exponential term with its explicit Lipschitz coefficient. -/
theorem gtCt14Uniqueness_lapseAlgebra {Λ A B a b c d K L τ : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hAB : |A-B| ≤ τ*K) (ha : |a-c| ≤ L) (hb : |b-d| ≤ L) : |(a^2-b^2+2*|Λ| * Real.exp A)-(c^2-d^2+2*|Λ| * Real.exp B)| ≤ (|a|+|c|+|b|+|d|+2*|Λ| * Real.exp (|A|+|B|)*τ)*(K+L) := by
  have hexp := Goursat.abs_exp_sub_exp_le
    (show |A| ≤ |A|+|B| by linarith [abs_nonneg B])
    (show |B| ≤ |A|+|B| by linarith [abs_nonneg A])
  have he : (a^2-b^2+2*|Λ| * Real.exp A)-(c^2-d^2+2*|Λ| * Real.exp B)=
      (a^2-c^2)-(b^2-d^2)+2*|Λ| * (Real.exp A-Real.exp B) := by ring
  rw [he]
  have htri : |(a^2-c^2)-(b^2-d^2)+2*|Λ| * (Real.exp A-Real.exp B)| ≤
      |a^2-c^2|+|b^2-d^2|+2*|Λ| * |Real.exp A-Real.exp B| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_abs]
    exact add_le_add (abs_sub _ _) le_rfl
  have h0 := (gtCt14Uniqueness_squareDifference a c).trans
    (mul_le_mul_of_nonneg_left ha (by positivity))
  have h1 := (gtCt14Uniqueness_squareDifference b d).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  have h2 := hexp.trans (mul_le_mul_of_nonneg_left hAB (Real.exp_pos _).le)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*|Λ| by positivity)
  have hcross0 : 0 ≤ (|a|+|c|+|b|+|d|)*K := by positivity
  have hcross1 : 0 ≤ (2*|Λ| * Real.exp (|A|+|B|)*τ)*L := by positivity
  nlinarith [htri,h0,h1,h3]
/--: an explicit coefficient for the lapse-source comparison, formed from continuous jets of the two solutions. -/
noncomputable def lapseComparisonCoefficient (Λ t₀ δ : ℝ)
    (X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ :=
  |partialV (deltaJ t₀ δ) X.2.2 p|+|partialV (deltaJ t₀ δ) Y.2.2 p|+
    |partialU (deltaJ t₀ δ) X.2.2 p|+|partialU (deltaJ t₀ δ) Y.2.2 p|+
    2*|Λ| * Real.exp (|X.2.1 p|+|Y.2.1 p|)*(δ/2)
/-- Graph node GT-CT-14#uniqueness: for two arbitrary source solutions, the lapse-source difference is bounded by a finite coefficient times the C¹ lapse and scalar difference seminorms. -/
theorem gtCt14Uniqueness_lapseSourceDifference {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) : ∃ C : ℝ, C=SideS.sideC0Norm t₀ δ (lapseComparisonCoefficient Λ t₀ δ X Y) ∧ 0 ≤ C ∧ ∀ p ∈ deltaJ t₀ δ, |lapseSource Λ t₀ δ X p-lapseSource Λ t₀ δ Y p| ≤ C*(fieldOrderNorm 1 (deltaJ t₀ δ) (fun q => X.2.1 q-Y.2.1 q)+ fieldOrderNorm 1 (deltaJ t₀ δ) (fun q => X.2.2 q-Y.2.2 q)) := by
  let D := deltaJ t₀ δ
  let Kω := fieldOrderNorm 1 D (fun q => X.2.1 q-Y.2.1 q)
  let Kφ := fieldOrderNorm 1 D (fun q => X.2.2 q-Y.2.2 q)
  let C := SideS.sideC0Norm t₀ δ (lapseComparisonCoefficient Λ t₀ δ X Y)
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hxU : ContinuousOn (partialU D X.2.2) D := (contDiffOn_dirD hu hX.2.2.1).continuousOn
  have hxV : ContinuousOn (partialV D X.2.2) D := (contDiffOn_dirD hu hX.2.2.1).continuousOn
  have hyU : ContinuousOn (partialU D Y.2.2) D := (contDiffOn_dirD hu hY.2.2.1).continuousOn
  have hyV : ContinuousOn (partialV D Y.2.2) D := (contDiffOn_dirD hu hY.2.2.1).continuousOn
  have hcoef : ContinuousOn (lapseComparisonCoefficient Λ t₀ δ X Y) D :=
    (((hxV.abs.add hyV.abs).add hxU.abs).add hyU.abs).add
      ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (hX.2.1.continuousOn.abs.add hY.2.1.continuousOn.abs))).mul continuousOn_const)
  have hKω : 0 ≤ Kω := fieldOrderNorm_nonneg _ _ _
  have hKφ : 0 ≤ Kφ := fieldOrderNorm_nonneg _ _ _
  have hcX := hX.2.2.2.2.2.2.2
  have hcY := hY.2.2.2.2.2.2.2
  refine ⟨C,rfl,?_,?_⟩
  · exact (abs_nonneg _).trans (SideS.abs_le_sideC0Norm hcoef
      (show (0,t₀) ∈ sideTriangle t₀ δ from ⟨le_rfl,by linarith,by simp,by simp; linarith⟩))
  · intro p hp
    have hωb := gtCt14Uniqueness_zeroCentreDifference hδ
      (hX.2.1.of_le (by norm_num)) (hY.2.1.of_le (by norm_num))
      (fun t ht => (hcX (0,t) ⟨ht,rfl⟩).2.2.1.trans ((hcY (0,t) ⟨ht,rfl⟩).2.2.1.symm)) hp
    have hωb' : |X.2.1 p-Y.2.1 p| ≤ (δ/2)*Kω :=
      hωb.trans (mul_le_mul_of_nonneg_right hp.2.1 hKω)
    have hφb := gtCt14Uniqueness_firstDifference hδ
      (hX.2.2.1.of_le (by norm_num)) (hY.2.2.1.of_le (by norm_num)) hp
    have hb := gtCt14Uniqueness_lapseAlgebra (Λ := Λ) hKω hKφ (show 0 ≤ δ/2 by linarith)
      hωb' hφb.2 hφb.1
    change |lapseSource Λ t₀ δ X p-lapseSource Λ t₀ δ Y p| ≤
      lapseComparisonCoefficient Λ t₀ δ X Y p*(Kω+Kφ) at hb
    have hc : lapseComparisonCoefficient Λ t₀ δ X Y p ≤ C :=
      (le_abs_self _).trans (SideS.abs_le_sideC0Norm hcoef hp)
    exact hb.trans (mul_le_mul_of_nonneg_right hc (add_nonneg hKω hKφ))
/-- Graph node GT-CT-14#uniqueness: the radius value difference gains rho squared against its second-order norm. -/
theorem gtCt14Uniqueness_radiusDifferenceValue {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) : |X.1 p-Y.1 p| ≤ p.1^2*fieldOrderNorm 2 (deltaJ t₀ δ) (fun q => X.1 q-Y.1 q) := by
  let D := deltaJ t₀ δ
  let d := fun q => X.1 q-Y.1 q
  let K := fieldOrderNorm 2 D d
  have hK : 0 ≤ K := fieldOrderNorm_nonneg _ _ _
  have hcX := hX.2.2.2.2.2.2.2
  have hcY := hY.2.2.2.2.2.2.2
  have hd : ContDiffOn ℝ 1 d D := (hX.1.sub hY.1).of_le (by norm_num)
  have he := radial_primitive hδ hd (fun t ht => sub_eq_zero.mpr
    ((hcX (0,t) ⟨ht,rfl⟩).1.trans ((hcY (0,t) ⟨ht,rfl⟩).1.symm))) hp
  have hb : |avgI 0 (partialU D d) p| ≤ p.1*K := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (C := p.1*K) (f := fun s => partialU D d (scaleRho s p)) (fun s hs => by
        have hs' := mem_Icc_of_mem_uIoc hs
        have hsp := rhoStar_deltaJ t₀ δ p hp s hs'
        have hv := (gtCt14Uniqueness_radiusDifferenceFirst hδ hX hY (scaleRho s p) hsp).1
        change |partialU D d (scaleRho s p)| ≤ s*p.1*K at hv
        simpa only [Real.norm_eq_abs] using hv.trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp.1 hs'.2) hK))
    simpa only [avgI,pow_zero,one_mul,sub_zero,abs_one,mul_one,Real.norm_eq_abs] using hh
  change d p=p.1*avgI 0 (partialU D d) p at he
  change |d p| ≤ p.1^2*K
  rw [he,abs_mul,abs_of_nonneg hp.1]
  nlinarith [mul_le_mul_of_nonneg_left hb hp.1]
/-- Graph node GT-CT-14#uniqueness: the differentiated radius source has its expected product form for every within-domain direction. -/
theorem gtCt14Uniqueness_radiusSourceDerivative {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) (e : ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) : dirD (deltaJ t₀ δ) e (radiusSource Λ X) p = 2*|Λ| * Real.exp (X.2.1 p)*(dirD (deltaJ t₀ δ) e X.1 p+ X.1 p*dirD (deltaJ t₀ δ) e X.2.1 p) := by
  have hr := (hX.1.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have hw := (hX.2.1.differentiableOn two_ne_zero p hp).hasFDerivWithinAt
  have hd := ((hw.exp.const_mul (2*|Λ|)).mul hr).fderivWithin
    (uniqueDiffOn_deltaJ t₀ hδ p hp)
  change fderivWithin ℝ (radiusSource Λ X) (deltaJ t₀ δ) p = _ at hd
  change fderivWithin ℝ (radiusSource Λ X) (deltaJ t₀ δ) p e = _
  rw [hd]
  simp only [add_apply,smul_apply,smul_eq_mul,dirD]
  ring
/-- Graph node GT-CT-14#uniqueness: the radius-source product and its directional derivative gain respectively rho squared and rho in the low-order difference norm. -/
theorem gtCt14Uniqueness_radiusAlgebra {A B r s dr ds dw dz R S Dr Dw E ρ τ K L : ℝ} (hρ : 0 ≤ ρ) (hρτ : ρ ≤ τ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hR : 0 ≤ R) (hS : 0 ≤ S) (hDr : 0 ≤ Dr) (hDw : 0 ≤ Dw) (hE : 0 ≤ E) (hr : |r| ≤ ρ*R) (hs : |s| ≤ ρ*S) (hrs : |r-s| ≤ ρ^2*K) (hdr : |dr-ds| ≤ ρ*K) (hdw : |dw-dz| ≤ L) (hds : |ds| ≤ Dr) (hdz : |dz| ≤ Dw) (he : |Real.exp A-Real.exp B| ≤ E*ρ*L) : |Real.exp A*r-Real.exp B*s| ≤ ρ^2*(Real.exp A+S*E)*(K+L) ∧ |Real.exp A*(dr+r*dw)-Real.exp B*(ds+s*dz)| ≤ ρ*(Real.exp A*(1+τ*Dw)+Real.exp A*R+Dr*E+τ*S*Dw*E)*(K+L) := by
  have hτ : 0 ≤ τ := hρ.trans hρτ
  have hx : 0 ≤ Real.exp A := (Real.exp_pos _).le
  constructor
  · have hb := gtCt14Uniqueness_productDifference (Real.exp A) r (Real.exp B) s
    rw [abs_of_pos (Real.exp_pos A)] at hb
    have hb' : |Real.exp A*r-Real.exp B*s| ≤ Real.exp A*(ρ^2*K)+(ρ*S)*(E*ρ*L) :=
      hb.trans (add_le_add (mul_le_mul_of_nonneg_left hrs hx)
        (mul_le_mul hs he (abs_nonneg _) (by positivity)))
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ρ) hx) hL,
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ρ) hS) hE) hK]
  · have hprod : |r*dw-s*dz| ≤ (ρ*R)*L+Dw*(ρ^2*K) :=
      (gtCt14Uniqueness_productDifference r dw s dz).trans
        (add_le_add (mul_le_mul hr hdw (abs_nonneg _) (by positivity))
          (mul_le_mul hdz hrs (abs_nonneg _) hDw))
    have hi : |(dr+r*dw)-(ds+s*dz)| ≤ ρ*K+(ρ*R)*L+Dw*(ρ^2*K) := by
      have heq : (dr+r*dw)-(ds+s*dz)=(dr-ds)+(r*dw-s*dz) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by linarith)
    have hj : |ds+s*dz| ≤ Dr+(ρ*S)*Dw := by
      refine (abs_add_le _ _).trans (add_le_add hds ?_)
      rw [abs_mul]
      exact mul_le_mul hs hdz (abs_nonneg _) (by positivity)
    have hd := gtCt14Uniqueness_productDifference (Real.exp A) (dr+r*dw) (Real.exp B) (ds+s*dz)
    rw [abs_of_pos (Real.exp_pos A)] at hd
    calc _ ≤ Real.exp A*(ρ*K+(ρ*R)*L+Dw*(ρ^2*K))+(Dr+(ρ*S)*Dw)*(E*ρ*L) :=
        hd.trans (add_le_add (mul_le_mul_of_nonneg_left hi hx)
          (mul_le_mul hj he (abs_nonneg _) (by positivity)))
      _ = ρ*((Real.exp A*(1+ρ*Dw))*K+(Real.exp A*R+Dr*E+ρ*S*Dw*E)*L) := by ring
      _ ≤ ρ*((Real.exp A*(1+τ*Dw))*K+(Real.exp A*R+Dr*E+τ*S*Dw*E)*L) := by gcongr
      _ ≤ _ := by
        have hcross0 : 0 ≤ (Real.exp A*(1+τ*Dw))*L := by positivity
        have hcross1 : 0 ≤ (Real.exp A*R+Dr*E+τ*S*Dw*E)*K := by positivity
        have hh : (Real.exp A*(1+τ*Dw))*K+(Real.exp A*R+Dr*E+τ*S*Dw*E)*L ≤
            (Real.exp A*(1+τ*Dw)+Real.exp A*R+Dr*E+τ*S*Dw*E)*(K+L) := by
          nlinarith [hcross0,hcross1]
        convert mul_le_mul_of_nonneg_left hh hρ using 1
        ring
/--: an explicit continuous coefficient for the radius source and its first derivatives in the low-order comparison. -/
noncomputable def radiusComparisonCoefficient (Λ t₀ δ : ℝ)
    (X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ :=
  let D := deltaJ t₀ δ
  let R := loc4R t₀ δ X.1 p
  let S := loc4R t₀ δ Y.1 p
  let Dr := |partialU D Y.1 p|+|partialV D Y.1 p|
  let Dw := |partialU D Y.2.1 p|+|partialV D Y.2.1 p|
  let E := Real.exp (|X.2.1 p|+|Y.2.1 p|)
  let e := Real.exp (X.2.1 p)
  2*|Λ| * ((e+S*E)+(e*(1+(δ/2)*Dw)+e*R+Dr*E+(δ/2)*S*Dw*E))
/-- Graph node GT-CT-14#uniqueness: the radius comparison coefficient is continuous on the original closed domain. -/
theorem gtCt14Uniqueness_radiusCoefficientContinuous {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) : ContinuousOn (radiusComparisonCoefficient Λ t₀ δ X Y) (deltaJ t₀ δ) := by
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hR := (ctxRepr_radiusFactor hδ hX).1.continuousOn
  have hS := (ctxRepr_radiusFactor hδ hY).1.continuousOn
  have hDr : ContinuousOn (fun p => |partialU D Y.1 p|+|partialV D Y.1 p|) D :=
    (contDiffOn_dirD (e := (1,0)) hu (hY.1.of_le (by norm_num) : ContDiffOn ℝ 2 Y.1 D)).continuousOn.abs.add
      (contDiffOn_dirD (e := (0,1)) hu (hY.1.of_le (by norm_num) : ContDiffOn ℝ 2 Y.1 D)).continuousOn.abs
  have hDw : ContinuousOn (fun p => |partialU D Y.2.1 p|+|partialV D Y.2.1 p|) D :=
    (contDiffOn_dirD (e := (1,0)) hu hY.2.1).continuousOn.abs.add
      (contDiffOn_dirD (e := (0,1)) hu hY.2.1).continuousOn.abs
  have hE := Real.continuous_exp.comp_continuousOn (hX.2.1.continuousOn.abs.add hY.2.1.continuousOn.abs)
  have he := Real.continuous_exp.comp_continuousOn hX.2.1.continuousOn
  exact continuousOn_const.mul ((he.add (hS.mul hE)).add
    ((((he.mul (continuousOn_const.add (continuousOn_const.mul hDw))).add (he.mul hR)).add
      (hDr.mul hE)).add (((continuousOn_const.mul hS).mul hDw).mul hE)))
/-- Graph node GT-CT-14#uniqueness: the radius-source difference gains rho squared, and both first partials gain rho, against the C² radius and C¹ lapse difference seminorms. The coefficient is derived from the two solutions and compactness, with no bound hypothesis. -/
theorem gtCt14Uniqueness_radiusSourceDifference {Λ t₀ δ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) :
    ∃ C : ℝ, C=SideS.sideC0Norm t₀ δ (radiusComparisonCoefficient Λ t₀ δ X Y) ∧ 0 ≤ C ∧ ∀ p ∈ deltaJ t₀ δ,
      let K := fieldOrderNorm 2 (deltaJ t₀ δ) (fun q => X.1 q-Y.1 q)+
        fieldOrderNorm 1 (deltaJ t₀ δ) (fun q => X.2.1 q-Y.2.1 q)
      |radiusSource Λ X p-radiusSource Λ Y p| ≤ p.1^2*C*K ∧
      |partialU (deltaJ t₀ δ) (radiusSource Λ X) p-partialU (deltaJ t₀ δ) (radiusSource Λ Y) p| ≤ p.1*C*K ∧
      |partialV (deltaJ t₀ δ) (radiusSource Λ X) p-partialV (deltaJ t₀ δ) (radiusSource Λ Y) p| ≤ p.1*C*K := by
  let D := deltaJ t₀ δ
  let Kr := fieldOrderNorm 2 D (fun q => X.1 q-Y.1 q)
  let Kw := fieldOrderNorm 1 D (fun q => X.2.1 q-Y.2.1 q)
  let C := SideS.sideC0Norm t₀ δ (radiusComparisonCoefficient Λ t₀ δ X Y)
  have hcont := gtCt14Uniqueness_radiusCoefficientContinuous hδ hX hY
  have hKr : 0 ≤ Kr := fieldOrderNorm_nonneg _ _ _
  have hKw : 0 ≤ Kw := fieldOrderNorm_nonneg _ _ _
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨_hR,hRX,hRpos⟩ := ctxRepr_radiusFactor hδ hX
  obtain ⟨_hS,hRY,hSpos⟩ := ctxRepr_radiusFactor hδ hY
  have hcX := hX.2.2.2.2.2.2.2
  have hcY := hY.2.2.2.2.2.2.2
  refine ⟨C,rfl,?_,?_⟩
  · exact (abs_nonneg _).trans (SideS.abs_le_sideC0Norm hcont
      (show (0,t₀) ∈ sideTriangle t₀ δ from ⟨le_rfl,by linarith,by simp,by simp; linarith⟩))
  · intro p hp
    dsimp only
    let R := loc4R t₀ δ X.1 p
    let S := loc4R t₀ δ Y.1 p
    let Dr := |partialU D Y.1 p|+|partialV D Y.1 p|
    let Dw := |partialU D Y.2.1 p|+|partialV D Y.2.1 p|
    let E := Real.exp (|X.2.1 p|+|Y.2.1 p|)
    let e := Real.exp (X.2.1 p)
    let G := e*(1+(δ/2)*Dw)+e*R+Dr*E+(δ/2)*S*Dw*E
    let CV := 2*|Λ| * (e+S*E)
    let CG := 2*|Λ| * G
    have hRp : 0 < R := hRpos p hp
    have hSp : 0 < S := hSpos p hp
    have hDr : 0 ≤ Dr := by dsimp only [Dr]; positivity
    have hDw : 0 ≤ Dw := by dsimp only [Dw]; positivity
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hCV : 0 ≤ CV := by dsimp only [CV,e]; positivity
    have hCG : 0 ≤ CG := by dsimp only [CG,G,e]; positivity
    have hcoef : radiusComparisonCoefficient Λ t₀ δ X Y p=CV+CG := by
      dsimp only [radiusComparisonCoefficient,CV,CG,G,R,S,Dr,Dw,E,e,D]
      ring
    have hCpt : CV+CG ≤ C := by
      rw [← hcoef]
      exact (le_abs_self _).trans (SideS.abs_le_sideC0Norm hcont hp)
    have hCv : CV ≤ C := by linarith
    have hCg : CG ≤ C := by linarith
    have hrx : |X.1 p| ≤ p.1*R := by
      rw [hRX hp,abs_mul,abs_of_nonneg hp.1,abs_of_pos hRp]
    have hry : |Y.1 p| ≤ p.1*S := by
      rw [hRY hp,abs_mul,abs_of_nonneg hp.1,abs_of_pos hSp]
    have hrval := gtCt14Uniqueness_radiusDifferenceValue hδ hX hY hp
    have hrfirst := gtCt14Uniqueness_radiusDifferenceFirst hδ hX hY p hp
    have hrU := hrfirst.1
    have hrV := hrfirst.2
    have heU := partialU_sub hu (hX.1.differentiableOn (by norm_num)) (hY.1.differentiableOn (by norm_num)) hp
    have heV := partialV_sub hu (hX.1.differentiableOn (by norm_num)) (hY.1.differentiableOn (by norm_num)) hp
    change partialU D (fun q => X.1 q-Y.1 q) p=partialU D X.1 p-partialU D Y.1 p at heU
    change partialV D (fun q => X.1 q-Y.1 q) p=partialV D X.1 p-partialV D Y.1 p at heV
    change |partialU D (fun q => X.1 q-Y.1 q) p| ≤ p.1*Kr at hrU
    change |partialV D (fun q => X.1 q-Y.1 q) p| ≤ p.1*Kr at hrV
    rw [heU] at hrU
    rw [heV] at hrV
    have hwfirst := gtCt14Uniqueness_firstDifference hδ
      (hX.2.1.of_le (by norm_num)) (hY.2.1.of_le (by norm_num)) hp
    have hwval := gtCt14Uniqueness_zeroCentreDifference hδ
      (hX.2.1.of_le (by norm_num)) (hY.2.1.of_le (by norm_num))
      (fun t ht => (hcX (0,t) ⟨ht,rfl⟩).2.2.1.trans ((hcY (0,t) ⟨ht,rfl⟩).2.2.1.symm)) hp
    have hexp0 := Goursat.abs_exp_sub_exp_le
      (show |X.2.1 p| ≤ |X.2.1 p|+|Y.2.1 p| by linarith [abs_nonneg (Y.2.1 p)])
      (show |Y.2.1 p| ≤ |X.2.1 p|+|Y.2.1 p| by linarith [abs_nonneg (X.2.1 p)])
    have hexp : |Real.exp (X.2.1 p)-Real.exp (Y.2.1 p)| ≤ E*p.1*Kw := by
      convert hexp0.trans (mul_le_mul_of_nonneg_left hwval hE) using 1
      ring
    have hbU := gtCt14Uniqueness_radiusAlgebra (Dr := Dr) (Dw := Dw) hp.1 hp.2.1 hKr hKw
      hRp.le hSp.le hDr hDw hE hrx hry hrval hrU hwfirst.1 (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_right (abs_nonneg _)) hexp
    have hbV := gtCt14Uniqueness_radiusAlgebra (Dr := Dr) (Dw := Dw) hp.1 hp.2.1 hKr hKw
      hRp.le hSp.le hDr hDw hE hrx hry hrval hrV hwfirst.2 (le_add_of_nonneg_left (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _)) hexp
    have hv : |radiusSource Λ X p-radiusSource Λ Y p| ≤ p.1^2*CV*(Kr+Kw) := by
      have he : radiusSource Λ X p-radiusSource Λ Y p=
          2*|Λ| * (Real.exp (X.2.1 p)*X.1 p-Real.exp (Y.2.1 p)*Y.1 p) := by dsimp only [radiusSource]; ring
      rw [he,abs_mul,abs_of_nonneg (show 0 ≤ 2*|Λ| by positivity)]
      convert mul_le_mul_of_nonneg_left hbU.1 (show 0 ≤ 2*|Λ| by positivity) using 1
      dsimp only [CV,e]
      ring
    have hscale (v : ℝ × ℝ) : |dirD D v (radiusSource Λ X) p-dirD D v (radiusSource Λ Y) p|=
        2*|Λ| * |Real.exp (X.2.1 p)*(dirD D v X.1 p+X.1 p*dirD D v X.2.1 p)-
          Real.exp (Y.2.1 p)*(dirD D v Y.1 p+Y.1 p*dirD D v Y.2.1 p)| := by
      rw [gtCt14Uniqueness_radiusSourceDerivative hδ hX v hp,gtCt14Uniqueness_radiusSourceDerivative hδ hY v hp]
      rw [show 2*|Λ| * Real.exp (X.2.1 p)*(dirD D v X.1 p+X.1 p*dirD D v X.2.1 p)-
          2*|Λ| * Real.exp (Y.2.1 p)*(dirD D v Y.1 p+Y.1 p*dirD D v Y.2.1 p)=
          2*|Λ| * (Real.exp (X.2.1 p)*(dirD D v X.1 p+X.1 p*dirD D v X.2.1 p)-
          Real.exp (Y.2.1 p)*(dirD D v Y.1 p+Y.1 p*dirD D v Y.2.1 p)) by ring,
        abs_mul,abs_of_nonneg (show 0 ≤ 2*|Λ| by positivity)]
    have hgrad (v : ℝ × ℝ)
        (hb : |Real.exp (X.2.1 p)*(dirD D v X.1 p+X.1 p*dirD D v X.2.1 p)-
          Real.exp (Y.2.1 p)*(dirD D v Y.1 p+Y.1 p*dirD D v Y.2.1 p)| ≤ p.1*G*(Kr+Kw)) :
        |dirD D v (radiusSource Λ X) p-dirD D v (radiusSource Λ Y) p| ≤ p.1*CG*(Kr+Kw) := by
      rw [hscale]
      calc _ ≤ 2*|Λ| * (p.1*G*(Kr+Kw)) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by dsimp only [CG]; ring
    have hgu : |partialU D (radiusSource Λ X) p-partialU D (radiusSource Λ Y) p| ≤ p.1*CG*(Kr+Kw) :=
      hgrad (1,0) hbU.2
    have hgv : |partialV D (radiusSource Λ X) p-partialV D (radiusSource Λ Y) p| ≤ p.1*CG*(Kr+Kw) :=
      hgrad (0,1) hbV.2
    exact ⟨hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCv (sq_nonneg _)) (add_nonneg hKr hKw)),
      hgu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCg hp.1) (add_nonneg hKr hKw)),
      hgv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCg hp.1) (add_nonneg hKr hKw))⟩
/-- Graph node GT-CT-14#uniqueness (L.377–378): first within-domain partials agree after restriction to a uniquely differentiable subdomain. -/
theorem gtCt14Uniqueness_firstPartialRestriction {D E : Set (ℝ × ℝ)} (hsub : E ⊆ D) (hE : UniqueDiffOn ℝ E) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) {p : ℝ × ℝ} (hp : p ∈ E) : partialU E f p=partialU D f p ∧ partialV E f p=partialV D f p := by
  have he := fderivWithin_subset hsub (hE p hp) (hf.differentiableOn one_ne_zero p (hsub hp))
  exact ⟨congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) he,
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) he⟩
/-- Graph node GT-CT-14#uniqueness (L.377–378): the normalized radius and its first jet on a subtriangle are the restrictions of those on the original triangle; thus the comparison coefficients do not develop new inverse factors. -/
theorem gtCt14Uniqueness_factorRestriction {t₀ δ a η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hsub : deltaJ a η ⊆ deltaJ t₀ δ) {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (deltaJ t₀ δ)) : EqOn (loc4R a η r) (loc4R t₀ δ r) (deltaJ a η) ∧ EqOn (partialU (deltaJ a η) (loc4R a η r)) (partialU (deltaJ t₀ δ) (loc4R t₀ δ r)) (deltaJ a η) ∧ EqOn (partialV (deltaJ a η) (loc4R a η r)) (partialV (deltaJ t₀ δ) (loc4R t₀ δ r)) (deltaJ a η) := by
  have hE := uniqueDiffOn_deltaJ a hη
  have hR : ContDiffOn ℝ 1 (loc4R t₀ δ r) (deltaJ t₀ δ) :=
    (loc4Prod_R t₀ hδ 2 hr).1.of_le (by norm_num)
  have hv : EqOn (loc4R a η r) (loc4R t₀ δ r) (deltaJ a η) := by
    intro p hp
    unfold loc4R
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
    have hsp := rhoStar_deltaJ a η p hp s hs'
    exact (gtCt14Uniqueness_firstPartialRestriction hsub hE (hr.of_le (by norm_num)) hsp).1
  refine ⟨hv,?_,?_⟩
  · intro p hp
    exact (partialU_congr hv hp).trans (gtCt14Uniqueness_firstPartialRestriction hsub hE hR hp).1
  · intro p hp
    exact (partialV_congr hv hp).trans (gtCt14Uniqueness_firstPartialRestriction hsub hE hR hp).2
/-- Graph node GT-CT-14#uniqueness (L.375–378): all three explicit nonlinear comparison coefficients on any translated subtriangle are bounded by their original-domain coefficients. This is uniform over the subtriangle centre. -/
theorem gtCt14Uniqueness_restrictCoefficients {Λ t₀ δ a η : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hη : 0 < η) (hsub : deltaJ a η ⊆ deltaJ t₀ δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) : ∀ p ∈ deltaJ a η, scalarComparisonCoefficient a η X Y p ≤ scalarComparisonCoefficient t₀ δ X Y p ∧ lapseComparisonCoefficient Λ a η X Y p ≤ lapseComparisonCoefficient Λ t₀ δ X Y p ∧ radiusComparisonCoefficient Λ a η X Y p ≤ radiusComparisonCoefficient Λ t₀ δ X Y p := by
  have hηδ : η ≤ δ := by
    have hp : (η/2,a+η/2) ∈ deltaJ a η := ⟨by positivity,le_rfl,le_rfl,by linarith⟩
    have h := (hsub hp).2.1
    linarith
  have hE := uniqueDiffOn_deltaJ a hη
  have hRX := gtCt14Uniqueness_factorRestriction hδ hη hsub hX.1
  have hRY := gtCt14Uniqueness_factorRestriction hδ hη hsub hY.1
  intro p hp
  have hx := hsub hp
  have hRx := (ctxRepr_radiusFactor hδ hX).2.2 p hx
  have hRy := (ctxRepr_radiusFactor hδ hY).2.2 p hx
  have hRXv := hRX.1 hp
  have hRYv := hRY.1 hp
  have hRXu := hRX.2.1 hp
  have hRXt := hRX.2.2 hp
  have hRYu := hRY.2.1 hp
  have hRYt := hRY.2.2 hp
  obtain ⟨hfxU,hfxV⟩ := gtCt14Uniqueness_firstPartialRestriction hsub hE (hX.2.2.1.of_le (by norm_num)) hp
  obtain ⟨hfyU,hfyV⟩ := gtCt14Uniqueness_firstPartialRestriction hsub hE (hY.2.2.1.of_le (by norm_num)) hp
  obtain ⟨hryU,hryV⟩ := gtCt14Uniqueness_firstPartialRestriction hsub hE (hY.1.of_le (by norm_num)) hp
  obtain ⟨hwyU,hwyV⟩ := gtCt14Uniqueness_firstPartialRestriction hsub hE (hY.2.1.of_le (by norm_num)) hp
  refine ⟨?_,?_,?_⟩
  · dsimp only [scalarComparisonCoefficient]
    rw [hRXv,hRYv,hRXu,hRXt,hRYu,hRYt,hfyU,hfyV]
    gcongr
  · dsimp only [lapseComparisonCoefficient]
    rw [hfxU,hfxV,hfyU,hfyV]
    gcongr
  · dsimp only [radiusComparisonCoefficient]
    rw [hRXv,hRYv,hryU,hryV,hwyU,hwyV]
    gcongr
/-- Graph node GT-CT-14#uniqueness (L.375–378): pointwise coefficient restriction implies a uniform comparison of their C⁰ norms. -/
theorem gtCt14Uniqueness_coefficientNormRestriction {t₀ δ a η : ℝ} (hδ : 0 < δ) (hsub : deltaJ a η ⊆ deltaJ t₀ δ) {f g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (deltaJ t₀ δ)) (hf0 : ∀ p ∈ deltaJ a η, 0 ≤ f p) (hfg : ∀ p ∈ deltaJ a η, f p ≤ g p) : SideS.sideC0Norm a η f ≤ SideS.sideC0Norm t₀ δ g := by
  apply Real.sSup_le
  · rintro z ⟨p,hp,rfl⟩
    change |f p| ≤ SideS.sideC0Norm t₀ δ g
    rw [abs_of_nonneg (hf0 p hp)]
    exact (hfg p hp).trans ((le_abs_self _).trans (SideS.abs_le_sideC0Norm hg (hsub hp)))
  · exact (abs_nonneg _).trans (SideS.abs_le_sideC0Norm hg
      (show (0,t₀) ∈ sideTriangle t₀ δ from ⟨le_rfl,by linarith,by simp,by simp; linarith⟩))
/-- Graph node GT-CT-14#uniqueness (L.375–378): the explicit constants in all three source-difference estimates can be fixed on the original triangle before choosing any translated subtriangle or its width. -/
theorem gtCt14Uniqueness_uniformCoefficientNorms {Λ t₀ δ a η : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hη : 0 < η) (hsub : deltaJ a η ⊆ deltaJ t₀ δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) : SideS.sideC0Norm a η (scalarComparisonCoefficient a η X Y) ≤ SideS.sideC0Norm t₀ δ (scalarComparisonCoefficient t₀ δ X Y) ∧ SideS.sideC0Norm a η (lapseComparisonCoefficient Λ a η X Y) ≤ SideS.sideC0Norm t₀ δ (lapseComparisonCoefficient Λ t₀ δ X Y) ∧ SideS.sideC0Norm a η (radiusComparisonCoefficient Λ a η X Y) ≤ SideS.sideC0Norm t₀ δ (radiusComparisonCoefficient Λ t₀ δ X Y) := by
  have hcomp := gtCt14Uniqueness_restrictCoefficients hδ hη hsub hX hY
  have hrx (p : ℝ × ℝ) (hp : p ∈ deltaJ a η) : 0 < loc4R a η X.1 p := by
    rw [(gtCt14Uniqueness_factorRestriction hδ hη hsub hX.1).1 hp]
    exact (ctxRepr_radiusFactor hδ hX).2.2 p (hsub hp)
  have hry (p : ℝ × ℝ) (hp : p ∈ deltaJ a η) : 0 < loc4R a η Y.1 p := by
    rw [(gtCt14Uniqueness_factorRestriction hδ hη hsub hY.1).1 hp]
    exact (ctxRepr_radiusFactor hδ hY).2.2 p (hsub hp)
  have hn0 : ∀ p ∈ deltaJ a η, 0 ≤ scalarComparisonCoefficient a η X Y p := by
    intro p hp
    have hx := hrx p hp
    have hy := hry p hp
    dsimp only [scalarComparisonCoefficient]
    positivity
  have hw0 : ∀ p ∈ deltaJ a η, 0 ≤ lapseComparisonCoefficient Λ a η X Y p := by
    intro p _hp
    dsimp only [lapseComparisonCoefficient]
    positivity
  have hr0 : ∀ p ∈ deltaJ a η, 0 ≤ radiusComparisonCoefficient Λ a η X Y p := by
    intro p hp
    have hx := hrx p hp
    have hy := hry p hp
    dsimp only [radiusComparisonCoefficient]
    positivity
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hxU : ContinuousOn (partialU (deltaJ t₀ δ) X.2.2) (deltaJ t₀ δ) := (contDiffOn_dirD hu hX.2.2.1).continuousOn
  have hxV : ContinuousOn (partialV (deltaJ t₀ δ) X.2.2) (deltaJ t₀ δ) := (contDiffOn_dirD hu hX.2.2.1).continuousOn
  have hyU : ContinuousOn (partialU (deltaJ t₀ δ) Y.2.2) (deltaJ t₀ δ) := (contDiffOn_dirD hu hY.2.2.1).continuousOn
  have hyV : ContinuousOn (partialV (deltaJ t₀ δ) Y.2.2) (deltaJ t₀ δ) := (contDiffOn_dirD hu hY.2.2.1).continuousOn
  have hwc : ContinuousOn (lapseComparisonCoefficient Λ t₀ δ X Y) (deltaJ t₀ δ) :=
    (((hxV.abs.add hyV.abs).add hxU.abs).add hyU.abs).add
      ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (hX.2.1.continuousOn.abs.add hY.2.1.continuousOn.abs))).mul continuousOn_const)
  exact ⟨gtCt14Uniqueness_coefficientNormRestriction hδ hsub
      (gtCt14Uniqueness_comparisonCoefficientContinuous hδ hX hY) hn0 (fun p hp => (hcomp p hp).1),
    gtCt14Uniqueness_coefficientNormRestriction hδ hsub hwc hw0 (fun p hp => (hcomp p hp).2.1),
    gtCt14Uniqueness_coefficientNormRestriction hδ hsub
      (gtCt14Uniqueness_radiusCoefficientContinuous hδ hX hY) hr0 (fun p hp => (hcomp p hp).2.2)⟩
/-- : the tuple of the three reduced unknowns at a null-coordinate point. -/
def reducedValues (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ))
    (p : ℝ × ℝ) : ℝ × ℝ × ℝ := (X.1 p,X.2.1 p,X.2.2 p)
/-- : the three first null partials, all within the indicated domain. -/
noncomputable def reducedFirst (D : Set (ℝ × ℝ)) (radial : Bool)
    (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if radial then (partialU D X.1 p,partialU D X.2.1 p,partialU D X.2.2 p)
  else (partialV D X.1 p,partialV D X.2.1 p,partialV D X.2.2 p)
/--;: minimal C² reduced-wave carrier for the GT-17 propagation step. It contains only regularity, positive radius off the centre, the three reduced equations, and the domain's unique differentiability; no constraint or global extension. -/
structure ReducedWaveOn (Λ : ℝ) (D : Set (ℝ × ℝ))
    (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) : Prop where
  udiff : UniqueDiffOn ℝ D
  radiusRegular : ContDiffOn ℝ 2 X.1 D
  lapseRegular : ContDiffOn ℝ 2 X.2.1 D
  scalarRegular : ContDiffOn ℝ 2 X.2.2 D
  radiusPositive : ∀ p ∈ D, p.1 < p.2 → 0 < X.1 p
  wave : ∀ p ∈ D, p.1 < p.2 →
    (partialU D (partialV D X.1) p,partialU D (partialV D X.2.1) p,
      partialU D (partialV D X.2.2) p) =
        waveF Λ (reducedValues X p) (reducedFirst D true X p) (reducedFirst D false X p)
/-- Graph node GT-CT-14#uniqueness (L.380): restrictions to a smaller uniquely differentiable domain preserve the actual first and mixed partials. -/
theorem gtCt14Uniqueness_restrictPartials {D E : Set (ℝ × ℝ)} (hsub : E ⊆ D) (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ E) : partialU E f p=partialU D f p ∧ partialV E f p=partialV D f p ∧ partialU E (partialV E f) p=partialU D (partialV D f) p := by
  have hfd := hf.differentiableOn two_ne_zero
  have hVf : ContDiffOn ℝ 1 (partialV D f) D := contDiffOn_dirD hD hf
  have hU : EqOn (partialU E f) (partialU D f) E := fun q hq =>
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0))
      (fderivWithin_subset hsub (hE q hq) (hfd q (hsub hq)))
  have hV : EqOn (partialV E f) (partialV D f) E := fun q hq =>
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1))
      (fderivWithin_subset hsub (hE q hq) (hfd q (hsub hq)))
  refine ⟨hU hp,hV hp,?_⟩
  rw [partialU_congr hV hp]
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0))
    (fderivWithin_subset hsub (hE p hp) (hVf.differentiableOn one_ne_zero p (hsub hp)))
/-- Graph node GT-CT-14#uniqueness (L.380): restricting a reduced solution to a characteristic rectangle adds no analytic assumption. -/
theorem ReducedWaveOn.restrict {Λ : ℝ} {D E : Set (ℝ × ℝ)} {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (h : ReducedWaveOn Λ D X) (hsub : E ⊆ D) (hE : UniqueDiffOn ℝ E) : ReducedWaveOn Λ E X := by
  refine ⟨hE,h.radiusRegular.mono hsub,h.lapseRegular.mono hsub,h.scalarRegular.mono hsub,
    fun p hp hlt => h.radiusPositive p (hsub hp) hlt,?_⟩
  intro p hp hlt
  obtain ⟨hrU,hrV,hrUV⟩ := gtCt14Uniqueness_restrictPartials hsub h.udiff hE h.radiusRegular hp
  obtain ⟨hwU,hwV,hwUV⟩ := gtCt14Uniqueness_restrictPartials hsub h.udiff hE h.lapseRegular hp
  obtain ⟨hfU,hfV,hfUV⟩ := gtCt14Uniqueness_restrictPartials hsub h.udiff hE h.scalarRegular hp
  simp only [reducedFirst,ite_true,hrU,hrV,hrUV,hwU,hwV,hwUV,hfU,hfV,hfUV]
  exact h.wave p (hsub hp) hlt
/-- Graph node GT-CT-14#uniqueness (L.380): a C² reduced solution on an off-centre rectangle supplies exactly the landed GT-17 C¹ wave carrier. -/
theorem ReducedWaveOn.toC1Wave {Λ u₀ u₁ v₀ v₁ : ℝ} {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (h : ReducedWaveOn Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) X) (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hstrict : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, p.1 < p.2) : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ (reducedValues X) (reducedFirst (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) true X) (reducedFirst (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) false X) := by
  obtain ⟨r1,r2,r3,r4,r5,r6⟩ := c2_slice_facts hu hv h.radiusRegular h.udiff
  obtain ⟨w1,w2,w3,w4,w5,w6⟩ := c2_slice_facts hu hv h.lapseRegular h.udiff
  obtain ⟨f1,f2,f3,f4,f5,f6⟩ := c2_slice_facts hu hv h.scalarRegular h.udiff
  refine ⟨r1.prodMk (w1.prodMk f1),r2.prodMk (w2.prodMk f2),r3.prodMk (w3.prodMk f3),
    fun p hp => (r4 p hp).prodMk ((w4 p hp).prodMk (f4 p hp)),
    fun p hp => (r5 p hp).prodMk ((w5 p hp).prodMk (f5 p hp)),?_⟩
  intro p hp
  exact ((r6 p hp).prodMk ((w6 p hp).prodMk (f6 p hp))).congr_deriv
    (h.wave p hp (hstrict p hp))
/-- Graph node GT-CT-14#uniqueness (L.380): GT-17 applies on any closed nondegenerate characteristic rectangle lying strictly off the centre. The positive lower bound is derived from compactness for both solutions. -/
theorem gtCt14Uniqueness_rectangle {Λ u₀ u₁ v₀ v₁ : ℝ} {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : ReducedWaveOn Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) X) (hY : ReducedWaveOn Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Y) (hstrict : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, p.1 < p.2) (hL : ∀ v ∈ uIcc v₀ v₁, reducedValues X (u₀,v)=reducedValues Y (u₀,v)) (hB : ∀ u ∈ uIcc u₀ u₁, reducedValues X (u,v₀)=reducedValues Y (u,v₀)) : EqOn (reducedValues X) (reducedValues Y) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  by_cases hu : u₀=u₁
  · intro p hp
    have hpu : p.1=u₀ := by simpa only [hu,uIcc_self,mem_singleton_iff] using hp.1
    have ep : p=(u₀,p.2) := Prod.ext hpu rfl
    exact ep ▸ hL p.2 hp.2
  by_cases hv : v₀=v₁
  · intro p hp
    have hpv : p.2=v₀ := by simpa only [hv,uIcc_self,mem_singleton_iff] using hp.2
    have ep : p=(p.1,v₀) := Prod.ext rfl hpv
    exact ep ▸ hB p.1 hp.1
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  have hQ : IsCompact Q := isCompact_uIcc.prod isCompact_uIcc
  have hne : Q.Nonempty := ⟨(u₀,v₀),left_mem_uIcc,left_mem_uIcc⟩
  obtain ⟨p,hp,hmin⟩ := hQ.exists_isMinOn hne
    (hX.radiusRegular.continuousOn.inf hY.radiusRegular.continuousOn)
  let r₀ := min (X.1 p) (Y.1 p)
  have hr₀ : 0 < r₀ := lt_min (hX.radiusPositive p hp (hstrict p hp))
    (hY.radiusPositive p hp (hstrict p hp))
  have hbound : ∀ q ∈ Q, r₀ ≤ X.1 q ∧ r₀ ≤ Y.1 q := by
    intro q hq
    have hm := hmin hq
    exact ⟨hm.trans (min_le_left _ _),hm.trans (min_le_right _ _)⟩
  exact gt17_uniqueness hr₀ (hX.toC1Wave hu hv hstrict) (hY.toC1Wave hu hv hstrict)
    (fun q hq => (hbound q hq).1) (fun q hq => (hbound q hq).2) hL hB
/-- Graph node GT-CT-14#uniqueness (L.380), propagation intermediate: agreement on one positive-width centre strip propagates to the whole closed triangle by finitely many GT-17 rectangles. The local strip agreement is the remaining input of this intermediate, not a hypothesis of the target node. -/
theorem gtCt14Uniqueness_propagateStrip {Λ a b s : ℝ} (hs : 0 < s) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : ReducedWaveOn Λ (centreTriangle a b) X) (hY : ReducedWaveOn Λ (centreTriangle a b) Y) (hstrip : ∀ p ∈ centreTriangle a b, p.2-p.1 ≤ s → reducedValues X p=reducedValues Y p) : EqOn (reducedValues X) (reducedValues Y) (centreTriangle a b) := by
  have hind : ∀ n : ℕ, ∀ p ∈ centreTriangle a b,
      p.2-p.1 ≤ (3/2:ℝ)^n*s → reducedValues X p=reducedValues Y p := by
    intro n
    induction n with
    | zero => simpa only [pow_zero,one_mul] using hstrip
    | succ n ih =>
      intro p hp hgap
      let R := (3/2:ℝ)^n*s
      have hR : 0 < R := by dsimp only [R]; positivity
      by_cases hsmall : p.2-p.1 ≤ R
      · exact ih p hp hsmall
      let u₀ := p.1+R/2
      let v₀ := p.2-R/2
      let Q := uIcc u₀ p.1 ×ˢ uIcc v₀ p.2
      have hu : p.1 < u₀ := by dsimp only [u₀]; linarith
      have hv : v₀ < p.2 := by dsimp only [v₀]; linarith
      have hmid : u₀ < v₀ := by dsimp only [u₀,v₀]; linarith
      have hgap' : p.2-p.1 ≤ (3/2)*R := by
        dsimp only [R]
        rw [pow_succ] at hgap
        nlinarith [hgap]
      have hQsub : Q ⊆ centreTriangle a b := by
        intro q hq
        change q.1 ∈ uIcc u₀ p.1 ∧ q.2 ∈ uIcc v₀ p.2 at hq
        rw [uIcc_of_ge hu.le,uIcc_of_le hv.le] at hq
        exact ⟨hp.1.trans hq.1.1,by linarith [hq.1.2,hq.2.1],hq.2.2.trans hp.2.2⟩
      have hstrict : ∀ q ∈ Q, q.1 < q.2 := by
        intro q hq
        change q.1 ∈ uIcc u₀ p.1 ∧ q.2 ∈ uIcc v₀ p.2 at hq
        rw [uIcc_of_ge hu.le,uIcc_of_le hv.le] at hq
        linarith [hq.1.2,hq.2.1]
      have hU : UniqueDiffOn ℝ Q :=
        (uniqueDiffOn_uIcc_of_ne hu.ne').prod (uniqueDiffOn_uIcc_of_ne hv.ne)
      have he := gtCt14Uniqueness_rectangle (hX.restrict hQsub hU) (hY.restrict hQsub hU)
        hstrict (fun v hv' => by
          have hq : (u₀,v) ∈ Q := ⟨left_mem_uIcc,hv'⟩
          apply ih (u₀,v) (hQsub hq)
          rw [uIcc_of_le hv.le] at hv'
          dsimp only [u₀]
          linarith [hv'.2]) (fun u hu' => by
          have hq : (u,v₀) ∈ Q := ⟨hu',left_mem_uIcc⟩
          apply ih (u,v₀) (hQsub hq)
          rw [uIcc_of_ge hu.le] at hu'
          dsimp only [v₀]
          linarith [hu'.1])
      exact he (show p ∈ Q from ⟨right_mem_uIcc,right_mem_uIcc⟩)
  intro p hp
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((p.2-p.1)/s) (by norm_num : (1:ℝ) < 3/2)
  exact hind n p hp ((div_lt_iff₀ hs).mp hn).le
/--, coordinate convention L.85–90: a radial-time field expressed in double-null coordinates. -/
noncomputable def toNullField (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := f ∘ rhoTMap
/--, coordinate convention L.85–90: all three radial-time unknowns expressed in double-null coordinates. -/
noncomputable def toNullFields (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) :
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  (toNullField X.1,toNullField X.2.1,toNullField X.2.2)
/-- Graph node GT-CT-14#uniqueness (L.380): the two closed triangles are exactly related by the source coordinate change. -/
theorem gtCt14Uniqueness_nullDomain (t₀ δ : ℝ) : rhoTDomain (centreTriangle t₀ (t₀+δ))=deltaJ t₀ δ := by
  rw [Gt05b.gt05_rhoTDomain_centreTriangle]
  congr 1
  ring
/-- Graph node GT-CT-14#uniqueness (L.380): the coordinate change maps the full closed null triangle to the full closed radial-time triangle. -/
theorem gtCt14Uniqueness_nullMaps {t₀ δ : ℝ} : MapsTo rhoTMap (centreTriangle t₀ (t₀+δ)) (deltaJ t₀ δ) := by
  intro p hp
  rw [← gtCt14Uniqueness_nullDomain]
  change rhoTInv (rhoTMap p) ∈ centreTriangle t₀ (t₀+δ)
  simpa only [rhoTInv_rhoTMap] using hp
/-- Graph node GT-CT-14#uniqueness (L.380): finite regularity transfers to null coordinates using only regularity on the original domain. -/
theorem gtCt14Uniqueness_nullRegular {t₀ δ : ℝ} {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f (deltaJ t₀ δ)) : ContDiffOn ℝ n (toNullField f) (centreTriangle t₀ (t₀+δ)) := by
  have hm : ContDiff ℝ n rhoTMap := by unfold rhoTMap; fun_prop
  exact hf.comp hm.contDiffOn gtCt14Uniqueness_nullMaps
/-- Graph node GT-CT-14#uniqueness (L.380): the actual frozen null first partials are the source's linear combinations of radial-time partials. -/
theorem gtCt14Uniqueness_nullFirst {t₀ δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ)) {p : ℝ × ℝ} (hp : p ∈ centreTriangle t₀ (t₀+δ)) : partialU (centreTriangle t₀ (t₀+δ)) (toNullField f) p = (partialV (deltaJ t₀ δ) f (rhoTMap p)-partialU (deltaJ t₀ δ) f (rhoTMap p))/2 ∧ partialV (centreTriangle t₀ (t₀+δ)) (toNullField f) p = (partialV (deltaJ t₀ δ) f (rhoTMap p)+partialU (deltaJ t₀ δ) f (rhoTMap p))/2 := by
  let D := deltaJ t₀ δ
  let T := centreTriangle t₀ (t₀+δ)
  have hu : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle (by linarith)
  have he : (rhoTMapLinear : ℝ × ℝ → ℝ × ℝ)=rhoTMap := by
    funext q
    ext <;> simp [rhoTMapLinear,rhoTMap,smul_eq_mul] <;> ring
  have hm : HasFDerivAt rhoTMap rhoTMapLinear p := by
    rw [← he]
    exact rhoTMapLinear.hasFDerivAt
  have hd := (hf.differentiableOn one_ne_zero (rhoTMap p)
    (gtCt14Uniqueness_nullMaps hp)).hasFDerivWithinAt.comp p hm.hasFDerivWithinAt
      gtCt14Uniqueness_nullMaps
  have hd' : fderivWithin ℝ (toNullField f) T p =
      (fderivWithin ℝ f D (rhoTMap p)).comp rhoTMapLinear := hd.fderivWithin (hu p hp)
  constructor
  · change fderivWithin ℝ (toNullField f) T p (1,0) = _
    rw [hd',ContinuousLinearMap.comp_apply]
    rw [show rhoTMapLinear (1,0)=(-1/2,1/2) by norm_num [rhoTMapLinear],clm_apply_pair]
    dsimp only [partialU,partialV,D]
    ring
  · change fderivWithin ℝ (toNullField f) T p (0,1) = _
    rw [hd',ContinuousLinearMap.comp_apply]
    rw [show rhoTMapLinear (0,1)=(1/2,1/2) by norm_num [rhoTMapLinear],clm_apply_pair]
    dsimp only [partialU,partialV,D]
    ring
/-- Graph node GT-CT-14#uniqueness (L.380): the actual mixed null partial is minus one quarter of the radial-time wave operator on the whole closed triangle, including characteristic edges. -/
theorem gtCt14Uniqueness_nullMixed {t₀ δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (deltaJ t₀ δ)) {p : ℝ × ℝ} (hp : p ∈ centreTriangle t₀ (t₀+δ)) : partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) f) (rhoTMap p)- partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) f) (rhoTMap p) = -4*partialU (centreTriangle t₀ (t₀+δ)) (partialV (centreTriangle t₀ (t₀+δ)) (toNullField f)) p := by
  have hu := uniqueDiffOn_centreTriangle (show t₀ < t₀+δ by linarith)
  have hnull := gtCt14Uniqueness_nullRegular hf
  have hp' : rhoTMap p ∈ rhoTDomain (centreTriangle t₀ (t₀+δ)) := by
    change rhoTInv (rhoTMap p) ∈ centreTriangle t₀ (t₀+δ)
    simpa only [rhoTInv_rhoTMap] using hp
  have he := waveOp_pullbackRhoT hu hnull hp'
    (by rw [rhoTInv_rhoTMap]; exact mem_closure_interior_centreTriangle (by linarith) hp)
  have hback : pullbackRhoT (toNullField f)=f := by
    funext q
    simp only [pullbackRhoT,toNullField,Function.comp_apply,rhoTMap_rhoTInv]
  simpa only [hback,gtCt14Uniqueness_nullDomain,rhoTInv_rhoTMap] using he
/-- Graph node GT-CT-14#uniqueness (L.380): a member of the source's landed classUJ supplies the minimal reduced null-wave carrier, with parameter -|Lambda|. Thus no constraints or extra regularity enter the GT-17 bridge. -/
theorem gtCt14Uniqueness_toReduced {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) : ReducedWaveOn (-|Λ|) (centreTriangle t₀ (t₀+δ)) (toNullFields X) := by
  rcases hX with ⟨hr,hω,hφ,hrpos,hφeq,hreq,hωeq,_hc⟩
  have hr2 : ContDiffOn ℝ 2 X.1 (deltaJ t₀ δ) := hr.of_le (by norm_num)
  refine ⟨uniqueDiffOn_centreTriangle (by linarith),gtCt14Uniqueness_nullRegular hr2,
    gtCt14Uniqueness_nullRegular hω,gtCt14Uniqueness_nullRegular hφ,?_,?_⟩
  · intro p hp hlt
    exact hrpos (rhoTMap p) ⟨gtCt14Uniqueness_nullMaps hp,
      by change (rhoTMap p).1 ≠ 0; dsimp only [rhoTMap]; linarith⟩
  · intro p hp hlt
    let q := rhoTMap p
    have hq := gtCt14Uniqueness_nullMaps hp
    have hq' : q ∈ deltaJ t₀ δ \ centreGamma :=
      ⟨hq,by change q.1 ≠ 0; dsimp only [q,rhoTMap]; linarith⟩
    have hRp : X.1 q ≠ 0 := (hrpos q hq').ne'
    obtain ⟨hrU,hrV⟩ := gtCt14Uniqueness_nullFirst hδ (hr.of_le (by norm_num)) hp
    obtain ⟨hfU,hfV⟩ := gtCt14Uniqueness_nullFirst hδ (hφ.of_le (by norm_num)) hp
    have hrW := gtCt14Uniqueness_nullMixed hδ hr2 hp
    have hwW := gtCt14Uniqueness_nullMixed hδ hω hp
    have hfW := gtCt14Uniqueness_nullMixed hδ hφ hp
    have her := hreq q hq
    have hew := hωeq q hq
    have hef := hφeq q hq'
    dsimp only [q] at her hew hef hRp
    apply Prod.ext
    · change partialU _ (partialV _ (toNullField X.1)) p =
        -|Λ|/2*Real.exp (X.2.1 (rhoTMap p))*X.1 (rhoTMap p)
      linear_combination (hrW-her)/4
    · apply Prod.ext
      · change partialU _ (partialV _ (toNullField X.2.1)) p =
          -(partialU _ (toNullField X.2.2) p * partialV _ (toNullField X.2.2) p)+
            -|Λ|/2*Real.exp (X.2.1 (rhoTMap p))
        rw [hfU,hfV]
        linear_combination (hwW-hew)/4
      · change partialU _ (partialV _ (toNullField X.2.2)) p =
          -(partialU _ (toNullField X.1) p*partialV _ (toNullField X.2.2) p+
            partialV _ (toNullField X.1) p*partialU _ (toNullField X.2.2) p)/
              (2*X.1 (rhoTMap p))
        rw [hrU,hrV,hfU,hfV]
        field_simp [hRp] at hef ⊢
        nlinarith [congrArg (fun z => z*X.1 (rhoTMap p)) hfW]
/-- Graph node GT-CT-14#uniqueness (L.380), source-carrier propagation intermediate: once local agreement on any positive centre strip is proved, GT-17 gives equality everywhere for the original classUJ solutions. -/
theorem gtCt14Uniqueness_of_strip {Λ t₀ δ s : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hs : 0 < s) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) (hstrip : ∀ p ∈ deltaJ t₀ δ, p.1 ≤ s → reducedValues X p=reducedValues Y p) : EqOn (reducedValues X) (reducedValues Y) (deltaJ t₀ δ) := by
  have hnX := gtCt14Uniqueness_toReduced hδ hX
  have hnY := gtCt14Uniqueness_toReduced hδ hY
  have he := gtCt14Uniqueness_propagateStrip (s := 2*s) (by positivity) hnX hnY
    (fun p hp hgap => hstrip (rhoTMap p) (gtCt14Uniqueness_nullMaps hp)
      (by dsimp only [rhoTMap]; linarith))
  intro q hq
  have hp : rhoTInv q ∈ centreTriangle t₀ (t₀+δ) := by
    change q ∈ rhoTDomain (centreTriangle t₀ (t₀+δ))
    simpa only [gtCt14Uniqueness_nullDomain] using hq
  simpa only [reducedValues,toNullFields,toNullField,Function.comp_apply,rhoTMap_rhoTInv] using he hp
/-- Graph node GT-CT-14#uniqueness (L.377–378): pure second partials also commute with restriction to a closed subtriangle, at its vertices too. -/
theorem gtCt14Uniqueness_restrictSecond {D E : Set (ℝ × ℝ)} (hsub : E ⊆ D) (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ E) : partialU E (partialU E f) p=partialU D (partialU D f) p ∧ partialV E (partialV E f) p=partialV D (partialV D f) p := by
  have hU : EqOn (partialU E f) (partialU D f) E :=
    fun q hq => (gtCt14Uniqueness_restrictPartials hsub hD hE hf hq).1
  have hV : EqOn (partialV E f) (partialV D f) E :=
    fun q hq => (gtCt14Uniqueness_restrictPartials hsub hD hE hf hq).2.1
  have hdU : ContDiffOn ℝ 1 (partialU D f) D := contDiffOn_dirD hD hf
  have hdV : ContDiffOn ℝ 1 (partialV D f) D := contDiffOn_dirD hD hf
  constructor
  · rw [partialU_congr hU hp]
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0))
      (fderivWithin_subset hsub (hE p hp) (hdU.differentiableOn one_ne_zero p (hsub hp)))
  · rw [partialV_congr hV hp]
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1))
      (fderivWithin_subset hsub (hE p hp) (hdV.differentiableOn one_ne_zero p (hsub hp)))
/-- Graph node GT-CT-14#uniqueness (L.377–378): restricting an arbitrary solution to any positive-width closed subtriangle preserves exactly classUJ, with the same centre datum restricted to its new interval. -/
theorem gtCt14Uniqueness_restrictClass {Λ t₀ δ a η : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hη : 0 < η) (hsub : deltaJ a η ⊆ deltaJ t₀ δ) {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) : X ∈ classUJ Λ F a η := by
  rcases hX with ⟨hr,hw,hf,hrpos,hfeq,hreq,hweq,hc⟩
  have hD := uniqueDiffOn_deltaJ t₀ hδ
  have hE := uniqueDiffOn_deltaJ a hη
  have hr2 : ContDiffOn ℝ 2 X.1 (deltaJ t₀ δ) := hr.of_le (by norm_num)
  refine ⟨hr.mono hsub,hw.mono hsub,hf.mono hsub,
    fun p hp => hrpos p ⟨hsub hp.1,hp.2⟩,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hrU,hrV,_⟩ := gtCt14Uniqueness_restrictPartials hsub hD hE hr2 hp.1
    obtain ⟨hfU,hfV,_⟩ := gtCt14Uniqueness_restrictPartials hsub hD hE hf hp.1
    obtain ⟨hfUU,hfVV⟩ := gtCt14Uniqueness_restrictSecond hsub hD hE hf hp.1
    rw [hrU,hrV,hfU,hfV,hfUU,hfVV]
    exact hfeq p ⟨hsub hp.1,hp.2⟩
  · intro p hp
    obtain ⟨hrUU,hrVV⟩ := gtCt14Uniqueness_restrictSecond hsub hD hE hr2 hp
    rw [hrUU,hrVV]
    exact hreq p (hsub hp)
  · intro p hp
    obtain ⟨hfU,hfV,_⟩ := gtCt14Uniqueness_restrictPartials hsub hD hE hf hp
    obtain ⟨hwUU,hwVV⟩ := gtCt14Uniqueness_restrictSecond hsub hD hE hw hp
    rw [hfU,hfV,hwUU,hwVV]
    exact hweq p (hsub hp)
  · intro p hp
    obtain ⟨hrU,_⟩ := gtCt14Uniqueness_restrictPartials hsub hD hE hr2 hp.1
    obtain ⟨hwU,_⟩ := gtCt14Uniqueness_restrictPartials hsub hD hE hw hp.1
    obtain ⟨hfU,_⟩ := gtCt14Uniqueness_restrictPartials hsub hD hE hf hp.1
    rw [hrU,hwU,hfU]
    exact hc p ⟨hsub hp.1,hp.2⟩
/-- Graph node GT-CT-14#uniqueness (L.378): the translated subtriangles of any fixed admissible width cover the entire strip rho≤s/2. -/
theorem gtCt14Uniqueness_stripCover {t₀ δ s : ℝ} (_hs : 0 < s) (hsδ : s ≤ δ) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) (hρ : p.1 ≤ s/2) : ∃ a : ℝ, deltaJ a s ⊆ deltaJ t₀ δ ∧ p ∈ deltaJ a s := by
  let a := max t₀ (p.2+p.1-s)
  have ha0 : t₀ ≤ a := le_max_left _ _
  have ha1 : p.2+p.1-s ≤ a := le_max_right _ _
  have ha2 : a ≤ p.2-p.1 := max_le (by linarith [hp.2.2.1]) (by linarith)
  have ha3 : a+s ≤ t₀+δ := by
    dsimp only [a]
    rw [← max_add_add_right]
    exact max_le (by linarith) (by linarith [hp.2.2.2])
  refine ⟨a,?_,hp.1,hρ,by linarith,by linarith⟩
  intro q hq
  exact ⟨hq.1,by linarith [hq.2.1],by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩
/-- Graph node GT-CT-14#uniqueness: pointwise bounds on both first partials control the landed first-order seminorm. -/
theorem gtCt14Uniqueness_orderOneNorm {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p ∈ D, |partialU D f p| ≤ M ∧ |partialV D f p| ≤ M) : fieldOrderNorm 1 D f ≤ M := by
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
/-- Graph node GT-CT-14#uniqueness: pointwise bounds on the four second partials control the landed exact second seminorm, including arbitrary ordering of the two derivative directions. -/
theorem gtCt14Uniqueness_orderTwoNorm {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p ∈ D, |partialU D (partialU D f) p| ≤ M ∧ |partialV D (partialU D f) p| ≤ M ∧ |partialU D (partialV D f) p| ≤ M ∧ |partialV D (partialV D f) p| ≤ M) : fieldOrderNorm 2 D f ≤ M := by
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
/-- Graph node GT-CT-14#uniqueness: the Duhamel wave operator has the first-order gain delta/2 on a bounded continuous source, in the landed exact-order seminorm. -/
theorem gtCt14Uniqueness_waveOrderOne {t₀ δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (sideTriangle t₀ δ)) (hb : ∀ p ∈ sideTriangle t₀ δ, |H p| ≤ M) : fieldOrderNorm 1 (sideTriangle t₀ δ) (sideD H) ≤ (δ/2)*M := by
  apply gtCt14Uniqueness_orderOneNorm (uniqueDiffOn_sideTriangle hδ)
    (gtCtD1_k0_contDiffOn t₀ hδ hH) (by positivity)
  intro p hp
  have hh := gtCtD1_k0_firstOrderBound t₀ hδ hH hb hp
  have hg := mul_le_mul_of_nonneg_right hp.2.1 hM
  exact ⟨hh.1.trans hg,hh.2.trans hg⟩
/-- Graph node GT-CT-14#uniqueness: the sideways EPD operator has the first-order gain 2 delta/3 on a bounded continuous source, with both derivative directions treated within the domain. -/
theorem gtCt14Uniqueness_epdOrderOne {t₀ δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (sideTriangle t₀ δ)) (hb : ∀ p ∈ sideTriangle t₀ δ, |g p| ≤ M) : fieldOrderNorm 1 (sideTriangle t₀ δ) (sideS g) ≤ (2/3)*δ*M := by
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
/-- Graph node GT-CT-14#uniqueness: a source whose value gains rho squared and first jet gains rho gives the second-order Duhamel bound delta squared/2, exactly the gain needed for the low-order nonlinear radius comparison. The source bounds are analytic lemma inputs, supplied for actual solutions by radiusSourceDifference. -/
theorem gtCt14Uniqueness_waveOrderTwo {t₀ δ C A : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hA : 0 ≤ A) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H (sideTriangle t₀ δ)) (hb : ∀ p ∈ sideTriangle t₀ δ, |H p| ≤ p.1^2*C*A ∧ |partialU (sideTriangle t₀ δ) H p| ≤ p.1*C*A ∧ |partialV (sideTriangle t₀ δ) H p| ≤ p.1*C*A) : fieldOrderNorm 2 (sideTriangle t₀ δ) (sideD H) ≤ (δ^2/2)*C*A := by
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
/-- Graph node GT-CT-14#uniqueness: within-domain exact-order seminorms depend only on the function on that domain. -/
theorem gtCt14Uniqueness_orderNorm_congr {D : Set (ℝ × ℝ)} (n : ℕ) {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g D) : fieldOrderNorm n D f=fieldOrderNorm n D g := by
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
/-- Graph node GT-CT-14#uniqueness, linear comparison intermediate: a three-component difference system with zero centre data inherits the complete low-order jet estimate from D1 and S0R. The source and equation inputs here are the scalar conclusions proved separately for differences of actual classUJ solutions; this is not the target theorem. -/
theorem gtCt14Uniqueness_differenceEstimate {t₀ δ Cr Cw Cn A B C : ℝ} (hδ : 0 < δ) (hCr : 0 ≤ Cr) (hCw : 0 ≤ Cw) (hCn : 0 ≤ Cn) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) {r w φ Hr Hw N : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r (sideTriangle t₀ δ)) (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ)) (hφ : ContDiffOn ℝ 2 φ (sideTriangle t₀ δ)) (hHr : ContDiffOn ℝ 1 Hr (sideTriangle t₀ δ)) (hHw : ContDiffOn ℝ 1 Hw (sideTriangle t₀ δ)) (hN : ContinuousOn N (sideTriangle t₀ δ)) (hreq : ∀ p ∈ sideTriangle t₀ δ, partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) r) p- partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) r) p=Hr p) (hweq : ∀ p ∈ sideTriangle t₀ δ, partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) w) p- partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) w) p=Hw p) (hφeq : EqOn (S0R.flatL0 (sideTriangle t₀ δ) φ) N (sideTriangle t₀ δ)) (hr0 : ∀ t, (0,t) ∈ sideTriangle t₀ δ → r (0,t)=0 ∧ partialU (sideTriangle t₀ δ) r (0,t)=0) (hw0 : ∀ t, (0,t) ∈ sideTriangle t₀ δ → w (0,t)=0 ∧ partialU (sideTriangle t₀ δ) w (0,t)=0) (hφ0 : ∀ t, (0,t) ∈ sideTriangle t₀ δ → φ (0,t)=0 ∧ partialU (sideTriangle t₀ δ) φ (0,t)=0) (hbr : ∀ p ∈ sideTriangle t₀ δ, |Hr p| ≤ p.1^2*Cr*A ∧ |partialU (sideTriangle t₀ δ) Hr p| ≤ p.1*Cr*A ∧ |partialV (sideTriangle t₀ δ) Hr p| ≤ p.1*Cr*A) (hbw : ∀ p ∈ sideTriangle t₀ δ, |Hw p| ≤ Cw*B) (hbn : ∀ p ∈ sideTriangle t₀ δ, |N p| ≤ Cn*C) : fieldOrderNorm 2 (sideTriangle t₀ δ) r+ fieldOrderNorm 1 (sideTriangle t₀ δ) w+fieldOrderNorm 1 (sideTriangle t₀ δ) φ ≤ (δ^2/2)*Cr*A+(δ/2)*Cw*B+(2/3)*δ*Cn*C := by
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
/-- Graph node GT-CT-14#uniqueness (L.374–377): the frozen radial-time wave operator respects subtraction on the closed triangle. -/
theorem waveSub {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D) (p : ℝ × ℝ) (hp : p ∈ D) : partialU D (partialU D (fun q => f q-g q)) p-partialV D (partialV D (fun q => f q-g q)) p = (partialU D (partialU D f) p-partialV D (partialV D f) p)-(partialU D (partialU D g) p-partialV D (partialV D g) p) := by
  have hU := partialU_sub hu (hf.differentiableOn two_ne_zero) (hg.differentiableOn two_ne_zero)
  have hV := partialV_sub hu (hf.differentiableOn two_ne_zero) (hg.differentiableOn two_ne_zero)
  have hUf : ContDiffOn ℝ 1 (partialU D f) D := contDiffOn_dirD hu hf
  have hUg : ContDiffOn ℝ 1 (partialU D g) D := contDiffOn_dirD hu hg
  have hVf : ContDiffOn ℝ 1 (partialV D f) D := contDiffOn_dirD hu hf
  have hVg : ContDiffOn ℝ 1 (partialV D g) D := contDiffOn_dirD hu hg
  rw [partialU_congr hU hp,partialV_congr hV hp,
    partialU_sub hu (hUf.differentiableOn one_ne_zero) (hUg.differentiableOn one_ne_zero) hp,
    partialV_sub hu (hVf.differentiableOn one_ne_zero) (hVg.differentiableOn one_ne_zero) hp]
  dsimp only
  ring
/-- Graph node GT-CT-14#uniqueness (L.377–378): a strict low-order contraction forces all three difference seminorms to vanish. -/
theorem absorbJets {η cr cw cn Cr Cw Cn Kr Kw Kf : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hcr : 0 ≤ cr) (hcw : 0 ≤ cw) (hcn : 0 ≤ cn) (hCr : 0 ≤ Cr) (hCw : 0 ≤ Cw) (hCn : 0 ≤ Cn)
    (hr : cr ≤ Cr) (hw : cw ≤ Cw) (hn : cn ≤ Cn) (hKr : 0 ≤ Kr) (hKw : 0 ≤ Kw) (hKf : 0 ≤ Kf)
    (hc : η*(Cr+Cw+Cn)<1)
    (hj : Kr+Kw+Kf ≤ (η^2/2)*cr*(Kr+Kw)+(η/2)*cw*(Kw+Kf)+(2/3)*η*cn*(Kr+Kf)) :
    Kr=0 ∧ Kw=0 ∧ Kf=0 := by
  have hη2 : η^2/2 ≤ η := by nlinarith
  have hηh : η/2 ≤ η := by linarith
  have hηt : (2/3)*η ≤ η := by linarith
  have h1 := mul_le_mul (mul_le_mul hη2 hr hcr hη) (show Kr+Kw ≤ Kr+Kw+Kf by linarith) (add_nonneg hKr hKw) (mul_nonneg hη hCr)
  have h2 := mul_le_mul (mul_le_mul hηh hw hcw hη) (show Kw+Kf ≤ Kr+Kw+Kf by linarith) (add_nonneg hKw hKf) (mul_nonneg hη hCw)
  have h3 := mul_le_mul (mul_le_mul hηt hn hcn hη) (show Kr+Kf ≤ Kr+Kw+Kf by linarith) (add_nonneg hKr hKf) (mul_nonneg hη hCn)
  have ht : Kr+Kw+Kf ≤ η*(Cr+Cw+Cn)*(Kr+Kw+Kf) := by nlinarith [hj,h1,h2,h3]
  have hz : Kr+Kw+Kf=0 := by
    by_contra he
    have hp : 0 < Kr+Kw+Kf := lt_of_le_of_ne (by linarith) (Ne.symm he)
    have hh := mul_lt_mul_of_pos_right hc hp
    nlinarith
  exact ⟨by linarith,by linarith,by linarith⟩
/-- Graph node GT-CT-14#uniqueness: all classUJ solutions with common centre data coincide on the whole closed triangle. All constants and the comparison width are chosen after both solutions. -/
theorem gtCt14Uniqueness {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) : EqOn (reducedValues X) (reducedValues Y) (deltaJ t₀ δ) := by
  obtain ⟨Cr,eCr,hCr,_br⟩ := gtCt14Uniqueness_radiusSourceDifference hδ hX hY
  obtain ⟨Cw,eCw,hCw,_bw⟩ := gtCt14Uniqueness_lapseSourceDifference hδ hX hY
  obtain ⟨Cn,eCn,hCn,_bn⟩ := gtCt14Uniqueness_scalarSourceDifference hδ hX hY
  let B := Cr+Cw+Cn+1
  have hB : 0 < B := by dsimp only [B]; linarith
  let η := min δ (min 1 (2*B)⁻¹)
  have hη : 0 < η := lt_min hδ (lt_min one_pos (inv_pos.mpr (by positivity)))
  have hηδ : η ≤ δ := min_le_left _ _
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηB : η ≤ (2*B)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hcontract : η*(Cr+Cw+Cn)<1 := by
    have hh := mul_le_mul_of_nonneg_left hηB (show 0 ≤ 2*B by positivity)
    rw [mul_inv_cancel₀ (show 2*B ≠ 0 by positivity)] at hh
    dsimp only [B] at hh
    nlinarith
  have hlocal : ∀ a : ℝ, deltaJ a η ⊆ deltaJ t₀ δ → EqOn (reducedValues X) (reducedValues Y) (deltaJ a η) := by
    intro a hsub
    have hXm := gtCt14Uniqueness_restrictClass hδ hη hsub hX
    have hYm := gtCt14Uniqueness_restrictClass hδ hη hsub hY
    obtain ⟨cr,er,hcr,br⟩ := gtCt14Uniqueness_radiusSourceDifference hη hXm hYm
    obtain ⟨cw,ew,hcw,bw⟩ := gtCt14Uniqueness_lapseSourceDifference hη hXm hYm
    obtain ⟨cn,en,hcn,bn⟩ := gtCt14Uniqueness_scalarSourceDifference hη hXm hYm
    have hco := gtCt14Uniqueness_uniformCoefficientNorms hδ hη hsub hX hY
    have hcrle : cr ≤ Cr := by rw [er,eCr]; exact hco.2.2
    have hcwle : cw ≤ Cw := by rw [ew,eCw]; exact hco.2.1
    have hcnle : cn ≤ Cn := by rw [en,eCn]; exact hco.1
    let D := deltaJ a η
    let Kr := fieldOrderNorm 2 D (fun q => X.1 q-Y.1 q)
    let Kw := fieldOrderNorm 1 D (fun q => X.2.1 q-Y.2.1 q)
    let Kf := fieldOrderNorm 1 D (fun q => X.2.2 q-Y.2.2 q)
    have hKr : 0 ≤ Kr := fieldOrderNorm_nonneg _ _ _
    have hKw : 0 ≤ Kw := fieldOrderNorm_nonneg _ _ _
    have hKf : 0 ≤ Kf := fieldOrderNorm_nonneg _ _ _
    have hu := uniqueDiffOn_deltaJ a hη
    have hsource (Z : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (hZ : Z ∈ classUJ Λ F a η) :
        ContDiffOn ℝ 1 (radiusSource Λ Z) D ∧ ContDiffOn ℝ 1 (lapseSource Λ a η Z) D := by
      have hw : ContDiffOn ℝ 1 Z.2.1 D := hZ.2.1.of_le (by norm_num)
      have hfU : ContDiffOn ℝ 1 (partialU D Z.2.2) D := contDiffOn_dirD hu hZ.2.2.1
      have hfV : ContDiffOn ℝ 1 (partialV D Z.2.2) D := contDiffOn_dirD hu hZ.2.2.1
      exact ⟨(contDiffOn_const.mul hw.exp).mul (hZ.1.of_le (by norm_num)),
        ((hfV.pow 2).sub (hfU.pow 2)).add (contDiffOn_const.mul hw.exp)⟩
    obtain ⟨hrSx,hwSx⟩ := hsource X hXm
    obtain ⟨hrSy,hwSy⟩ := hsource Y hYm
    have hNx := (ctxRepr_scalarEquation hη hXm).2
    have hNy := (ctxRepr_scalarEquation hη hYm).2
    have hNc := ((ctxRepr_scalarEquation hη hXm).1.sub (ctxRepr_scalarEquation hη hYm).1).continuousOn
    rcases (show X ∈ classUJ Λ F a η from hXm) with ⟨hrX,hwX,hfX,_pX,_fX,erX,ewX,hcX⟩
    rcases (show Y ∈ classUJ Λ F a η from hYm) with ⟨hrY,hwY,hfY,_pY,_fY,erY,ewY,hcY⟩
    have hrX2 : ContDiffOn ℝ 2 X.1 D := hrX.of_le (by norm_num)
    have hrY2 : ContDiffOn ℝ 2 Y.1 D := hrY.of_le (by norm_num)
    have hz (f g : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
        (hv : ∀ t, (0,t) ∈ D → f (0,t)=g (0,t))
        (hd : ∀ t, (0,t) ∈ D → partialU D f (0,t)=partialU D g (0,t)) :
        ∀ t, (0,t) ∈ D → (f (0,t)-g (0,t))=0 ∧ partialU D (fun q => f q-g q) (0,t)=0 := by
      intro t ht
      refine ⟨sub_eq_zero.mpr (hv t ht),?_⟩
      exact (partialU_sub hu (hf.differentiableOn two_ne_zero) (hg.differentiableOn two_ne_zero) ht).trans (sub_eq_zero.mpr (hd t ht))
    have hzR := hz X.1 Y.1 hrX2 hrY2 (fun t ht => (hcX (0,t) ⟨ht,rfl⟩).1.trans ((hcY (0,t) ⟨ht,rfl⟩).1.symm)) (fun t ht => (hcX (0,t) ⟨ht,rfl⟩).2.1.trans ((hcY (0,t) ⟨ht,rfl⟩).2.1.symm))
    have hzW := hz X.2.1 Y.2.1 hwX hwY (fun t ht => (hcX (0,t) ⟨ht,rfl⟩).2.2.1.trans ((hcY (0,t) ⟨ht,rfl⟩).2.2.1.symm)) (fun t ht => (hcX (0,t) ⟨ht,rfl⟩).2.2.2.1.trans ((hcY (0,t) ⟨ht,rfl⟩).2.2.2.1.symm))
    have hzF := hz X.2.2 Y.2.2 hfX hfY (fun t ht => (hcX (0,t) ⟨ht,rfl⟩).2.2.2.2.1.trans ((hcY (0,t) ⟨ht,rfl⟩).2.2.2.2.1.symm)) (fun t ht => (hcX (0,t) ⟨ht,rfl⟩).2.2.2.2.2.trans ((hcY (0,t) ⟨ht,rfl⟩).2.2.2.2.2.symm))
    have br' : ∀ p ∈ D, |radiusSource Λ X p-radiusSource Λ Y p| ≤ p.1^2*cr*(Kr+Kw) ∧
        |partialU D (fun q => radiusSource Λ X q-radiusSource Λ Y q) p| ≤ p.1*cr*(Kr+Kw) ∧
        |partialV D (fun q => radiusSource Λ X q-radiusSource Λ Y q) p| ≤ p.1*cr*(Kr+Kw) := by
      intro p hp
      rw [partialU_sub hu (hrSx.differentiableOn one_ne_zero) (hrSy.differentiableOn one_ne_zero) hp,
        partialV_sub hu (hrSx.differentiableOn one_ne_zero) (hrSy.differentiableOn one_ne_zero) hp]
      exact br p hp
    have hjet : Kr+Kw+Kf ≤ (η^2/2)*cr*(Kr+Kw)+(η/2)*cw*(Kw+Kf)+(2/3)*η*cn*(Kr+Kf) :=
      gtCt14Uniqueness_differenceEstimate hη hcr hcw hcn (add_nonneg hKr hKw) (add_nonneg hKw hKf) (add_nonneg hKr hKf)
        (hrX2.sub hrY2) (hwX.sub hwY) (hfX.sub hfY) (hrSx.sub hrSy) (hwSx.sub hwSy) hNc
        (fun p hp => (waveSub hu hrX2 hrY2 p hp).trans (congrArg₂ (·-·) (erX p hp) (erY p hp)))
        (fun p hp => (waveSub hu hwX hwY p hp).trans (congrArg₂ (·-·) (ewX p hp) (ewY p hp)))
        (fun p hp => (flatL0_sub hη hfX hfY hp).trans (congrArg₂ (·-·) (hNx hp) (hNy hp))) hzR hzW hzF br' bw bn
    obtain ⟨hzr,hzw,hzf⟩ := absorbJets hη.le hη1 hcr hcw hcn hCr hCw hCn hcrle hcwle hcnle hKr hKw hKf hcontract hjet
    intro p hp
    have hrval := gtCt14Uniqueness_radiusDifferenceValue hη hXm hYm hp
    have hwval := gtCt14Uniqueness_zeroCentreDifference hη (hwX.of_le (by norm_num)) (hwY.of_le (by norm_num)) (fun t ht => sub_eq_zero.mp (hzW t ht).1) hp
    have hfval := gtCt14Uniqueness_zeroCentreDifference hη (hfX.of_le (by norm_num)) (hfY.of_le (by norm_num)) (fun t ht => sub_eq_zero.mp (hzF t ht).1) hp
    change |X.1 p-Y.1 p| ≤ p.1^2*Kr at hrval
    change |X.2.1 p-Y.2.1 p| ≤ p.1*Kw at hwval
    change |X.2.2 p-Y.2.2 p| ≤ p.1*Kf at hfval
    rw [hzr,mul_zero] at hrval
    rw [hzw,mul_zero] at hwval
    rw [hzf,mul_zero] at hfval
    exact Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp hrval)) (Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp hwval)) (sub_eq_zero.mp (abs_nonpos_iff.mp hfval)))
  apply gtCt14Uniqueness_of_strip hδ (show 0 < η/2 by positivity) hX hY
  intro p hp hρ
  obtain ⟨a,hsub,he⟩ := gtCt14Uniqueness_stripCover hη hηδ hp hρ
  exact hlocal a hsub he
end CriticalCollapse.SmallSet2.Unique
