module

public import CriticalCollapse.Proofs.GtMisc.LowEstimate

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set Abel Loc4 Loc4b Loc4D3 SmallSet2 SideS3 S0R
open _root_.CriticalCollapse.Inv

/-- Graph node GT-CT-14L: metric difference
lemma for arbitrary centre traces; adapted from the landed SmallSet2 proof,
which uses only the common metric centre conditions. -/
theorem gtCt14L_radiusDifferenceFirst {Λ t₀ δ : ℝ} {F G : ℝ → ℝ} (hδ : 0 < δ)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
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

/-- Graph node GT-CT-14L: metric difference
lemma for arbitrary centre traces; adapted from the landed SmallSet2 proof,
which uses only the common metric centre conditions. -/
theorem gtCt14L_factorDifference_eq {Λ t₀ δ : ℝ} {F G : ℝ → ℝ} (hδ : 0 < δ)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    EqOn (loc4R t₀ δ (fun p => X.1 p-Y.1 p))
      (fun p => loc4R t₀ δ X.1 p-loc4R t₀ δ Y.1 p) (deltaJ t₀ δ) := by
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

/-- Graph node GT-CT-14L: metric difference
lemma for arbitrary centre traces; adapted from the landed SmallSet2 proof,
which uses only the common metric centre conditions. -/
theorem gtCt14L_factorDifferenceBounds {Λ t₀ δ : ℝ} {F G : ℝ → ℝ} (hδ : 0 < δ)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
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
  have hReq := gtCt14L_factorDifference_eq hδ hX hY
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
    exact ((gtCt14L_radiusDifferenceFirst hδ hX hY q hq).1).trans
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

/-- Graph node GT-CT-14L: metric difference
lemma for arbitrary centre traces; adapted from the landed SmallSet2 proof,
which uses only the common metric centre conditions. -/
theorem gtCt14L_radiusDifferenceValue {Λ t₀ δ : ℝ} {F G : ℝ → ℝ} (hδ : 0 < δ)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    |X.1 p-Y.1 p| ≤ p.1^2*fieldOrderNorm 2 (deltaJ t₀ δ) (fun q => X.1 q-Y.1 q) := by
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
        have hv := (gtCt14L_radiusDifferenceFirst hδ hX hY (scaleRho s p) hsp).1
        change |partialU D d (scaleRho s p)| ≤ s*p.1*K at hv
        simpa only [Real.norm_eq_abs] using hv.trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp.1 hs'.2) hK))
    simpa only [avgI,pow_zero,one_mul,sub_zero,abs_one,mul_one,Real.norm_eq_abs] using hh
  change d p=p.1*avgI 0 (partialU D d) p at he
  change |d p| ≤ p.1^2*K
  rw [he,abs_mul,abs_of_nonneg hp.1]
  nlinarith [mul_le_mul_of_nonneg_left hb hp.1]

end CriticalCollapse.GtMisc
