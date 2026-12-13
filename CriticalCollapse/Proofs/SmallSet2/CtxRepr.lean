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

@[expose] public section
namespace CriticalCollapse.SmallSet2
open Set Abel Loc4 Loc4b SideS3 S0R Flat

/-- : the radius source in the
centre-normalised sideways equations. -/
noncomputable def radiusSource (Λ : ℝ) (X : (ℝ × ℝ → ℝ) ×
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ :=
  2 * |Λ| * Real.exp (X.2.1 p) * X.1 p

/-- : the lapse source, with both
coordinate derivatives taken within the prescribed triangle. -/
noncomputable def lapseSource (Λ t₀ δ : ℝ) (X : (ℝ × ℝ → ℝ) ×
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ :=
  partialV (deltaJ t₀ δ) X.2.2 p ^ 2 - partialU (deltaJ t₀ δ) X.2.2 p ^ 2 +
    2 * |Λ| * Real.exp (X.2.1 p)

/--: the regular scalar source QW, where R is the landed
radial average of the radius derivative. -/
noncomputable def scalarSource (t₀ δ : ℝ) (X : (ℝ × ℝ → ℝ) ×
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ :=
  (loc4R t₀ δ X.1 p)⁻¹ *
    (-partialU (deltaJ t₀ δ) (loc4R t₀ δ X.1) p * partialU (deltaJ t₀ δ) X.2.2 p +
      partialV (deltaJ t₀ δ) (loc4R t₀ δ X.1) p * partialV (deltaJ t₀ δ) X.2.2 p)

/-- Graph node CTX-REPR: both metric components of
every member of the landed uniqueness class have the D1 representation. -/
theorem ctxRepr_metric {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    EqOn X.1 (fun p => p.1 + sideD (radiusSource Λ X) p) (deltaJ t₀ δ) ∧
    EqOn X.2.1 (sideD (lapseSource Λ t₀ δ X)) (deltaJ t₀ δ) := by
  rcases hX with ⟨hr, hω, hφ, _hrpos, _hφeq, hreq, hωeq, hc⟩
  let D := deltaJ t₀ δ
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hr2 : ContDiffOn ℝ 2 X.1 D := hr.of_le (by norm_num)
  have hφU : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD hu hφ
  have hφV : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hφ
  have hω1 : ContDiffOn ℝ 1 X.2.1 D := hω.of_le (by norm_num)
  have hHr : ContDiffOn ℝ 1 (radiusSource Λ X) D :=
    (contDiffOn_const.mul hω1.exp).mul (hr.of_le (by norm_num))
  have hHω : ContDiffOn ℝ 1 (lapseSource Λ t₀ δ X) D :=
    ((hφV.pow 2).sub (hφU.pow 2)).add (contDiffOn_const.mul hω1.exp)
  have hfstU : EqOn (partialU D Prod.fst) (fun _ => 1) D := by
    intro p hp
    rw [partialU, hasFDerivWithinAt_fst.fderivWithin (hu p hp)]
    rfl
  have hfstV : EqOn (partialV D Prod.fst) (fun _ => 0) D := by
    intro p hp
    rw [partialV, hasFDerivWithinAt_fst.fderivWithin (hu p hp)]
    rfl
  have hconstU (c : ℝ) : EqOn (partialU D (fun _ => c)) (fun _ => 0) D := by
    intro p hp
    simp [partialU]
  have hconstV (c : ℝ) : EqOn (partialV D (fun _ => c)) (fun _ => 0) D := by
    intro p hp
    simp [partialV]
  have hsubU := partialU_sub hu (hr2.differentiableOn two_ne_zero)
    differentiableOn_fst
  have hsubV := partialV_sub hu (hr2.differentiableOn two_ne_zero)
    differentiableOn_fst
  have hUr : ContDiffOn ℝ 1 (partialU D X.1) D := contDiffOn_dirD hu hr2
  have hVr : ContDiffOn ℝ 1 (partialV D X.1) D := contDiffOn_dirD hu hr2
  have hUeq : EqOn (partialU D (fun p => X.1 p - p.1))
      (fun p => partialU D X.1 p - 1) D := fun p hp => by simpa only [hfstU hp] using hsubU hp
  have hVeq : EqOn (partialV D (fun p => X.1 p - p.1))
      (fun p => partialV D X.1 p - 0) D := fun p hp => by simpa only [hfstV hp] using hsubV hp
  have hrepr := (gtCtD1_kge1 t₀ hδ 0 hHr).2.2.2.1
    (fun p => X.1 p - p.1) (hr2.sub contDiffOn_fst)
    (fun p hp => by
      change partialU D (partialU D (fun p => X.1 p-p.1)) p -
        partialV D (partialV D (fun p => X.1 p-p.1)) p = _
      rw [partialU_congr hUeq hp, partialV_congr hVeq hp,
        partialU_sub hu (hUr.differentiableOn one_ne_zero) (differentiableOn_const 1) hp,
        partialV_sub hu (hVr.differentiableOn one_ne_zero) (differentiableOn_const 0) hp]
      dsimp only
      rw [hconstU 1 hp, hconstV 0 hp]
      simpa only [sub_zero, radiusSource, D] using hreq p hp)
    (fun t ht => by
      change (X.1 (0,t) - (0,t).1 = 0) ∧ partialU D (fun p => X.1 p-p.1) (0,t) = 0
      have hc' := hc (0,t) ⟨ht, rfl⟩
      exact ⟨by simpa using hc'.1, by rw [hUeq ht]; exact sub_eq_zero.mpr hc'.2.1⟩)
  constructor
  · intro p hp
    have he := hrepr hp
    dsimp only at he
    linarith
  · exact (gtCtD1_kge1 t₀ hδ 0 hHω).2.2.2.1 X.2.1 hω hωeq
      (fun t ht => ⟨(hc (0,t) ⟨ht,rfl⟩).2.2.1, (hc (0,t) ⟨ht,rfl⟩).2.2.2.1⟩)


/-- Graph node CTX-REPR: the
source radius factors as rho R, with R positive and C² throughout the triangle. -/
theorem ctxRepr_radiusFactor {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ 2 (loc4R t₀ δ X.1) (deltaJ t₀ δ) ∧
    EqOn X.1 (fun p => p.1 * loc4R t₀ δ X.1 p) (deltaJ t₀ δ) ∧
    (∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p) := by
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

/-- Graph node CTX-REPR: the regular scalar source is
C¹, and equals the continuously extended flat EPD operator on the scalar. -/
theorem ctxRepr_scalarEquation {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ 1 (scalarSource t₀ δ X) (deltaJ t₀ δ) ∧
      EqOn (flatL0 (deltaJ t₀ δ) X.2.2) (scalarSource t₀ δ X) (deltaJ t₀ δ) := by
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


/-- Graph node CTX-REPR: a globally C² Abel average
has zero extended EPD source on every positive-width triangle. This helper
is applied to a proved extension of the original C² interval datum. -/
theorem ctxRepr_abelGlobal {t₀ δ : ℝ} (hδ : 0 < δ) {G : ℝ → ℝ}
    (hG : ContDiff ℝ 2 G) :
    let A := fun p : ℝ × ℝ => flatA G p.2 p.1
    ContDiffOn ℝ 2 A (deltaJ t₀ δ) ∧
    (∀ t, (0,t) ∈ deltaJ t₀ δ → A (0,t) = G t ∧ partialU (deltaJ t₀ δ) A (0,t) = 0) ∧
    EqOn (flatL0 (deltaJ t₀ δ) A) (fun _ => 0) (deltaJ t₀ δ) := by
  let D := deltaJ t₀ δ
  let A := fun p : ℝ × ℝ => flatA G p.2 p.1
  have hA : ContDiff ℝ 2 A := (flA_C2 hG).comp (contDiff_snd.prodMk contDiff_fst)
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hAU : ContDiff ℝ 1 (partialU univ A) :=
    contDiffOn_univ.mp (contDiffOn_dirD uniqueDiffOn_univ hA.contDiffOn)
  have hAV : ContDiff ℝ 1 (partialV univ A) :=
    contDiffOn_univ.mp (contDiffOn_dirD uniqueDiffOn_univ hA.contDiffOn)
  have heU : EqOn (partialU D A) (partialU univ A) D := by
    intro p hp
    simp only [partialU, fderivWithin_univ,
      fderivWithin_eq_fderiv (hu p hp) (hA.differentiable two_ne_zero p)]
  have heV : EqOn (partialV D A) (partialV univ A) D := by
    intro p hp
    simp only [partialV, fderivWithin_univ,
      fderivWithin_eq_fderiv (hu p hp) (hA.differentiable two_ne_zero p)]
  have heUU : EqOn (partialU D (partialU D A)) (partialU univ (partialU univ A)) D := by
    intro p hp
    rw [partialU_congr heU hp]
    simp only [partialU, fderivWithin_univ,
      fderivWithin_eq_fderiv (hu p hp) (hAU.differentiable one_ne_zero p)]
  have heVV : EqOn (partialV D (partialV D A)) (partialV univ (partialV univ A)) D := by
    intro p hp
    rw [partialV_congr heV hp]
    simp only [partialV, fderivWithin_univ,
      fderivWithin_eq_fderiv (hu p hp) (hAV.differentiable one_ne_zero p)]
  have hzero : ∀ t, (0,t) ∈ D → A (0,t) = G t ∧ partialU D A (0,t) = 0 := by
    intro t ht
    refine ⟨flA_gamma G t, ?_⟩
    rw [heU ht, (Gt13.gt13_partial_sections (hA.differentiable two_ne_zero (0,t))).1]
    exact (flA_drho_gamma hG t).deriv
  refine ⟨hA.contDiffOn,hzero,?_⟩
  have he : EqOn (flatL0 D A) (fun _ => 0) (interior D) := by
    intro p hp
    have hpD := interior_subset hp
    have hρ := (SideS3.interior_sideTriangle_facts hp).1
    change (if p.1 = 0 then _ else _) = 0
    rw [ite_eq_right hρ.ne',heUU hpD,heU hpD,heVV hpD,div_eq_mul_inv]
    convert Gt13.gt13_radial_wave hG p hρ using 1
    ring
  exact he.of_subset_closure
    (continuousOn_flatL0 hδ hA.contDiffOn (fun t ht => (hzero t ht).2))
    continuousOn_const interior_subset (subset_closure_interior_deltaJ t₀ hδ)

/-- Graph node CTX-REPR: every member of the
landed uniqueness class has all three representations, without a size bound. -/
theorem ctxRepr {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    EqOn X.1 (fun p => p.1 + sideD (radiusSource Λ X) p) (deltaJ t₀ δ) ∧
    EqOn X.2.1 (sideD (lapseSource Λ t₀ δ X)) (deltaJ t₀ δ) ∧
    EqOn X.2.2 (fun p => flatA F p.2 p.1 + sideS (scalarSource t₀ δ X) p) (deltaJ t₀ δ) := by
  obtain ⟨hrrep,hωrep⟩ := ctxRepr_metric hδ hX
  refine ⟨hrrep,hωrep,?_⟩
  obtain ⟨hN,hNeq⟩ := ctxRepr_scalarEquation hδ hX
  rcases hX with ⟨_hr, _hω, hφ, _hrpos, _hφeq, _hreq, _hωeq, hc⟩
  let D := deltaJ t₀ δ
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hm : MapsTo (fun t : ℝ => ((0 : ℝ),t)) (Icc t₀ (t₀+δ)) D := by
    intro t ht
    exact ⟨le_rfl,by linarith,by simpa using ht.1,by simpa using ht.2⟩
  have hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) :=
    (hφ.comp (contDiffOn_const.prodMk contDiffOn_id) hm).congr
      (fun t ht => ((hc (0,t) ⟨hm ht,rfl⟩).2.2.2.2.1).symm)
  obtain ⟨G,hG,hGF⟩ := flACm3_extension (by linarith : t₀ < t₀+δ) 2 hF
  let A := fun p : ℝ × ℝ => flatA G p.2 p.1
  obtain ⟨hA,hAz,hAL⟩ := ctxRepr_abelGlobal hδ hG
  have hAF : EqOn A (fun p => flatA F p.2 p.1) D := by
    intro p hp
    have he := flACm3_average_eq hGF hp
    simpa only [flatThetaAverage,flatA_eq_theta,A] using he.symm
  have hz : ∀ t, (0,t) ∈ D → (X.2.2 (0,t)-A (0,t))=0 ∧
      partialU D (fun p => X.2.2 p-A p) (0,t)=0 := by
    intro t ht
    have hc' := hc (0,t) ⟨ht,rfl⟩
    have htJ : t ∈ Icc t₀ (t₀+δ) := ⟨by simpa using ht.2.2.1,by simpa using ht.2.2.2⟩
    constructor
    · dsimp only [A]
      rw [flA_gamma G t,hGF htJ]
      exact sub_eq_zero.mpr hc'.2.2.2.2.1
    · rw [partialU_sub hu (hφ.differentiableOn two_ne_zero) (hA.differentiableOn two_ne_zero) ht]
      change partialU D X.2.2 (0,t) - partialU D A (0,t) = 0
      rw [hc'.2.2.2.2.2,(hAz t ht).2,sub_self]
  have hres : EqOn (flatL0 D (fun p => X.2.2 p-A p)) (scalarSource t₀ δ X) D := by
    intro p hp
    calc
      flatL0 D (fun p => X.2.2 p-A p) p = flatL0 D X.2.2 p-flatL0 D A p :=
        flatL0_sub hδ hφ hA hp
      _ = scalarSource t₀ δ X p := by
        have hn : flatL0 D X.2.2 p = scalarSource t₀ δ X p := hNeq hp
        have ha : flatL0 D A p = 0 := hAL hp
        rw [hn,ha,sub_zero]
  have hrepr := gtCtS0R_representation_positiveWidth hδ (hφ.sub hA) hz
  intro p hp
  have he : X.2.2 p-A p = sideS (scalarSource t₀ δ X) p :=
    (hrepr hp).trans (Abel.sideS_congr hres hp)
  have ha := hAF hp
  dsimp only at ha
  linarith


/-- Graph node GT-CT-14#uniqueness:
a constant centre trace has zero frozen temporal partial at both endpoints too. -/
theorem gtCt14Uniqueness_centreConstant {t₀ δ c : ℝ} (hδ : 0 < δ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (sideTriangle t₀ δ))
    (hc : ∀ t, (0,t) ∈ sideTriangle t₀ δ → f (0,t)=c)
    {t : ℝ} (ht : (0,t) ∈ sideTriangle t₀ δ) :
    partialV (sideTriangle t₀ δ) f (0,t) = 0 := by
  have hz := centre_tangent_zero hδ ((hf.sub contDiffOn_const).differentiableOn one_ne_zero)
    (fun t ht => sub_eq_zero.mpr (hc t ht)) ht
  have he := partialV_sub (uniqueDiffOn_deltaJ t₀ hδ)
    (hf.differentiableOn one_ne_zero) (differentiableOn_const c) ht
  change partialV (sideTriangle t₀ δ) (fun p => f p-c) (0,t) = _ at he
  rw [he] at hz
  simpa only [partialV, fderivWithin_const_apply, zero_apply,sub_zero,sideTriangle,deltaJ] using hz

/-- Graph node GT-CT-14#uniqueness:
the nonlinear scalar source of every solution vanishes at the centre. -/
theorem gtCt14Uniqueness_sourceCentre {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ∀ t, (0,t) ∈ deltaJ t₀ δ → scalarSource t₀ δ X (0,t)=0 := by
  obtain ⟨hR,_hfac,_hRpos⟩ := ctxRepr_radiusFactor hδ hX
  have hc := hX.2.2.2.2.2.2.2
  have hR0 : ∀ t, (0,t) ∈ deltaJ t₀ δ → loc4R t₀ δ X.1 (0,t)=1 := by
    intro t ht
    have hj := (hc (0,t) ⟨ht,rfl⟩).2.1
    simp only [loc4R,mul_zero,hj,intervalIntegral.integral_const,sub_zero,one_smul]
  intro t ht
  have hRt := gtCt14Uniqueness_centreConstant hδ (hR.of_le (by norm_num)) hR0 ht
  change partialV (deltaJ t₀ δ) (loc4R t₀ δ X.1) (0,t) = 0 at hRt
  have hφr := (hc (0,t) ⟨ht,rfl⟩).2.2.2.2.2
  dsimp only [scalarSource]
  rw [hφr,hRt,mul_zero,zero_mul,add_zero,mul_zero]

/-- Graph node GT-CT-14#uniqueness:
the C¹ source has a finite linear vanishing bound, derived from its radial
primitive rather than assumed as an additional solution hypothesis. -/
theorem gtCt14Uniqueness_sourceLinear {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ deltaJ t₀ δ, |scalarSource t₀ δ X p| ≤ B*p.1 := by
  let D := deltaJ t₀ δ
  let N := scalarSource t₀ δ X
  have hN := (ctxRepr_scalarEquation hδ hX).1
  have hNc : ContinuousOn (partialU D N) D :=
    (contDiffOn_dirD (uniqueDiffOn_deltaJ t₀ hδ) hN).continuousOn
  let M := SideS.sideC0Norm t₀ δ (partialU D N)
  have hm : 0 ≤ M := by
    have hp : (0,t₀) ∈ D := ⟨le_rfl,by linarith,by simp,by simp; linarith⟩
    exact (abs_nonneg _).trans (SideS.abs_le_sideC0Norm hNc hp)
  refine ⟨M+1,by linarith,?_⟩
  intro p hp
  have he := radial_primitive hδ hN (gtCt14Uniqueness_sourceCentre hδ hX) hp
  change N p = p.1 * avgI 0 (partialU D N) p at he
  change |N p| ≤ (M+1)*p.1
  rw [he,abs_mul,abs_of_nonneg hp.1]
  have hb := abs_avgI_le (rhoStar_deltaJ t₀ δ) 0
    (fun q hq => SideS.abs_le_sideC0Norm hNc hq) hp
  exact (mul_le_mul_of_nonneg_left hb hp.1).trans (by nlinarith [hp.1])

/-- Graph node GT-CT-14#uniqueness:
for each arbitrary solution there is a positive strip width on which every
second derivative of phi-A[F] is at most one. The width is chosen after X. -/
theorem gtCt14Uniqueness_residualSmall {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ δ ∧
      ∀ p ∈ deltaJ t₀ δ, p.1 ≤ s/2 →
        let w := fun q : ℝ × ℝ => X.2.2 q-flatA F q.2 q.1
        |partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) w) p| ≤ 1 ∧
        |partialU (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) w) p| ≤ 1 ∧
        |partialV (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) w) p| ≤ 1 ∧
        |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) w) p| ≤ 1 := by
  obtain ⟨B,hB,hBN⟩ := gtCt14Uniqueness_sourceLinear hδ hX
  let N := scalarSource t₀ δ X
  let C := DsS3.sideC1Norm t₀ δ N
  have hN := (ctxRepr_scalarEquation hδ hX).1
  have hC : 0 ≤ C := by
    apply le_trans (b := SideS.sideC0Norm t₀ δ N)
    · exact (abs_nonneg _).trans (SideS.abs_le_sideC0Norm hN.continuousOn
        (show (0,t₀) ∈ sideTriangle t₀ δ from ⟨le_rfl,by linarith,by simp,by simp; linarith⟩))
    · exact le_max_left _ _
  let s := min δ ((B+C)⁻¹)
  have hBC : 0 < B+C := by linarith
  have hs : 0 < s := lt_min hδ (inv_pos.mpr hBC)
  refine ⟨s,hs,min_le_left _ _,?_⟩
  intro p hp hρ
  dsimp only
  have hre := (ctxRepr hδ hX).2.2
  have hw : EqOn (fun q : ℝ × ℝ => X.2.2 q-flatA F q.2 q.1) (sideS N) (deltaJ t₀ δ) := by
    intro q hq
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hre hq)
  have hb := DsS3.gtCtS3p_vanishing hδ hN hBN hp
  have hcoeff : (2*B+2*C)*p.1 ≤ 1 := by
    have hsle : s ≤ (B+C)⁻¹ := min_le_right _ _
    have hx : (B+C)*s ≤ 1 := by
      calc (B+C)*s ≤ (B+C)*(B+C)⁻¹ := mul_le_mul_of_nonneg_left hsle hBC.le
        _ = 1 := mul_inv_cancel₀ hBC.ne'
    nlinarith [mul_le_mul_of_nonneg_left hρ hBC.le]
  have hVV := partialV_congr (partialV_congr hw) hp
  have hUV := partialU_congr (partialV_congr hw) hp
  have hVU := partialV_congr (partialU_congr hw) hp
  have hUU := partialU_congr (partialU_congr hw) hp
  rw [hVV,hUV,hVU,hUU]
  exact ⟨hb.1.trans hcoeff,hb.2.1.trans hcoeff,hb.2.2.1.trans hcoeff,hb.2.2.2.trans hcoeff⟩


/-- Graph node GT-CT-14#uniqueness:
the temporal derivative at the centre is the within-interval derivative
of the centre trace, including both interval endpoints. -/
theorem gtCt14Uniqueness_traceDerivative {t₀ δ : ℝ} (hδ : 0 < δ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ))
    {t : ℝ} (ht : (0,t) ∈ deltaJ t₀ δ) :
    partialV (deltaJ t₀ δ) f (0,t) =
      derivWithin (fun s => f (0,s)) (Icc t₀ (t₀+δ)) t := by
  have hm : MapsTo (fun s : ℝ => ((0:ℝ),s)) (Icc t₀ (t₀+δ)) (deltaJ t₀ δ) := by
    intro s hs
    exact ⟨le_rfl,by linarith,by simpa using hs.1,by simpa using hs.2⟩
  have hd := (hf.differentiableOn one_ne_zero _ ht).hasFDerivWithinAt.comp_hasDerivWithinAt t
    (((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t)).hasDerivWithinAt) hm
  exact (hd.derivWithin (uniqueDiffOn_Icc (by linarith : t₀ < t₀+δ) t
    ⟨by simpa using ht.2.2.1,by simpa using ht.2.2.2⟩)).symm

/-- Graph node GT-CT-14#uniqueness:
the actual second temporal partial is the second within-interval derivative
of the centre datum. No extension regularity is assumed. -/
theorem gtCt14Uniqueness_traceSecond {t₀ δ : ℝ} (hδ : 0 < δ)
    {f : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (deltaJ t₀ δ))
    (hc : ∀ t, (0,t) ∈ deltaJ t₀ δ → f (0,t)=F t)
    {t : ℝ} (ht : (0,t) ∈ deltaJ t₀ δ) :
    partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) f) (0,t) =
      derivWithin (derivWithin F (Icc t₀ (t₀+δ))) (Icc t₀ (t₀+δ)) t := by
  let I := Icc t₀ (t₀+δ)
  have hm : ∀ s ∈ I, (0,s) ∈ deltaJ t₀ δ := by
    intro s hs
    exact ⟨le_rfl,by linarith,by simpa using hs.1,by simpa using hs.2⟩
  have hfirst : EqOn (fun s => partialV (deltaJ t₀ δ) f (0,s)) (derivWithin F I) I := by
    intro s hs
    change partialV (deltaJ t₀ δ) f (0,s) = derivWithin F I s
    rw [gtCt14Uniqueness_traceDerivative hδ (hf.of_le (by norm_num)) (hm s hs)]
    exact derivWithin_congr (fun s hs => hc s (hm s hs)) (hc s (hm s hs))
  have hVf : ContDiffOn ℝ 1 (partialV (deltaJ t₀ δ) f) (deltaJ t₀ δ) :=
    contDiffOn_dirD (uniqueDiffOn_deltaJ t₀ hδ) hf
  rw [gtCt14Uniqueness_traceDerivative hδ hVf ht]
  exact derivWithin_congr hfirst (hfirst ⟨by simpa using ht.2.2.1,by simpa using ht.2.2.2⟩)

/-- Graph node GT-CT-14#uniqueness:
every solution has the prescribed second radial centre jets for r, omega,
and phi, as consequences of its equations and centre data. -/
theorem gtCt14Uniqueness_secondCentreJets {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ∀ t, (0,t) ∈ deltaJ t₀ δ →
      partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.1) (0,t)=0 ∧
      partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.2.1) (0,t)=
        (derivWithin F (Icc t₀ (t₀+δ)) t)^2+2*|Λ| ∧
      partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.2.2) (0,t)=
        (1/2)*derivWithin (derivWithin F (Icc t₀ (t₀+δ))) (Icc t₀ (t₀+δ)) t := by
  have hN0 := gtCt14Uniqueness_sourceCentre hδ hX
  have hNL := (ctxRepr_scalarEquation hδ hX).2
  rcases hX with ⟨hr,hω,hφ,_hrpos,_hφeq,hreq,hωeq,hc⟩
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hr1 : ContDiffOn ℝ 1 X.1 D := hr.of_le (by norm_num)
  have hω1 : ContDiffOn ℝ 1 X.2.1 D := hω.of_le (by norm_num)
  have hrV : ContDiffOn ℝ 1 (partialV D X.1) D :=
    contDiffOn_dirD hu (hr.of_le (by norm_num))
  have hωV : ContDiffOn ℝ 1 (partialV D X.2.1) D := contDiffOn_dirD hu hω
  have hrV0 : ∀ t, (0,t) ∈ D → partialV D X.1 (0,t)=0 :=
    fun t ht => gtCt14Uniqueness_centreConstant hδ hr1 (fun t ht => (hc (0,t) ⟨ht,rfl⟩).1) ht
  have hωV0 : ∀ t, (0,t) ∈ D → partialV D X.2.1 (0,t)=0 :=
    fun t ht => gtCt14Uniqueness_centreConstant hδ hω1 (fun t ht => (hc (0,t) ⟨ht,rfl⟩).2.2.1) ht
  intro t ht
  have hrt0 := gtCt14Uniqueness_centreConstant hδ hrV hrV0 ht
  have hωt0 := gtCt14Uniqueness_centreConstant hδ hωV hωV0 ht
  have hφtt := gtCt14Uniqueness_traceSecond hδ hφ
    (fun t ht => (hc (0,t) ⟨ht,rfl⟩).2.2.2.2.1) ht
  have hφt : partialV D X.2.2 (0,t) = derivWithin F (Icc t₀ (t₀+δ)) t := by
    rw [gtCt14Uniqueness_traceDerivative hδ (hφ.of_le (by norm_num)) ht]
    exact derivWithin_congr (fun s hs => (hc (0,s) ⟨⟨le_rfl,by linarith,
      by simpa using hs.1,by simpa using hs.2⟩,rfl⟩).2.2.2.2.1)
      (hc (0,t) ⟨ht,rfl⟩).2.2.2.2.1
  have hcr := (hc (0,t) ⟨ht,rfl⟩).1
  have hcω := (hc (0,t) ⟨ht,rfl⟩).2.2.1
  have hcφ := (hc (0,t) ⟨ht,rfl⟩).2.2.2.2.2
  have her := hreq (0,t) ht
  have heω := hωeq (0,t) ht
  have heφ := hNL ht
  simp only [flatL0,ite_true] at heφ
  rw [hN0 t ht] at heφ
  simp only [hcr,mul_zero] at her
  simp only [hcω,Real.exp_zero,hcφ,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one] at heω
  change partialV D (partialV D X.1) (0,t)=0 at hrt0
  change partialV D (partialV D X.2.1) (0,t)=0 at hωt0
  change partialV D (partialV D X.2.2) (0,t)=_ at hφtt
  change partialU D (partialU D X.1) (0,t)-partialV D (partialV D X.1) (0,t)=0 at her
  change partialU D (partialU D X.2.1) (0,t)-partialV D (partialV D X.2.1) (0,t)=_ at heω
  change 2*partialU D (partialU D X.2.2) (0,t)-partialV D (partialV D X.2.2) (0,t)=0 at heφ
  refine ⟨by linarith,?_,by linarith⟩
  rw [hφt] at heω
  linarith


/-- Graph node GT-CT-14#uniqueness:
subtracting the radius coordinate leaves the second radial partial unchanged. -/
theorem gtCt14Uniqueness_radiusCorrection {t₀ δ : ℝ} (hδ : 0 < δ)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r (deltaJ t₀ δ)) :
    EqOn (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (fun p => r p-p.1)))
      (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) r)) (deltaJ t₀ δ) := by
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hfst : EqOn (partialU D Prod.fst) (fun _ => 1) D := by
    intro p hp
    rw [partialU,hasFDerivWithinAt_fst.fderivWithin (hu p hp)]
    rfl
  have hUr : ContDiffOn ℝ 1 (partialU D r) D := contDiffOn_dirD hu hr
  have he : EqOn (partialU D (fun p => r p-p.1)) (fun p => partialU D r p-1) D := by
    intro p hp
    have hh := partialU_sub hu (hr.differentiableOn two_ne_zero) differentiableOn_fst hp
    change partialU D (fun p => r p-p.1) p = partialU D r p-partialU D Prod.fst p at hh
    simpa only [hfst hp] using hh
  intro p hp
  change partialU D (partialU D (fun p => r p-p.1)) p = _
  rw [partialU_congr he hp,partialU_sub hu (hUr.differentiableOn one_ne_zero)
    (differentiableOn_const 1) hp]
  change partialU D (partialU D r) p-partialU D (fun _ => 1) p = _
  simp [partialU,D]

/-- Graph node GT-CT-14#uniqueness:
the third radial radius jet is forced to be 2|Lambda| at the centre. -/
theorem gtCt14Uniqueness_thirdCentreJet {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ∀ t, (0,t) ∈ deltaJ t₀ δ → partialU (deltaJ t₀ δ)
      (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.1)) (0,t)=2*|Λ| := by
  have hrepr := (ctxRepr hδ hX).1
  rcases hX with ⟨hr,hω,_hφ,_hrpos,_hφeq,_hreq,_hωeq,hc⟩
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hHr : ContDiffOn ℝ 2 (radiusSource Λ X) D :=
    (contDiffOn_const.mul hω.exp).mul (hr.of_le (by norm_num))
  have hcorr : EqOn (fun p => X.1 p-p.1) (sideD (radiusSource Λ X)) D := by
    intro p hp
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hrepr hp)
  have hcor2 := gtCt14Uniqueness_radiusCorrection hδ (hr.of_le (by norm_num))
  intro t ht
  have hcr := (hc (0,t) ⟨ht,rfl⟩).1
  have hcrρ := (hc (0,t) ⟨ht,rfl⟩).2.1
  have hcω := (hc (0,t) ⟨ht,rfl⟩).2.2.1
  have hsource : partialU D (radiusSource Λ X) (0,t)=2*|Λ| := by
    have hrd := (hr.differentiableOn (by norm_num) (0,t) ht).hasFDerivWithinAt
    have hωd := (hω.differentiableOn two_ne_zero (0,t) ht).hasFDerivWithinAt
    have hd := ((hωd.exp.const_mul (2*|Λ|)).mul hrd).fderivWithin (hu (0,t) ht)
    have he := congrArg (fun L => L (1,0)) hd
    change partialU D (radiusSource Λ X) (0,t) = _ at he
    change fderivWithin ℝ X.1 (deltaJ t₀ δ) (0,t) (1,0)=1 at hcrρ
    simpa only [hcr,hcω,Real.exp_zero,smul_apply,smul_eq_mul,
      add_apply,zero_mul,zero_add,add_zero,one_mul,hcrρ,mul_one] using he
  calc partialU D (partialU D (partialU D X.1)) (0,t) =
        partialU D (partialU D (partialU D (fun p => X.1 p-p.1))) (0,t) :=
      (partialU_congr hcor2 ht).symm
    _ = partialU D (partialU D (partialU D (sideD (radiusSource Λ X)))) (0,t) :=
      partialU_congr (partialU_congr (partialU_congr hcorr)) ht
    _ = partialU D (radiusSource Λ X) (0,t) := gtCtD1_gammaThird t₀ hδ 0 hHr ht
    _ = 2*|Λ| := hsource

/-- Graph node GT-CT-14#uniqueness:
positivity and compactness supply the uniform nondegenerate radius lower bound
off any positive-width centre strip. -/
theorem gtCt14Uniqueness_offStripRadius {Λ t₀ δ s : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hs : 0 < s)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ p ∈ deltaJ t₀ δ, s/2 ≤ p.1 → 2*r₀ ≤ X.1 p := by
  obtain ⟨hR,hfac,hRpos⟩ := ctxRepr_radiusFactor hδ hX
  have hne : (deltaJ t₀ δ).Nonempty :=
    ⟨(0,t₀),le_rfl,by linarith,by simp,by simp; linarith⟩
  obtain ⟨q,hq,hmin⟩ := (isCompact_deltaJ t₀ δ).exists_isMinOn hne hR.continuousOn
  have hRq := hRpos q hq
  refine ⟨loc4R t₀ δ X.1 q*s/4,by positivity,?_⟩
  intro p hp hps
  rw [hfac hp]
  have hm := hmin hp
  nlinarith [mul_le_mul_of_nonneg_right hm hp.1,
    mul_le_mul_of_nonneg_left hps (hRpos q hq).le]


open _root_.CriticalCollapse.Inv Loc4D3

/-- Graph node GT-CT-14#uniqueness:
a common metric bound above any prescribed baseline is chosen after both solutions and before any desired
smallness threshold. Both scalar remainders satisfy the unit second-jet bound
on a common positive-width strip below that threshold. This is the input
preparation for the still-unproved nonlinear contraction comparison. -/
theorem gtCt14Uniqueness_commonBounds {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (M₀ : ℝ)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) :
    ∃ M : ℝ, M₀ ≤ M ∧
      (∀ Z, Z=X ∨ Z=Y → fieldOrderNorm 3 (deltaJ t₀ δ) Z.1 ≤ M ∧
        fieldOrderNorm 2 (deltaJ t₀ δ) Z.2.1 ≤ M) ∧
      ∀ σ : ℝ, 0 < σ → ∃ s : ℝ, 0 < s ∧ s ≤ δ ∧ s ≤ σ ∧
        ∀ Z, Z=X ∨ Z=Y → ∀ p ∈ deltaJ t₀ δ, p.1 ≤ s/2 →
          let w := fun q : ℝ × ℝ => Z.2.2 q-flatA F q.2 q.1
          |partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) w) p| ≤ 1 ∧
          |partialU (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) w) p| ≤ 1 ∧
          |partialV (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) w) p| ≤ 1 ∧
          |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) w) p| ≤ 1 := by
  let D := deltaJ t₀ δ
  let B : ℝ := max M₀ 0
  let M := B+fieldOrderNorm 3 D X.1+fieldOrderNorm 3 D Y.1+
    fieldOrderNorm 2 D X.2.1+fieldOrderNorm 2 D Y.2.1
  have hB : 0 ≤ B := le_max_right _ _
  have hM₀ : M₀ ≤ B := le_max_left _ _
  have hx3 := fieldOrderNorm_nonneg 3 D X.1
  have hy3 := fieldOrderNorm_nonneg 3 D Y.1
  have hx2 := fieldOrderNorm_nonneg 2 D X.2.1
  have hy2 := fieldOrderNorm_nonneg 2 D Y.2.1
  refine ⟨M,by dsimp only [M]; linarith,?_,?_⟩
  · intro Z hZ
    rcases hZ with rfl | rfl <;> constructor <;> dsimp only [M] <;> linarith
  · obtain ⟨sx,hsx,hsxδ,hxb⟩ := gtCt14Uniqueness_residualSmall hδ hX
    obtain ⟨sy,hsy,_hsyδ,hyb⟩ := gtCt14Uniqueness_residualSmall hδ hY
    intro σ hσ
    let s := min σ (min sx sy)
    have hs : 0 < s := lt_min hσ (lt_min hsx hsy)
    have hsx' : s ≤ sx := (min_le_right _ _).trans (min_le_left _ _)
    have hsy' : s ≤ sy := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨s,hs,hsx'.trans hsxδ,min_le_left _ _,?_⟩
    intro Z hZ p hp hρ
    rcases hZ with rfl | rfl
    · exact hxb p hp (by linarith)
    · exact hyb p hp (by linarith)


/-- Graph node GT-CT-14#uniqueness:
R has centre value one and stays at least one half on a uniform positive strip.
The strip is derived from compactness and may depend on the solution. -/
theorem gtCt14Uniqueness_radiusHalfStrip {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ δ ∧ ∀ p ∈ deltaJ t₀ δ, p.1 ≤ s/2 →
      1/2 ≤ loc4R t₀ δ X.1 p ∧ p.1/2 ≤ X.1 p := by
  obtain ⟨hR,hfac,_hRpos⟩ := ctxRepr_radiusFactor hδ hX
  have hc := hX.2.2.2.2.2.2.2
  have hR0 : ∀ t, (0,t) ∈ deltaJ t₀ δ → loc4R t₀ δ X.1 (0,t)=1 := by
    intro t ht
    have hj := (hc (0,t) ⟨ht,rfl⟩).2.1
    simp only [loc4R,mul_zero,hj,intervalIntegral.integral_const,sub_zero,one_smul]
  have huc := (isCompact_deltaJ t₀ δ).uniformContinuousOn_of_continuous hR.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η,hη,he⟩ := huc (1/2) (by norm_num)
  refine ⟨min δ η,lt_min hδ hη,min_le_left _ _,?_⟩
  intro p hp hps
  have hcD : (0,p.2) ∈ deltaJ t₀ δ :=
    ⟨le_rfl,by linarith,by linarith [hp.2.2.1,hp.1],by linarith [hp.2.2.2,hp.1]⟩
  have hdist : dist p (0,p.2) < η := by
    simp only [Prod.dist_eq,Real.dist_eq,sub_zero,sub_self,abs_zero,
      abs_of_nonneg hp.1,max_eq_left hp.1]
    linarith [min_le_right δ η]
  have hr := he p hp (0,p.2) hcD hdist
  rw [hR0 p.2 hcD,Real.dist_eq] at hr
  have hh : 1/2 ≤ loc4R t₀ δ X.1 p := by linarith [(abs_lt.mp hr).1]
  exact ⟨hh,by rw [hfac hp]; nlinarith [mul_le_mul_of_nonneg_left hh hp.1]⟩

/-- Graph node GT-CT-14#uniqueness:
radial and temporal first derivatives of the radius difference have the small
factor rho times its second-order seminorm, derived from the common centre jet. -/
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


/-- Graph node GT-CT-14#uniqueness:
the radial averaging operator respects subtraction of continuous functions. -/
theorem gtCt14Uniqueness_avgSub {D : Set (ℝ × ℝ)} (hstar : RhoStar D) (a : ℕ)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f D) (hg : ContinuousOn g D) :
    EqOn (avgI a (fun p => f p-g p)) (fun p => avgI a f p-avgI a g p) D := by
  intro p hp
  dsimp only [avgI]
  simp only [mul_sub]
  exact intervalIntegral.integral_sub (intI hstar a hf hp) (intI hstar a hg hp)

/-- Graph node GT-CT-14#uniqueness:
R_X-R_Y is exactly the radial average of the first radius difference. -/
theorem gtCt14Uniqueness_factorDifference_eq {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) :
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

/-- Graph node GT-CT-14#uniqueness:
the radius-factor difference is controlled in C¹ by the second radius-difference
seminorm, and its value gains the small factor delta/2. -/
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


/-- Graph node GT-CT-14#uniqueness:
the first differences of either scalar component are bounded by their actual
within-domain first-order difference seminorm. -/
theorem gtCt14Uniqueness_firstDifference {t₀ δ : ℝ} (hδ : 0 < δ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ))
    (hg : ContDiffOn ℝ 1 g (deltaJ t₀ δ)) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    |partialU (deltaJ t₀ δ) f p-partialU (deltaJ t₀ δ) g p| ≤
      fieldOrderNorm 1 (deltaJ t₀ δ) (fun q => f q-g q) ∧
    |partialV (deltaJ t₀ δ) f p-partialV (deltaJ t₀ δ) g p| ≤
      fieldOrderNorm 1 (deltaJ t₀ δ) (fun q => f q-g q) := by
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

/-- Graph node GT-CT-14#uniqueness:
product differences split into one difference in each factor. -/
theorem gtCt14Uniqueness_productDifference (a b c d : ℝ) :
    |a*b-c*d| ≤ |a| * |b-d|+|d| * |a-c| := by
  have he : a*b-c*d=a*(b-d)+(a-c)*d := by ring
  rw [he]
  calc _ ≤ |a*(b-d)|+|(a-c)*d| := abs_add_le _ _
    _ = _ := by rw [abs_mul,abs_mul]; ring

/-- Graph node GT-CT-14#uniqueness:
positive reciprocal differences have the exact algebraic denominator bound. -/
theorem gtCt14Uniqueness_inverseDifference {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    |A⁻¹-B⁻¹|=A⁻¹*B⁻¹*|A-B| := by
  have he : A⁻¹-B⁻¹=(B-A)*(A⁻¹*B⁻¹) := by field_simp
  rw [he,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hA),abs_of_pos (inv_pos.mpr hB),abs_sub_comm]
  ring

/-- Graph node GT-CT-14#uniqueness:
the scalar-source comparison is Lipschitz in the radius factor C¹ jet and the
scalar C¹ jet. All coefficients remain explicit for later compactness bounds. -/
theorem gtCt14Uniqueness_scalarAlgebra {A B u v x y a b c d K L τ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hK : 0 ≤ K) (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (hAB : |A-B| ≤ τ*K) (hu : |u-x| ≤ K) (hv : |v-y| ≤ K)
    (ha : |a-c| ≤ L) (hb : |b-d| ≤ L) :
    |A⁻¹*(-u*a+v*b)-B⁻¹*(-x*c+y*d)| ≤
      (A⁻¹*(|u|+|v|+|c|+|d|)+A⁻¹*B⁻¹*|-x*c+y*d| * τ)*(K+L) := by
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


/-- (the difference comparison of step 5):
an explicit continuous coefficient controlling the nonlinear scalar source in
the low-order difference jets. Its inverse factors are legitimate by r>0 and RC. -/
noncomputable def scalarComparisonCoefficient (t₀ δ : ℝ)
    (X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ :=
  let D := deltaJ t₀ δ
  let R := loc4R t₀ δ X.1
  let T := loc4R t₀ δ Y.1
  (R p)⁻¹*(|partialU D R p|+|partialV D R p|+|partialU D Y.2.2 p|+|partialV D Y.2.2 p|)+
    (R p)⁻¹*(T p)⁻¹*|-partialU D T p*partialU D Y.2.2 p+
      partialV D T p*partialV D Y.2.2 p| * (δ/2)

/-- Graph node GT-CT-14#uniqueness:
the explicit scalar-source comparison coefficient is continuous on the original
closed triangle; compactness therefore supplies its finite global bound. -/
theorem gtCt14Uniqueness_comparisonCoefficientContinuous {Λ t₀ δ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) :
    ContinuousOn (scalarComparisonCoefficient t₀ δ X Y) (deltaJ t₀ δ) := by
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

/-- Graph node GT-CT-14#uniqueness:
for two arbitrary source solutions, the nonlinear scalar-source difference is
bounded by a finite coefficient times the C² radius and C¹ scalar difference jets.
The coefficient is chosen after the solutions; there is no extra bound hypothesis. -/
theorem gtCt14Uniqueness_scalarSourceDifference {Λ t₀ δ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) :
    ∃ C : ℝ, C=SideS.sideC0Norm t₀ δ (scalarComparisonCoefficient t₀ δ X Y) ∧ 0 ≤ C ∧ ∀ p ∈ deltaJ t₀ δ,
      |scalarSource t₀ δ X p-scalarSource t₀ δ Y p| ≤
        C*(fieldOrderNorm 2 (deltaJ t₀ δ) (fun q => X.1 q-Y.1 q)+
          fieldOrderNorm 1 (deltaJ t₀ δ) (fun q => X.2.2 q-Y.2.2 q)) := by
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


/-- Graph node GT-CT-14#uniqueness:
common centre values force the value difference to gain rho against the first
within-domain difference seminorm. -/
theorem gtCt14Uniqueness_zeroCentreDifference {t₀ δ : ℝ} (hδ : 0 < δ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ))
    (hg : ContDiffOn ℝ 1 g (deltaJ t₀ δ))
    (hc : ∀ t, (0,t) ∈ deltaJ t₀ δ → f (0,t)=g (0,t))
    {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    |f p-g p| ≤ p.1*fieldOrderNorm 1 (deltaJ t₀ δ) (fun q => f q-g q) := by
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

/-- Graph node GT-CT-14#uniqueness:
the elementary square-difference bound used for the lapse source. -/
theorem gtCt14Uniqueness_squareDifference (a b : ℝ) :
    |a^2-b^2| ≤ (|a|+|b|)*|a-b| := by
  have he := gtCt14Uniqueness_productDifference a a b b
  simpa only [pow_two,add_mul] using he

/-- Graph node GT-CT-14#uniqueness:
the lapse-source comparison in real jet variables, including the exponential
term with its explicit Lipschitz coefficient. -/
theorem gtCt14Uniqueness_lapseAlgebra {Λ A B a b c d K L τ : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (hAB : |A-B| ≤ τ*K) (ha : |a-c| ≤ L) (hb : |b-d| ≤ L) :
    |(a^2-b^2+2*|Λ| * Real.exp A)-(c^2-d^2+2*|Λ| * Real.exp B)| ≤
      (|a|+|c|+|b|+|d|+2*|Λ| * Real.exp (|A|+|B|)*τ)*(K+L) := by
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

/--: an explicit coefficient for the
lapse-source comparison, formed from continuous jets of the two solutions. -/
noncomputable def lapseComparisonCoefficient (Λ t₀ δ : ℝ)
    (X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ :=
  |partialV (deltaJ t₀ δ) X.2.2 p|+|partialV (deltaJ t₀ δ) Y.2.2 p|+
    |partialU (deltaJ t₀ δ) X.2.2 p|+|partialU (deltaJ t₀ δ) Y.2.2 p|+
    2*|Λ| * Real.exp (|X.2.1 p|+|Y.2.1 p|)*(δ/2)

/-- Graph node GT-CT-14#uniqueness:
for two arbitrary source solutions, the lapse-source difference is bounded by a
finite coefficient times the C¹ lapse and scalar difference seminorms. -/
theorem gtCt14Uniqueness_lapseSourceDifference {Λ t₀ δ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) :
    ∃ C : ℝ, C=SideS.sideC0Norm t₀ δ (lapseComparisonCoefficient Λ t₀ δ X Y) ∧ 0 ≤ C ∧ ∀ p ∈ deltaJ t₀ δ,
      |lapseSource Λ t₀ δ X p-lapseSource Λ t₀ δ Y p| ≤
        C*(fieldOrderNorm 1 (deltaJ t₀ δ) (fun q => X.2.1 q-Y.2.1 q)+
          fieldOrderNorm 1 (deltaJ t₀ δ) (fun q => X.2.2 q-Y.2.2 q)) := by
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


/-- Graph node GT-CT-14#uniqueness:
the radius value difference gains rho squared against its second-order norm. -/
theorem gtCt14Uniqueness_radiusDifferenceValue {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ)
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
        have hv := (gtCt14Uniqueness_radiusDifferenceFirst hδ hX hY (scaleRho s p) hsp).1
        change |partialU D d (scaleRho s p)| ≤ s*p.1*K at hv
        simpa only [Real.norm_eq_abs] using hv.trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp.1 hs'.2) hK))
    simpa only [avgI,pow_zero,one_mul,sub_zero,abs_one,mul_one,Real.norm_eq_abs] using hh
  change d p=p.1*avgI 0 (partialU D d) p at he
  change |d p| ≤ p.1^2*K
  rw [he,abs_mul,abs_of_nonneg hp.1]
  nlinarith [mul_le_mul_of_nonneg_left hb hp.1]

/-- Graph node GT-CT-14#uniqueness:
the differentiated radius source has its expected product form for every
within-domain direction. -/
theorem gtCt14Uniqueness_radiusSourceDerivative {Λ t₀ δ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (e : ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    dirD (deltaJ t₀ δ) e (radiusSource Λ X) p =
      2*|Λ| * Real.exp (X.2.1 p)*(dirD (deltaJ t₀ δ) e X.1 p+
        X.1 p*dirD (deltaJ t₀ δ) e X.2.1 p) := by
  have hr := (hX.1.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have hw := (hX.2.1.differentiableOn two_ne_zero p hp).hasFDerivWithinAt
  have hd := ((hw.exp.const_mul (2*|Λ|)).mul hr).fderivWithin
    (uniqueDiffOn_deltaJ t₀ hδ p hp)
  change fderivWithin ℝ (radiusSource Λ X) (deltaJ t₀ δ) p = _ at hd
  change fderivWithin ℝ (radiusSource Λ X) (deltaJ t₀ δ) p e = _
  rw [hd]
  simp only [add_apply,smul_apply,smul_eq_mul,dirD]
  ring

/-- Graph node GT-CT-14#uniqueness:
the radius-source product and its directional derivative gain respectively
rho squared and rho in the low-order difference norm. -/
theorem gtCt14Uniqueness_radiusAlgebra {A B r s dr ds dw dz R S Dr Dw E ρ τ K L : ℝ}
    (hρ : 0 ≤ ρ) (hρτ : ρ ≤ τ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hDr : 0 ≤ Dr) (hDw : 0 ≤ Dw) (hE : 0 ≤ E)
    (hr : |r| ≤ ρ*R) (hs : |s| ≤ ρ*S) (hrs : |r-s| ≤ ρ^2*K)
    (hdr : |dr-ds| ≤ ρ*K) (hdw : |dw-dz| ≤ L)
    (hds : |ds| ≤ Dr) (hdz : |dz| ≤ Dw) (he : |Real.exp A-Real.exp B| ≤ E*ρ*L) :
    |Real.exp A*r-Real.exp B*s| ≤ ρ^2*(Real.exp A+S*E)*(K+L) ∧
    |Real.exp A*(dr+r*dw)-Real.exp B*(ds+s*dz)| ≤
      ρ*(Real.exp A*(1+τ*Dw)+Real.exp A*R+Dr*E+τ*S*Dw*E)*(K+L) := by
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


/--: an explicit continuous coefficient
for the radius source and its first derivatives in the low-order comparison. -/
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

/-- Graph node GT-CT-14#uniqueness:
the radius comparison coefficient is continuous on the original closed domain. -/
theorem gtCt14Uniqueness_radiusCoefficientContinuous {Λ t₀ δ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) :
    ContinuousOn (radiusComparisonCoefficient Λ t₀ δ X Y) (deltaJ t₀ δ) := by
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

/-- Graph node GT-CT-14#uniqueness:
the radius-source difference gains rho squared, and both first partials gain
rho, against the C² radius and C¹ lapse difference seminorms. The coefficient
is derived from the two solutions and compactness, with no bound hypothesis. -/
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


/-- Graph node GT-CT-14#uniqueness (L.377–378): first within-domain
partials agree after restriction to a uniquely differentiable subdomain. -/
theorem gtCt14Uniqueness_firstPartialRestriction {D E : Set (ℝ × ℝ)}
    (hsub : E ⊆ D) (hE : UniqueDiffOn ℝ E) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f D) {p : ℝ × ℝ} (hp : p ∈ E) :
    partialU E f p=partialU D f p ∧ partialV E f p=partialV D f p := by
  have he := fderivWithin_subset hsub (hE p hp) (hf.differentiableOn one_ne_zero p (hsub hp))
  exact ⟨congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) he,
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) he⟩

/-- Graph node GT-CT-14#uniqueness (L.377–378): the normalized radius
and its first jet on a subtriangle are the restrictions of those on the original
triangle; thus the comparison coefficients do not develop new inverse factors. -/
theorem gtCt14Uniqueness_factorRestriction {t₀ δ a η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hsub : deltaJ a η ⊆ deltaJ t₀ δ) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (deltaJ t₀ δ)) :
    EqOn (loc4R a η r) (loc4R t₀ δ r) (deltaJ a η) ∧
    EqOn (partialU (deltaJ a η) (loc4R a η r))
      (partialU (deltaJ t₀ δ) (loc4R t₀ δ r)) (deltaJ a η) ∧
    EqOn (partialV (deltaJ a η) (loc4R a η r))
      (partialV (deltaJ t₀ δ) (loc4R t₀ δ r)) (deltaJ a η) := by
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

/-- Graph node GT-CT-14#uniqueness (L.375–378): all three explicit nonlinear
comparison coefficients on any translated subtriangle are bounded by their
original-domain coefficients. This is uniform over the subtriangle centre. -/
theorem gtCt14Uniqueness_restrictCoefficients {Λ t₀ δ a η : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hsub : deltaJ a η ⊆ deltaJ t₀ δ)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) :
    ∀ p ∈ deltaJ a η,
      scalarComparisonCoefficient a η X Y p ≤ scalarComparisonCoefficient t₀ δ X Y p ∧
      lapseComparisonCoefficient Λ a η X Y p ≤ lapseComparisonCoefficient Λ t₀ δ X Y p ∧
      radiusComparisonCoefficient Λ a η X Y p ≤ radiusComparisonCoefficient Λ t₀ δ X Y p := by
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


/-- Graph node GT-CT-14#uniqueness (L.375–378): pointwise coefficient
restriction implies a uniform comparison of their C⁰ norms. -/
theorem gtCt14Uniqueness_coefficientNormRestriction {t₀ δ a η : ℝ} (hδ : 0 < δ)
    (hsub : deltaJ a η ⊆ deltaJ t₀ δ) {f g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (deltaJ t₀ δ))
    (hf0 : ∀ p ∈ deltaJ a η, 0 ≤ f p) (hfg : ∀ p ∈ deltaJ a η, f p ≤ g p) :
    SideS.sideC0Norm a η f ≤ SideS.sideC0Norm t₀ δ g := by
  apply Real.sSup_le
  · rintro z ⟨p,hp,rfl⟩
    change |f p| ≤ SideS.sideC0Norm t₀ δ g
    rw [abs_of_nonneg (hf0 p hp)]
    exact (hfg p hp).trans ((le_abs_self _).trans (SideS.abs_le_sideC0Norm hg (hsub hp)))
  · exact (abs_nonneg _).trans (SideS.abs_le_sideC0Norm hg
      (show (0,t₀) ∈ sideTriangle t₀ δ from ⟨le_rfl,by linarith,by simp,by simp; linarith⟩))

/-- Graph node GT-CT-14#uniqueness (L.375–378): the explicit constants
in all three source-difference estimates can be fixed on the original triangle
before choosing any translated subtriangle or its width. -/
theorem gtCt14Uniqueness_uniformCoefficientNorms {Λ t₀ δ a η : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hsub : deltaJ a η ⊆ deltaJ t₀ δ)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) :
    SideS.sideC0Norm a η (scalarComparisonCoefficient a η X Y) ≤
      SideS.sideC0Norm t₀ δ (scalarComparisonCoefficient t₀ δ X Y) ∧
    SideS.sideC0Norm a η (lapseComparisonCoefficient Λ a η X Y) ≤
      SideS.sideC0Norm t₀ δ (lapseComparisonCoefficient Λ t₀ δ X Y) ∧
    SideS.sideC0Norm a η (radiusComparisonCoefficient Λ a η X Y) ≤
      SideS.sideC0Norm t₀ δ (radiusComparisonCoefficient Λ t₀ δ X Y) := by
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

end CriticalCollapse.SmallSet2
