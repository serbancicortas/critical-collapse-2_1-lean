module

public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c_in_convergence
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_bondi_differences
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv
public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.BnChainE.EqualRadius
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_c_in_convergence.Geometry
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_c_in_convergence.Background
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder
public import CriticalCollapse.Proofs.RiEps.BondiFieldBridge
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData GammaCe Ri211 RiEps RrChainA RrChainB Gt36
open scoped Function

/-- Restriction of the actual perturbed Bondi scalar to its closed incoming
interval, including its centre and its outer endpoint. -/
private theorem perturbed_profile {u a c Λ ε : ℝ} {O r φ : ℝ × ℝ → ℝ}
    (hua : u ≤ a) (hb : u < vCurveEps c Λ ε u) :
    let D := regionIEps u a c Λ ε
    let b := vCurveEps c Λ ε u
    let B := bondiMap r '' D
    let f := φ ∘ Function.invFunOn (bondiMap r) D
    let R := r (u,b)
    let J := Icc 0 R
    IsDoubleNullSolution 3 Λ D O r φ →
    HasCenterData D (phiCenterLog (cEps c ε)) O r φ →
    (∀ p ∈ D, 0 < partialV D r p) →
    0 < R ∧ (fun v => r (u,v)) '' Icc u b = J ∧
    (∀ ρ, (u,ρ) ∈ B ↔ ρ ∈ J) ∧
    f (u,0) = (1-ε)*phiCenterLog c u ∧
    ContDiffOn ℝ 3 (fun ρ => f (u,ρ)) J ∧
    ∀ j ≤ 3, ∀ ρ ∈ J,
      iteratedDerivWithin j (fun x => f (u,x)) J ρ = ((partialV B)^[j] f) (u,ρ) := by
  intro D b B f R J hs hd hv
  have hseg : ∀ v ∈ Icc u b, (u,v) ∈ D :=
    fun _ hv' => ⟨le_rfl,hua,hv'.1,hv'.2⟩
  have h0 := hseg u ⟨le_rfl,hb.le⟩
  have hz : r (u,u) = 0 := (hd.1 _ h0).2.mpr rfl
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  obtain ⟨hm,him⟩ := rr63F_sourceRadialImage hr1 hseg (fun v hv' => hv _ (hseg v hv'))
  have hR : 0 < R := by simpa only [hz] using hm ⟨le_rfl,hb.le⟩ ⟨hb.le,le_rfl⟩ hb
  have hI : (fun v => r (u,v)) '' Icc u b = J := by rw [him hb.le,hz]
  have hmem : ∀ ρ, (u,ρ) ∈ B ↔ ρ ∈ J := by
    intro ρ
    rw [← hI]
    constructor
    · rintro ⟨⟨w,v⟩,hp,he⟩
      have hw : w = u := congrArg Prod.fst he
      subst w
      exact ⟨v,⟨hp.2.2.1,hp.2.2.2⟩,congrArg Prod.snd he⟩
    · rintro ⟨v,hv',rfl⟩
      exact mem_image_of_mem (bondiMap r) (hseg v hv')
  obtain ⟨hc,hslices⟩ := epsilonRegion_compact_slices u a c Λ ε
  have hChart := gt36_compact_chart hs.2.1 hc hslices hs.2.2.2.1 hv
  have hf0 : f (u,0) = (1-ε)*phiCenterLog c u := by
    have hc0 : bondiMap r (u,u) = (u,0) := Prod.ext rfl hz
    rw [← hc0]
    change φ (Function.invFunOn (bondiMap r) D (bondiMap r (u,u))) = _
    rw [hChart.1.injOn.leftInvOn_invFunOn h0,(hd.2 _ h0 rfl).2.1]
    unfold phiCenterLog cEps
    ring
  obtain ⟨hf,hjets,_⟩ := rr63F_compactRadialProfile hb hs.2.1 hr1 hs.2.2.2.2.1 hv
    (hChart.2.2.2.2.of_le (by norm_num)) hseg
  exact ⟨hR,hI,hmem,hf0,by simpa only [J,R,b,B,f,hz,Function.comp_def] using hf,
    by simpa only [J,R,b,B,f,hz,Function.comp_def] using hjets⟩

/-- Region I incoming convergence on the original Bondi image, conditional on
the three audited predecessor statements. -/
theorem P_region_i_epsilon_proposition_c_in_convergence_of_skel
    (h_P_region_i_epsilon_proposition_bondi_differences :
      Skel.P_region_i_epsilon_proposition_bondi_differences)
    (h_P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv :
      Skel.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv)
    (h_P_region_i_epsilon_proposition_existence_and_weighted_c3 :
      Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3) :
    Skel.P_region_i_epsilon_proposition_c_in_convergence := by
  intro n hn Λ hΛ
  obtain ⟨ηB,hηB,HB⟩ := h_P_region_i_epsilon_proposition_bondi_differences n hn Λ hΛ
  obtain ⟨ηD,hηD,HD⟩ := h_P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv n hn Λ hΛ
  -- Fix a common admissible loss so the final constant is independent of the requested η.
  let η := min ηB ηD
  have hη : 0 < η := lt_min hηB hηD
  obtain ⟨UB,hUB,eB,heB,heBn,CB,hCB,HB⟩ := HB η ⟨hη,min_le_left _ _⟩
  obtain ⟨UD,hUD,eD,heD,_,CD,hCD,HD⟩ := HD η ⟨hη,min_le_right _ _⟩
  obtain ⟨US,hUS,eS,heS,_,_,_,HS⟩ := h_P_region_i_epsilon_proposition_existence_and_weighted_c3 n hn Λ hΛ
  let c₀ := b0c n
  have hc₀ : c₀^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := b0c_sq_eq n hn
  have hc : 0 < c₀^2 := by have := b0Par_c_pos n hn; positivity
  have hc1 : c₀^2 ≤ 1 := (b0Par_c_sq_mem n hn).1.2.le
  obtain ⟨UG,hUG,_,hUG1,HG⟩ := regionI_curve_inward_margin hc hc1 hΛ CD hCD
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hΛ
  obtain ⟨UR,hUR,HR⟩ := regionI_reference_profile hn hΛ
  let U := min (min UB UD) (min US (min UG (min UO UR)))
  let e := min (1/16 : ℝ) (min eB (min eD eS))
  have hU : 0 < U := lt_min (lt_min hUB hUD) (lt_min hUS (lt_min hUG (lt_min hUO.1 hUR)))
  have he : 0 < e := lt_min (by norm_num) (lt_min heB (lt_min heD heS))
  have hcap : e ≤ 1/(200*(n:ℝ)^2) := ((min_le_right _ _).trans (min_le_left _ _)).trans heBn
  refine ⟨η,hη,?_⟩
  intro _ _
  refine ⟨U,hU,e,he,hcap,?_⟩
  intro u hu
  have within {T : ℝ} (hT : U ≤ T) : u ∈ Ico (-T) 0 :=
    ⟨(neg_le_neg hT).trans hu.1,hu.2⟩
  have huB := within ((min_le_left _ _).trans (min_le_left UB UD))
  have huD := within ((min_le_left _ _).trans (min_le_right UB UD))
  have huS := within ((min_le_right _ _).trans (min_le_left US _))
  have huG := within ((min_le_right _ _).trans ((min_le_right US _).trans (min_le_left UG _)))
  have huO := within ((min_le_right _ _).trans ((min_le_right US _).trans
    ((min_le_right UG _).trans (min_le_left UO UR))))
  have huR := within ((min_le_right _ _).trans ((min_le_right US _).trans
    ((min_le_right UG _).trans (min_le_right UO UR))))
  obtain ⟨_,_,HB⟩ := HB u huB
  have hDfamily := HD u huD
  have hSfamily := HS u huS
  -- The reference profile and its jet bounds depend only on the fixed cone.
  let b := vCurveEps c₀ Λ 0 u
  let r₀ := MiscBGB.bgSourceRadius hn hΛ u
  let φ₀ := MiscBGB.bgSourceScalar hn hΛ u
  let D₀ := regionK (c₀^2) (curveCoeffEps c₀ Λ 0) u
  let B₀ := bondiMap r₀ '' D₀
  let R := r₀ (u,b)
  let F₀ := φ₀ ∘ Function.invFunOn (bondiMap r₀) D₀
  let f₀ := fun x => F₀ (u,x)
  let J := Icc 0 R
  obtain ⟨hub,hb,hs₀,hd₀,hinj₀,hrad₀,hR,hgap₀,hmem₀,hf₀,hsmooth₀,hjets₀,M,hM,hbound⟩ :=
    HR u huR
  have hUabs : |u| ≤ 1 := by
    rw [abs_of_neg hu.2]
    linarith only [huG.1,hUG1]
  let loss := η/(10*(n:ℝ))
  let A := CB*|u| *(1+|b|⁻¹)*(|u|/|b|)^(c₀^2+(1/2:ℝ)+loss)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let C₁ := A + M*CD + M
  let C := 1 + C₁ + |phiCenterLog c₀ u| + R*C₁
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro V hV Ωb rb φb hsolb hcenterb ε hε c a ce D S hSD hSE hcenter hcenterE hmatch hgamma
    chart chartE B BE f fE
  change S.domain = D₀ at hSD
  have hepos : 0 < ε := hε.1
  have hCDε : 0 ≤ CD*ε := mul_nonneg hCD.le hepos.le
  have hCBε : 0 ≤ CB*ε := mul_nonneg hCB.le hepos.le
  have restrict {t : ℝ} (ht : e ≤ t) : ε ∈ Ioo 0 (min t (eps1 u)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min ht le_rfl)⟩
  have hεB := restrict ((min_le_right _ _).trans (min_le_left eB _))
  have hεD := restrict ((min_le_right _ _).trans ((min_le_right eB _).trans (min_le_left eD eS)))
  have hεS := restrict ((min_le_right _ _).trans ((min_le_right eB _).trans (min_le_right eD eS)))
  have hε16 := restrict (min_le_left (1/16:ℝ) _)
  have hε1 : ε ≤ (1:ℝ) := (hε16.2.le.trans (min_le_left _ _)).trans (by norm_num)
  have hεhalf : ε ∈ Ioc (0:ℝ) (1/2) :=
    ⟨hε.1,(hε16.2.le.trans (min_le_left _ _)).trans (by norm_num)⟩
  obtain ⟨hua,horder,_⟩ := HO c hc₀ u huO ε hε16
  let bE := vCurveEps c Λ ε u
  let RE := S.radiusEps (u,bE)
  let IE := Icc u bE
  let JE := Icc 0 RE
  let fe := fun x => fE (u,x)
  have hubE : u < bE := horder u ⟨le_rfl,hua.le⟩
  have hSeg : ∀ v ∈ IE, (u,v) ∈ D :=
    fun _ hv => ⟨le_rfl,hua.le,hv.1,hv.2⟩
  have hmargin : 2*CD*ε*|u| ^3 ≤ b-bE := HG u huG ε hεhalf
  have hmove_nonneg : 0 ≤ 2*CD*ε*|u| ^3 := by positivity
  have hbE : bE ≤ b := by linarith only [hmargin,hmove_nonneg]
  have hsB : IsDoubleNullSolution 3 Λ D₀ S.OmegaSq S.radius S.phi := hSD ▸ S.solution
  have hsE : IsDoubleNullSolution 3 Λ D S.OmegaEpsSq S.radiusEps S.phiEps := hSE ▸ S.solutionEps
  have hdB : HasCenterData D₀ (phiCenterLog c₀) S.OmegaSq S.radius S.phi := hSD ▸ hcenter
  obtain ⟨hrEq,hφEq⟩ := regionI_same_background (rrP_curveCoefficient_pos hΛ) hΛ
    hs₀ hsB hd₀ hdB
  obtain ⟨hImage,hF⟩ := rr63F_fixedBackgroundProfile hrEq hφEq hinj₀
  have hImage' : B₀ = B := by
    change B₀ = bondiMap S.radius '' S.domain
    rw [hSD]
    exact hImage
  have hF' : EqOn F₀ f B₀ := by
    change EqOn F₀ (S.phi ∘ Function.invFunOn (bondiMap S.radius) S.domain) B₀
    rw [hSD]
    exact hF
  have hJetsEq (j : ℕ) :
      EqOn ((partialV B₀)^[j] F₀) ((partialV B)^[j] f) B₀ := by
    induction j with
    | zero => exact hF'
    | succ j ih =>
      rw [← hImage'] at ih ⊢
      simp only [Function.iterate_succ_apply']
      exact fun p hp => Calc.partialV_congr ih hp
  -- The existence witness supplies the slope on the prescribed development by uniqueness.
  obtain ⟨T,_,hTE,_,hTC,hTmatch,hTslope,_⟩ := hSfamily V hV Ωb rb φb hsolb hcenterb ε hεS
  have cone (v : ℝ) (hv : v ∈ Icc a (vCurveEps c Λ ε a)) : (a,v) ∈ D :=
    ⟨hua.le,le_rfl,hv.1,hv.2⟩
  have hUnique := r63b4_prescribedRegionI_eq hΛ (uEps_neg hε.1) hua.le
    (horder a ⟨hua.le,le_rfl⟩) hsE (hTE ▸ T.solutionEps) hcenterE hTC
    (fun v hv => (S.radius_data v hv).trans
      (((hmatch v (cone v hv)).2.1.trans (hTmatch v (cone v hv)).2.1.symm).trans (T.radius_data v hv).symm))
    (fun v hv => (S.scalar_data v hv).trans
      ((congrArg ((1-ε)*·) ((hmatch v (cone v hv)).2.2.trans (hTmatch v (cone v hv)).2.2.symm)).trans
        (T.scalar_data v hv).symm))
    (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le (hTslope _ (cone v hv)).1.1)
  have hPos : ∀ p ∈ D, 0 < partialV D S.radiusEps p := by
    intro p hp
    rw [Calc.partialV_congr (fun q hq => (hUnique q hq).2.1) hp]
    exact (by norm_num : (0:ℝ) < 1/4).trans_le (hTslope p hp).1.1
  obtain ⟨hRE,hEimage,hEmem,hfe0,hsmoothE,hjetsE⟩ :=
    perturbed_profile hua.le hubE hsE hcenterE hPos
  have hEimage' : (fun v => S.radiusEps (u,v)) '' IE = JE := hEimage
  have hEchart : ∀ ρ, (u,ρ) ∈ BE ↔ ρ ∈ JE := hEmem
  have hEjet : ∀ j ≤ 3, ∀ ρ ∈ JE,
      iteratedDerivWithin j fe JE ρ = ((partialV BE)^[j] fE) (u,ρ) := hjetsE
  have hBjet (j : ℕ) (hj : j ≤ 3) (ρ : ℝ) (hρ : ρ ∈ J) :
      iteratedDerivWithin j f₀ J ρ = ((partialV B)^[j] f) (u,ρ) :=
    (hjets₀ j hj ρ hρ).trans (hJetsEq j ((hmem₀ ρ).2 hρ))
  have hbgSeg (v : ℝ) (hv : v ∈ IE) : (u,v) ∈ D₀ := by
    have hc0 : cEps c₀ 0 ≠ 0 := by simpa [cEps] using (b0Par_c_pos n hn).ne'
    refine ⟨le_rfl,hu.2,hv.1,(hv.2.trans hbE).trans_eq ?_⟩
    simpa only [b,cEps,sub_zero,one_mul] using rrP_curveFormula (Λ := Λ) hc0 u
  have hDiff := hDfamily V hV Ωb rb φb hsolb hcenterb ε hεD
    S hSD hSE hcenter hcenterE hmatch hgamma
  have hRadius (v : ℝ) (hv : v ∈ IE) :
      |S.radiusEps (u,v)-r₀ (u,v)| ≤ CD*ε*|u| ^3 := by
    obtain ⟨_,_,_,_,_,_,_,_,hr,_,_,_,_,_,_⟩ := hDiff (u,v) (hSeg v hv)
    have hrEq' := hrEq (hbgSeg v hv)
    have hrad := hrad₀ _ (hbgSeg v hv)
    change |S.radiusEps (u,v)-S.radius (u,v)| ≤ _ at hr
    rw [← hrEq'] at hr
    refine hr.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hCDε).trans ?_)
    have hsq : r₀ (u,v)^2 ≤ |u| ^2 := pow_le_pow_left₀ hrad.1 hrad.2 2
    have hmul := mul_le_mul_of_nonneg_right hsq (abs_nonneg u)
    have hmul' := mul_le_mul_of_nonneg_left hmul hCDε
    convert hmul' using 1
    ring
  -- Half the vertical margin bounds the available background radius increment.
  have hShift (v : ℝ) (hv : v ∈ IE) : r₀ (u,v) ∈ J ∧ S.radiusEps (u,v) ∈ J := by
    have hBg := hgap₀ v ⟨hv.1,hv.2.trans hbE⟩
    have hr := (abs_le.mp (hRadius v hv)).2
    have hnonneg := (hcenterE.1 _ (hSeg v hv)).1
    have hmov := hv.2
    change v ≤ bE at hmov
    exact ⟨hBg.1,hnonneg,by linarith only [hBg.2,hmargin,hr,hmov]⟩
  have hREle : RE ≤ R := (hShift bE ⟨hubE.le,le_rfl⟩).2.2
  have hInc : JE ⊆ J := fun _ h => ⟨h.1,h.2.trans hREle⟩
  obtain ⟨hBondi,_⟩ := HB V hV Ωb rb φb hsolb hcenterb ε hεB
    S hSD hSE hcenter hcenterE hmatch hgamma
  have hPaired (v : ℝ) (hv : v ∈ IE) (j : ℕ) (hj : 1 ≤ j) (hj2 : j ≤ 2) :
      |iteratedDerivWithin j fe JE (S.radiusEps (u,v)) -
        (1-ε)*iteratedDerivWithin j f₀ J (r₀ (u,v))| ≤ A*ε := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hScalar,_,_⟩ := hBondi (u,v) (hSeg v hv)
    have hh := (hScalar j hj hj2).2
    have heMem : S.radiusEps (u,v) ∈ JE := by
      rw [← hEimage']
      exact mem_image_of_mem _ hv
    rw [hEjet j (by omega) _ heMem,hBjet j (by omega) _ (hShift v hv).1]
    have heq : r₀ (u,v) = S.radius (u,v) := hrEq (hbgSeg v hv)
    rw [heq]
    refine hh.trans ?_
    have hvb : v ≤ b := hv.2.trans hbE
    have hv0 : v < 0 := hvb.trans_lt hb
    have hba : 0 < |b| := abs_pos.mpr hb.ne
    have hva : 0 < |v| := abs_pos.mpr hv0.ne
    have hba_v : |b| ≤ |v| := by rw [abs_of_neg hb,abs_of_neg hv0]; exact neg_le_neg hvb
    obtain ⟨hr0,hr⟩ := hrad₀ _ (hbgSeg v hv)
    have hpow : |v| ^(1-(j:ℝ)) ≤ 1+|b|⁻¹ := by
      interval_cases j
      · simp only [Nat.cast_one,sub_self,Real.rpow_zero]
        linarith only [inv_nonneg.mpr hba.le]
      · norm_num only [Nat.cast_ofNat,show (1:ℝ)-2 = -1 by norm_num,Real.rpow_neg_one]
        have := inv_anti₀ hba hba_v
        linarith
    have hX : |u/v| ^(c₀^2+(1/2:ℝ)+loss) ≤ (|u|/|b|)^(c₀^2+(1/2:ℝ)+loss) := by
      rw [abs_div]
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (abs_nonneg _) hba hba_v)
        (by dsimp [loss]; positivity)
    calc
      _ ≤ CB*ε*|u| *(1+|b|⁻¹)*(|u|/|b|)^(c₀^2+(1/2:ℝ)+loss) := by
        change CB*ε*S.radius (u,v)*|v| ^(1-(j:ℝ))*|u/v| ^(c₀^2+(1/2:ℝ)+loss) ≤ _
        rw [← heq]
        gcongr
      _ = A*ε := by dsimp only [A]; ring
  have hRadBound (v : ℝ) (hv : v ∈ IE) :
      |S.radiusEps (u,v)-r₀ (u,v)| ≤ CD*ε := by
    have hp : |u| ^3 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg u) hUabs 3
    exact (hRadius v hv).trans ((mul_le_mul_of_nonneg_left hp hCDε).trans_eq (mul_one _))
  have hHigher := BnChainE.bnasmEqr (J := IE) (Iε := JE) (σ := 1)
    (r := fun v => r₀ (u,v)) (rε := fun v => S.radiusEps (u,v)) (f := f₀) (fε := fe)
    (a := 0) (b := R) (A := A) (B := CD) (M := M) hR hε.1.le hε1 (Or.inr rfl) hsmooth₀
    (fun v hv j hj hj2 => by simpa only [pow_one] using hPaired v hv j hj hj2)
    hRadBound hShift hbound
  have higher (ρ : ℝ) (hρ : ρ ∈ JE) (j : ℕ) (hj : 1 ≤ j) (hj2 : j ≤ 2) :=
    hHigher ρ (hEimage'.symm ▸ hρ) j hj hj2
  have hrestr : ∀ ρ ∈ JE, derivWithin f₀ JE ρ = derivWithin f₀ J ρ := by
    intro ρ hρ
    exact derivWithin_subset hInc (uniqueDiffOn_Icc hRE ρ hρ)
      (hsmooth₀.differentiableOn (by norm_num) ρ (hInc hρ))
  have hFirst : ∀ ρ ∈ JE, |derivWithin fe JE ρ - derivWithin f₀ JE ρ| ≤ C₁*ε := by
    intro ρ hρ
    rw [hrestr ρ hρ]
    simpa only [iteratedDerivWithin_one] using higher ρ hρ 1 le_rfl (by decide)
  have hZero := BnChainE.bnasmEqr0 (fε := fe) (f := f₀) hRE.le hε.1.le
    (hsmoothE.of_le (by norm_num))
    ((hsmooth₀.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).mono hInc) hfe0 hf₀ hFirst
  intro ρ hρ
  have hρE := (hEchart ρ).1 hρ
  have hρB := hInc hρE
  refine ⟨by rw [← hImage']; exact (hmem₀ ρ).2 hρB,?_⟩
  intro i hi
  rw [← hEjet i (by omega) ρ hρE,← hBjet i (by omega) ρ hρB]
  by_cases hi0 : i = 0
  · subst i
    simp only [iteratedDerivWithin_zero]
    apply (hZero ρ hρE).trans
    rw [mul_comm ε]
    apply mul_le_mul_of_nonneg_right _ hε.1.le
    have hr := mul_le_mul_of_nonneg_right hREle hC₁
    dsimp only [C]
    linarith
  · have hCC₁ : C₁ ≤ C := by
      dsimp only [C]
      linarith only [abs_nonneg (phiCenterLog c₀ u),mul_nonneg hR.le hC₁]
    exact (higher ρ hρE i (by omega) hi).trans (mul_le_mul_of_nonneg_right hCC₁ hε.1.le)

end CriticalCollapse.Cond
