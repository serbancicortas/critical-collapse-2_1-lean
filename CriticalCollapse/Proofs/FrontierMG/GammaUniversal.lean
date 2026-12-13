module

public import CriticalCollapse.Proofs.FrontierMG.N52Background
public import CriticalCollapse.Proofs.BnChainA.PhysicalGammaExterior
public import CriticalCollapse.Proofs.ExtOwnerD.FrozenOwner
public import CriticalCollapse.Proofs.B0ChainA.ExtensionUniqueness

@[expose] public section
namespace CriticalCollapse.FrontierMG
open Set Filter Topology B0 Elem B0x287 P51x289 DoubleNull
open scoped ContDiff

/-- Graph node P:future-non-collapsing-proposition#gamma-background-exterior
(L2358–2359). Changing the representative of the same Region II fields
preserves the actual auxiliary characteristic data, including the initial
radius derivative. -/
private def transportExteriorFamily {n : ℕ} {Λ κ C H uIn V₀ : ℝ}
    {B : ExteriorBackground 3 n Λ κ C uIn} {B₀ : ExteriorBackground 3 n Λ κ H uIn}
    (hD : B.domain = B₀.domain)
    (hΩ : EqOn B.lapse B₀.lapse B₀.domain)
    (hr : EqOn B.radius B₀.radius B₀.domain)
    (hφ : EqOn B.scalar B₀.scalar B₀.domain)
    (F : ExteriorAuxiliaryFamily B V₀) : ExteriorAuxiliaryFamily B₀ V₀ where
  lapse := F.lapse
  radius := F.radius
  scalar := F.scalar
  solution := F.solution
  radius_pos := F.radius_pos
  incoming := by
    intro ε hε hεU u hu
    have hp := B₀.cone u ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩
    obtain ⟨hl,hR,hP⟩ := F.incoming ε hε hεU u hu
    exact ⟨hl.trans (hΩ hp),hR.trans (hr hp),hP.trans (hφ hp)⟩
  outgoing_scalar := by
    intro ε hε hεU V hV
    rw [F.outgoing_scalar ε hε hεU V hV,hD]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Calc.iterate_partialV_congr j hφ (B₀.cone _ ⟨by linarith,by linarith⟩)]
  outgoing_lapse := by
    intro ε hε hεU V hV
    rw [F.outgoing_lapse ε hε hεU V hV,hD]
    apply Finset.sum_congr rfl
    intro j hj
    have he : EqOn (fun p => Real.log (B.lapse p))
        (fun p => Real.log (B₀.lapse p)) B₀.domain :=
      fun p hp => congrArg Real.log (hΩ hp)
    rw [Calc.iterate_partialV_congr j he (B₀.cone _ ⟨by linarith,by linarith⟩)]
  outgoing_radius := F.outgoing_radius
  radius_initial_jet := by
    intro ε hε hεU
    rw [F.radius_initial_jet ε hε hεU,hD,
      DoubleNull.partialV_congr hr (B₀.cone _ ⟨by linarith,by linarith⟩)]

/-- Graph node P:future-non-collapsing-proposition#gamma-background-exterior
(main-2026-12-04.tex L2358–2359). The estimate holds on every supplied
physical background realized as the classical limit of its prescribed
auxiliary family. The constants are fixed by n and Lambda before the
initial time, width, background, or its standing trace coefficient. -/
theorem gammaBackgroundExterior (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar CΓ : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CΓ ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 Vstar,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ω)
        (fun p => r (toUV n p)) (fun p => φ (toUV n p)) →
    let κ := kappaLN n (b0c n) Λ
    ∀ C_H : ℝ, ∀ B : ExteriorBackground 3 n Λ κ C_H uIn,
      B.domain = toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn →
      EqOn B.lapse Ω B.domain → EqOn B.radius r B.domain → EqOn B.scalar φ B.domain →
    ∀ F : ExteriorAuxiliaryFamily B V₀,
      localCkLimit 3 uIn V₀ F.lapse Ω →
      localCkLimit 4 uIn V₀ F.radius r →
      localCkLimit 3 uIn V₀ F.scalar φ →
      let γ := fun p => Ω p / partialV (b0P n uIn V₀) r p
      ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V₀, ∃ e0 e1 : ℝ,
        γ (u,V) = γ (u,0) * (1+e0) ∧
        |e0| ≤ CΓ * V * |u| ^ (b0c n^2+1) ∧
        γ (u,V) = (4*(b0c n^2+2)/|Λ|) * |u| ^ (-2:ℝ) * (1+e1) ∧
        |e1| ≤ CΓ * |u| ^ (2-b0alpha n) := by
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    dsimp [κ]
    unfold kappaLN
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛR : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  obtain ⟨UN,hUN,H,hH,Hbg⟩ := gtContN52_backgroundK3 n hn Λ hΛ
  obtain ⟨AU,hAU,UU,hUU,CU,hCU,Hunique⟩ := RiiOwnerB.bootstrapClosureII n hn Λ hΛ
  obtain ⟨UE,VE,CE,hUE,hVE,hCE,Hext⟩ :=
    ExtOwnerD.p51e3Lambda0_closed n hn Λ κ H hΛ hκ hH
  have hCEpos : 0 < CE := zero_lt_one.trans_le hCE
  have hβ : 0 < 2-b0alpha n := (b0Par_two_sub_alpha n hn).2.1
  let Up := (κ/(4*CE))^(1/(2-b0alpha n))
  have hUp : 0 < Up := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨A,hA,UA,hUA,curve⟩ := RiiOwnerC.actualSource_curveData n hn Λ hΛ
  obtain ⟨UT,hUT,CT,hCT,trace⟩ :=
    BnChainA.bn03_physical_gamma_trace_of_curveData n hn Λ hΛ A hA
  let K := 4*(CE+1)^3/κ
  have hK : 0 ≤ K := by positivity
  have hc := b0Par_c_sq_mem n hn
  have hc' := hc.2 hc.1
  obtain ⟨CΓ,hCΓ,assemble⟩ := EpsChainA.gammaBackgroundExterior_of_logDerivative_and_limit
    (b0c n) Λ K CT hK hCT.le hc'.1 hc'.2
  obtain ⟨UP₁,hUP₁,_,hCut⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  let U := min (min UN UU) (min (min UE Up) (min (min UA UT) 1))
  refine ⟨min U UP₁,min VE 1,CΓ,lt_min (lt_min (lt_min hUN hUU)
    (lt_min (lt_min hUE hUp) (lt_min (lt_min hUA hUT) zero_lt_one))) hUP₁,
    lt_min hVE zero_lt_one,hCΓ,?_⟩
  intro uIn hu V₀ hV Ω r φ hsol hcP
  dsimp only
  intro CH B hBD hBO hBR hBF F hOL hRL hFL
  have huAll : |uIn| ≤ min U UP₁ := by rw [abs_of_neg hu.2]; linarith [hu.1]
  have huU : |uIn| ≤ U := huAll.trans (min_le_left _ _)
  have hP₁ := hCut uIn (huAll.trans (min_le_right _ _))
  have huN : uIn ∈ Ico (-UN) 0 := by
    refine ⟨?_,hu.2⟩
    have h := huU.trans ((min_le_left _ _).trans (min_le_left UN UU))
    rw [abs_of_neg hu.2] at h
    linarith
  have huUniq : uIn ∈ Ico (-UU) 0 := by
    refine ⟨?_,hu.2⟩
    have h := huU.trans ((min_le_left _ _).trans (min_le_right UN UU))
    rw [abs_of_neg hu.2] at h
    linarith
  have huE : |uIn| ≤ UE :=
    huU.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left UE Up)))
  have huP : |uIn| ≤ Up :=
    huU.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right UE Up)))
  have huA : uIn ∈ Ico (-UA) 0 := by
    refine ⟨?_,hu.2⟩
    have h := huU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_left UA UT))))
    rw [abs_of_neg hu.2] at h
    linarith
  have huT : uIn ∈ Ico (-UT) 0 := by
    refine ⟨?_,hu.2⟩
    have h := huU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_right UA UT))))
    rw [abs_of_neg hu.2] at h
    linarith
  have hu1 : |uIn| ≤ 1 :=
    huU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hVE₀ : V₀ ≤ VE := hV.2.trans (min_le_left _ _)
  obtain ⟨B₀,hB₀D,_hm,_hf,Ωp,rp,φp,hsp,hcp,hChart⟩ := Hbg uIn huN
  obtain ⟨hpaper,_⟩ := B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV.1 hsol
  let RP := fun p => r (toUV n p)
  let ΦP := fun p => φ (toUV n p)
  have hsP : IsDoubleNullSolution 2 Λ (b0D uIn) (paperLapse n Ω) RP ΦP :=
    ⟨le_rfl,hpaper.2.1,hpaper.2.2.1.of_le (by norm_num),
      hpaper.2.2.2.1.of_le (by norm_num),hpaper.2.2.2.2.1.of_le (by norm_num),
      hpaper.2.2.2.2.2⟩
  obtain ⟨_,Ωc,rc,φc,_,_,_,_,_,_,_,hIdent,_⟩ :=
    Hunique (b0c n) (b0c_sq_eq n hn) uIn huUniq
  obtain ⟨eOp,erp,eφp⟩ := hIdent Ωp rp φp hsp hcp
  obtain ⟨eO,eR,eF⟩ := hIdent (paperLapse n Ω) RP ΦP hsP hcP
  let P := toUV n '' B0.regionII n Λ uIn
  have hEq : ∀ p ∈ P, B.lapse p = B₀.lapse p ∧ B.radius p = B₀.radius p ∧ B.scalar p = B₀.scalar p := by
    rintro _ ⟨p,hp,rfl⟩
    have hpD : p ∈ b0D uIn := by
      rw [← regionI_union_regionII hΛ (B0ChainA.glue_curve_gap hΛ hu.2 hP₁)]
      exact Or.inr hp
    have hpB : toUV n p ∈ B.domain := by rw [hBD]; exact Or.inl (mem_image_of_mem _ hp)
    obtain ⟨hO₀,hR₀,hF₀⟩ := hChart p hp
    have hJ : (2*(n:ℝ)*|b0Vchart n p.2|^(2*(n:ℝ)-1)) ≠ 0 :=
      (CovRootA.centreChartJacobian hn hpD.2.2).1.ne'
    refine ⟨?_,?_,?_⟩
    · rw [hBO hpB,hO₀,← eOp hpD,eO hpD]
      unfold paperLapse
      exact (mul_div_cancel₀ _ hJ).symm
    · exact (hBR hpB).trans ((eR hpD).symm.trans ((erp hpD).trans hR₀.symm))
    · exact (hBF hpB).trans ((eF hpD).symm.trans ((eφp hpD).trans hF₀.symm))
  have transfer {f g : ℝ × ℝ → ℝ}
      (hf : ContinuousOn f B.domain) (hg : ContinuousOn g B₀.domain) (he : EqOn f g P) :
      EqOn f g B₀.domain := by
    rw [hBD] at hf
    rw [hB₀D] at hg ⊢
    exact B0ChainA.reg41_extension_unique (by omega : 1 ≤ n) hΛ hf hg he
  let Fn : ExteriorAuxiliaryFamily B₀ V₀ := transportExteriorFamily (hBD.trans hB₀D.symm)
    (transfer B.solution.2.2.1.continuousOn B₀.solution.2.2.1.continuousOn
      (fun p hp => (hEq p hp).1))
    (transfer B.solution.2.2.2.1.continuousOn B₀.solution.2.2.2.1.continuousOn
      (fun p hp => (hEq p hp).2.1))
    (transfer B.solution.2.2.2.2.1.continuousOn B₀.solution.2.2.2.2.1.continuousOn
      (fun p hp => (hEq p hp).2.2)) F
  have hsub : exterior uIn V₀ ⊆ b0P n uIn V₀ :=
    fun p hp => ⟨hp.1.1,hp.1.2,(b0Vchart_neg hp.1.2).le.trans hp.2.1,hp.2.2⟩
  have hsE := Model2.isDoubleNullSolution_mono hsol hsub
    ((uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV.1))
  have hE := (Hext uIn V₀ huE hu.2 hV.1 hVE₀ B₀ Fn Ω r φ hsE hOL hRL hFL).1
  let E := exterior uIn V₀
  have hrows (p : ℝ × ℝ) (hp : p ∈ E) :
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV E r p ∧
      |r p| ≤ (CE+1)*|p.1| ∧ |partialV E φ p| ≤ (CE+1)*|p.1|^(b0c n^2+1) := by
    obtain ⟨_,_,hφ,_,hr,_,hSlope,_⟩ := hE p hp
    have hpow : b0c n^2+1+1 = b0c n^2+2 := by ring
    rw [hpow] at hr hSlope
    have hAbs : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hp.1.2,abs_of_neg hu.2]
      exact neg_le_neg hp.1.1
    have hP : |p.1|^(b0c n^2+2) ≤ |p.1| := by
      calc
        _ ≤ |p.1|^(1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hp.1.2.ne) (hAbs.trans hu1)
            (by nlinarith [sq_nonneg (b0c n)])
        _ = _ := Real.rpow_one _
    have hScale := B0x287.b0Extpos_threshold hκ hCEpos hβ (abs_nonneg p.1) (hAbs.trans huP)
    have hErr : CE*|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n) ≤ κ/4*|p.1|^(b0c n^2+2) := by
      rw [show CE*|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n) =
        (CE*|p.1|^(2-b0alpha n))*|p.1|^(b0c n^2+2) by ring]
      exact mul_le_mul_of_nonneg_right hScale (by positivity)
    have hrad : |r p| ≤ (CE+1)*|p.1| := by
      calc
        |r p| ≤ |r p+p.1/2|+|p.1/2| := by
          simpa only [add_sub_cancel_right] using abs_sub (r p+p.1/2) (p.1/2)
        _ ≤ CE*|p.1| + |p.1/2| :=
          add_le_add (hr.trans (mul_le_mul_of_nonneg_left hP hCEpos.le)) le_rfl
        _ ≤ _ := by rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; nlinarith [abs_nonneg p.1]
    refine ⟨by linarith [(abs_le.mp (hSlope.trans hErr)).1],hrad,?_⟩
    have hf := hφ 1 le_rfl (by norm_num)
    simp only [Function.iterate_one,Nat.cast_one,one_mul] at hf
    exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

  let γ := fun p => Ω p / partialV (b0P n uIn V₀) r p
  let g := fun p => Ω p / partialV E r p
  have hED : UniqueDiffOn ℝ E := hsE.2.1
  have hx (p : ℝ × ℝ) (hp : p ∈ E) :
      partialV E r p = partialV (b0P n uIn V₀) r p :=
    Model2.partialV_subset hsub hED hp
      (hsol.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))
  have hEqγ (p : ℝ × ℝ) (hp : p ∈ E) : γ p = g p := by dsimp [γ,g]; rw [hx p hp]
  have hRv (p : ℝ × ℝ) (hp : p ∈ E) : 0 < partialV E r p :=
    (mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hp.1.2.ne) _)).trans_le
      (hrows p hp).1
  have hG (p : ℝ × ℝ) (hp : p ∈ E) : 0 < g p :=
    div_pos (hsE.2.2.2.2.2.1 p hp) (hRv p hp)
  have hCurve := curve (b0c n) (b0c_sq_eq n hn) uIn huA (paperLapse n Ω) RP ΦP hsP hcP
  have hb := trace uIn huT V₀ hV.1 Ω r φ hsol hcP hCurve
  have bound (p : ℝ × ℝ) (hp : p ∈ E) :
      |partialV E (fun q => Real.log (g q)) p| ≤ K*|p.1|^(b0c n^2+1) := by
    have hu0 : 0 < |p.1| := abs_pos.mpr hp.1.2.ne
    obtain ⟨hslope,hr,hφ⟩ := hrows p hp
    have he := Ident.pDvLogGamma_fst hsE hp (hRv p hp).ne'
    change |partialV E (fun q => Real.log (Model2.renormLapse E Ω r q)) p| ≤ _
    rw [he,abs_div,abs_mul,abs_pow,abs_of_pos (hRv p hp)]
    have hnum : |r p| * |partialV E φ p|^2 ≤
        ((CE+1)*|p.1|)*((CE+1)*|p.1|^(b0c n^2+1))^2 := by gcongr
    calc
      _ ≤ (((CE+1)*|p.1|)*((CE+1)*|p.1|^(b0c n^2+1))^2) /
          (κ/4*|p.1|^(b0c n^2+2)) := div_le_div₀ (by positivity) hnum (by positivity) hslope
      _ = _ := by
        have hpow : |p.1|^(b0c n^2+2) = |p.1|^(b0c n^2+1)*|p.1| := by
          rw [show b0c n^2+2 = (b0c n^2+1)+1 by ring,Real.rpow_add hu0,Real.rpow_one]
        rw [hpow]
        dsimp only [K]
        field_simp [hκ.ne', (Real.rpow_pos_of_pos hu0 (b0c n^2+1)).ne', hu0.ne']
  change ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V₀, _
  apply assemble uIn hu1 V₀ ⟨hV.1,hV.2.trans (min_le_right _ _)⟩ γ
    (partialV E (fun p => Real.log (g p)))
  · intro u hu V hV
    rw [hEqγ (u,V) ⟨hu,hV⟩]
    exact hG (u,V) ⟨hu,hV⟩
  · intro u hu V hV
    have hp : (u,V) ∈ E := ⟨hu,hV⟩
    have hO := hsE.2.2.1.differentiableOn (by norm_num) _ hp
    have hR := DoubleNull.differentiableWithinAt_partialV
      (hsE.2.2.2.1.of_le (by norm_num)) hED hp
    have hg : DifferentiableWithinAt ℝ g E (u,V) := by
      simpa only [g,div_eq_mul_inv,Pi.mul_apply,Pi.inv_apply] using!
        hO.mul (hR.inv (hRv _ hp).ne')
    have hd := B0.hasDerivWithinAt_vslice (hg.log (hG _ hp).ne')
      (fun W hW => show (u,W) ∈ E from ⟨hu,hW⟩)
    exact hd.congr (fun W hW => congrArg Real.log (hEqγ _ ⟨hu,hW⟩))
      (congrArg Real.log (hEqγ _ hp))
  · exact fun u hu V hV => bound (u,V) ⟨hu,hV⟩
  · intro u hu
    have hp : (u,0) ∈ E := ⟨hu,le_rfl,hV.1.le⟩
    have hv : 0 < partialV (b0P n uIn V₀) r (u,0) := (hx _ hp) ▸ hRv _ hp
    obtain ⟨hlim,e,he,hvalue⟩ := hb u hu hv
    exact ⟨hlim,e,hvalue,by simpa only [b0alpha] using he⟩

end CriticalCollapse.FrontierMG
