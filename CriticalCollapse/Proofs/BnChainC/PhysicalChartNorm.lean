module

public import CriticalCollapse.Proofs.BnChainB.FullOutgoingIntegral
public import CriticalCollapse.Proofs.BnChainC.ReviewedCurveOrder
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.Gcc258.BncCutoff
public import CriticalCollapse.Proofs.BnChainC.CanonicalPieces
public import CriticalCollapse.Proofs.BnChainC.CanonicalCompactEstimate

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Function B0 B0x287 Elem BnChainA BnChainB DoubleNull NCData SmallB151 Gcc258
  Bnc181 B03265 Geom GGGou2

/-- Graph node BN-05f.
The physical chart and its inverse have bounded C4 norms on the
full intervals starting at the second-strip interface and its image.
The comparison with the exterior integral includes the common endpoint zero. -/
theorem bn05f_full_physical_chart_norm {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
    {Ω r φ : ℝ × ℝ → ℝ}
    (hBackground :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)
    (hExterior : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    (hCurveCone :
      let U := ((2 : ℝ)^(33/20 : ℝ)*curveCoeffEps (b0c n) Λ 0)^(-4/7 : ℝ)
      uIn ∈ Ico (-(min 1 U)) 0)
    (hCurveRange :
      εb ≤ min (1/16) (1/(16*(1+|Real.log |Λ| / Real.log 4|)))) :
    ∃ M > 0, ∀ ε ∈ Icc εa εb,
      let c := uEps ε
      let Vε := coordV n (vCurveEps (b0c n) Λ ε c)
      let F := fun V => ∫ t in (0 : ℝ)..V,
        (2*|c|^(b0c n^2)/(Ω (c,t)/partialV (b0P n uIn V0) r (c,t)))^(ε*(2-ε))
      let I := Icc Vε V0
      let J := Icc (F Vε) (F V0)
      let G := invFunOn F I
      IsIncrDiffeoOn 4 F G I J ∧ EqOn F (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) ∧
      (∀ V ∈ I, M⁻¹ ≤ derivWithin F I V) ∧
      sSup {x : ℝ | ∃ j ≤ (4 : ℕ), ∃ V ∈ I, x = |iteratedDerivWithin j F I V|} +
        sSup {x : ℝ | ∃ j ≤ (4 : ℕ), ∃ w ∈ J, x = |iteratedDerivWithin j G J w|} ≤ M := by
  have ha := (hJ ⟨le_rfl,hab⟩).1
  have huSmall : -1 < uIn := lt_of_lt_of_le (neg_lt_neg hu1) (neg_abs_le uIn)
  have hTime (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ∈ Ico uIn 0 := by
    have he := hJ hε
    have hεCone := he.2
    unfold bncFamilyCutoff at hεCone
    have hε1 := hεCone.trans_le
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    exact ⟨((bn01_between_iff huIn huSmall he.1).mpr hε1).1.le,uEps_neg he.1⟩
  obtain ⟨C,hC,hChart⟩ := bncdCH_compact_full_outgoing_chart hn hΛ huIn hV0
    hBackground hExterior huSmall ha hTime
  let B := max |b0VGamma n uIn| V0
  let MF := max C (C*B)
  let MG := max C B
  let M := MF+MG
  have hCpos := zero_lt_one.trans_le hC
  have hMFpos : 0 < MF := hCpos.trans_le (le_max_left _ _)
  have hMGpos : 0 < MG := hCpos.trans_le (le_max_left _ _)
  have hMpos : 0 < M := add_pos hMFpos hMGpos
  have hCM : C ≤ M := (le_max_left _ _).trans (le_add_of_nonneg_right hMGpos.le)
  refine ⟨M,hMpos,?_⟩
  intro ε hε c Vε F I J G
  let a := b0VGamma n c
  let Ifull := Icc a V0
  let Jfull := Icc (F a) (F V0)
  let Gfull := invFunOn F Ifull
  obtain ⟨hD,hEq,hLower,_,_,hJets⟩ := hChart ε hε
  have hDfull : IsIncrDiffeoOn 4 F Gfull Ifull Jfull := hD
  have hc := hTime ε hε
  have haNeg : a < 0 := b0Vchart_neg hc.2
  have he := (hJ hε).1
  have hev := hε.2.trans hCurveRange
  have hεsmall : ε ≤ (1/16 : ℝ) := hev.trans (min_le_left _ _)
  have hcCoef : cEps (b0c n) ε ≠ 0 :=
    mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  have hvNeg := vCurveEps_neg _ _ _ _ hΛ hcCoef hc.2
  have hvCentre : c < vCurveEps (b0c n) Λ ε c :=
    ((bncdThm_order_from_reviewed_curve_cutoff hn hΛ).2.2 uIn hCurveCone ε
      ⟨he,hev⟩ hc.1).2 c ⟨hc.1,le_rfl⟩
  have hn1 : 1 ≤ n := by omega
  have haVε : a ≤ Vε := (b0Vchart_le_iff hn1 hc.2 hvNeg).mpr hvCentre.le
  have hVεNeg : Vε < 0 := coordV_neg hvNeg
  have hIV : Vε < V0 := hVεNeg.trans hV0
  have hstart : Vε ∈ Ifull := ⟨haVε,hIV.le⟩
  have hend : V0 ∈ Ifull := ⟨haNeg.le.trans hV0.le,le_rfl⟩
  have hsubI : I ⊆ Ifull := Icc_subset_Icc haVε le_rfl
  have hstartF := hDfull.mapsTo hstart
  have hendF := hDfull.mapsTo hend
  have hsubJ : J ⊆ Jfull := Icc_subset_Icc hstartF.1 hendF.2
  have hFMono := hDfull.strictMonoOn
  have hFend : F Vε < F V0 := hFMono hstart hend hIV
  have hFmap : MapsTo F I J := fun V hV =>
    ⟨hFMono.monotoneOn hstart (hsubI hV) hV.1,hFMono.monotoneOn (hsubI hV) hend hV.2⟩
  have hGmap : MapsTo Gfull J I := by
    intro w hw
    have hlo := hDfull.symm.strictMonoOn.monotoneOn hstartF (hsubJ hw) hw.1
    have hhi := hDfull.symm.strictMonoOn.monotoneOn (hsubJ hw) hendF hw.2
    rw [hDfull.leftInvOn hstart] at hlo
    rw [hDfull.leftInvOn hend] at hhi
    exact ⟨hlo,hhi⟩
  have hGcongr : EqOn G Gfull J := by
    intro w hw
    have hi : w ∈ F '' I :=
      ⟨Gfull w,hGmap hw,hDfull.rightInvOn (hsubJ hw)⟩
    exact hFMono.injOn (hsubI (invFunOn_mem hi)) (hsubI (hGmap hw))
      ((invFunOn_eq hi).trans (hDfull.rightInvOn (hsubJ hw)).symm)
  have hGmap' : MapsTo G J I := fun w hw => hGcongr hw ▸ hGmap hw
  have hGdiff : ContDiffOn ℝ 4 G J :=
    (hDfull.contDiffOn_inv.mono hsubJ).congr hGcongr
  have hFdiff : ContDiffOn ℝ 4 F I := hDfull.contDiffOn.mono hsubI
  have hRestricted : IsIncrDiffeoOn 4 F G I J :=
    ⟨ordConnected_Icc,ordConnected_Icc,
      ⟨Vε,⟨le_rfl,hIV.le⟩,V0,⟨hIV.le,le_rfl⟩,hIV.ne⟩,
      hFmap,hGmap',
      fun V hV => (hGcongr (hFmap hV)).trans (hDfull.leftInvOn (hsubI hV)),
      fun w hw => (congrArg F (hGcongr hw)).trans (hDfull.rightInvOn (hsubJ hw)),
      hFdiff,hGdiff,hFMono.mono hsubI⟩
  have hBoundI (V : ℝ) (hV : V ∈ Ifull) : |V| ≤ B := by
    have hIn : b0VGamma n uIn ≤ a := (b0Vchart_le_iff hn1 huIn hc.2).mpr hc.1
    apply abs_le.mpr
    refine ⟨?_,hV.2.trans (le_max_right _ _)⟩
    exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hIn.trans hV.1))
  have hzero : (0 : ℝ) ∈ Ifull := ⟨haNeg.le,hV0.le⟩
  have hFzero : F 0 = 0 := by simp [F]
  have hFvalue (V : ℝ) (hV : V ∈ Ifull) : |F V| ≤ C*B := by
    have hfirst : ∀ t ∈ Ifull, ‖derivWithin F Ifull t‖ ≤ C := by
      intro t ht
      simpa only [iteratedDerivWithin_one,Real.norm_eq_abs] using (hJets 1 le_rfl (by omega)).1 t ht
    have hm := (convex_Icc a V0).norm_image_sub_le_of_norm_derivWithin_le
      (hDfull.contDiffOn.differentiableOn (by norm_num)) hfirst hzero hV
    rw [hFzero,sub_zero,Real.norm_eq_abs,sub_zero,Real.norm_eq_abs] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (hBoundI V hV) hCpos.le)
  have hFjet (j : ℕ) (hj : j ≤ 4) (V : ℝ) (hV : V ∈ I) :
      |iteratedDerivWithin j F I V| ≤ MF := by
    cases j with
    | zero => simpa only [iteratedDerivWithin_zero] using
        (hFvalue V (hsubI hV)).trans (le_max_right C (C*B))
    | succ j =>
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsubI hRestricted.uniqueDiffOn hDfull.uniqueDiffOn
        (hDfull.contDiffOn.of_le (by exact_mod_cast hj)) hV]
      exact ((hJets (j+1) (by omega) hj).1 V (hsubI hV)).trans (le_max_left _ _)
  have hGjet (j : ℕ) (hj : j ≤ 4) (w : ℝ) (hw : w ∈ J) :
      |iteratedDerivWithin j G J w| ≤ MG := by
    rw [iteratedDerivWithin_congr hGcongr hw]
    cases j with
    | zero => simpa only [iteratedDerivWithin_zero] using
        (hBoundI (Gfull w) (hDfull.mapsTo_inv (hsubJ hw))).trans (le_max_right C B)
    | succ j =>
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsubJ hRestricted.uniqueDiffOn' hDfull.uniqueDiffOn'
        (hDfull.contDiffOn_inv.of_le (by exact_mod_cast hj)) hw]
      exact ((hJets (j+1) (by omega) hj).2 w (hsubJ hw)).trans (le_max_left _ _)
  refine ⟨hRestricted,hEq,?_,?_⟩
  · intro V hV
    have hd := (hDfull.contDiffOn.differentiableOn (by norm_num)) V (hsubI hV)
    rw [derivWithin_subset hsubI (hRestricted.uniqueDiffOn V hV) hd]
    exact ((inv_le_inv₀ hMpos hCpos).mpr hCM).trans (hLower V (hsubI hV))
  · let SF := {x : ℝ | ∃ j ≤ (4 : ℕ), ∃ V ∈ I, x = |iteratedDerivWithin j F I V|}
    let SG := {x : ℝ | ∃ j ≤ (4 : ℕ), ∃ w ∈ J, x = |iteratedDerivWithin j G J w|}
    have hSF : SF.Nonempty := ⟨_,0,by omega,Vε,⟨le_rfl,hIV.le⟩,rfl⟩
    have hSG : SG.Nonempty := ⟨_,0,by omega,F Vε,⟨le_rfl,hFend.le⟩,rfl⟩
    change sSup SF + sSup SG ≤ MF+MG
    refine add_le_add (csSup_le hSF ?_) (csSup_le hSG ?_)
    · rintro x ⟨j,hj,V,hV,rfl⟩
      exact hFjet j hj V hV
    · rintro x ⟨j,hj,w,hw,rfl⟩
      exact hGjet j hj w hw

/-- Graph node BN-05f. The compact
field bounds and the full physical chart and inverse bounds hold
with a common constant on the same retained family. -/
theorem bn05f_on_compact_with_full_physical_chart_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ ε₂ εStar : ℝ} {P : ℝ → Prop} {J : Set ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    (hCompact : IsCompact J) (hNonempty : J.Nonempty)
    (hJ : J ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
    {Ω2 rbg φbg : ℝ × ℝ → ℝ}
    (hbg :
    IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 rbg φbg ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, rbg (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 rbg (u,b0VGamma n u)=0 ∧
        φbg (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) rbg (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2)
    (hExterior : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rbg p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    (hCurveCone :
      let U := ((2 : ℝ)^(33/20 : ℝ)*curveCoeffEps (b0c n) Λ 0)^(-4/7 : ℝ)
      uIn ∈ Ico (-(min 1 U)) 0)
    (hCurveRange :
      J ⊆ Ioc 0 (min (1/16) (1/(16*(1+|Real.log |Λ| / Real.log 4|)))))
    {W : ℝ} (hW : 0 < W)
    (hWidth : ∀ ε ∈ Icc (sInf J) (sSup J), W ≤ bnTildeV n uIn V0 Ω2 rbg ε V0) :
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ},
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 rbg ε) (Icc 0 V0) W
    let Oold := fun e => bnc09PhysicalConeLapse n uIn V0 e Ω2 rbg
    let chart := bnc01CommonCoordinate n (uEps (sInf J)/4)
    let X := chart ∘ Vcut
    let Jv := fun e => Icc (b0VGamma n (uEps e)) (Vcut e)
    let toXi := fun (p : ℝ × ℝ) => (p.1,chart p.2)
    let D := fun e => bnc04Domain uIn (uEps e) (X e)
    let Dv := fun e => (Icc uIn (uEps e) ×ˢ Jv e) ∩ toXi ⁻¹' D e
    let Ωv := fun e (p : ℝ × ℝ) => Ω e (toXi p) * derivWithin chart (Jv e) p.2
    let rv := fun e p => r e (toXi p)
    let φv := fun e p => φ e (toXi p)
    let initialXi := fun e => {p ∈ D e | p.1=uIn}
    let initialV := fun e => {p ∈ Dv e | p.1=uIn}
    let inv := fun e => Function.invFunOn chart (Icc (b0VGamma n (uEps e)) (Vcut e))
    let Ωd := fun e (p : ℝ × ℝ) =>
      derivWithin (inv e) (Icc (uEps e) (X e)) p.2 * Oold e (inv e p.2)
    let rd := fun e (p : ℝ × ℝ) => rbg (uEps e,inv e p.2)
    let φd := fun e (p : ℝ × ℝ) => (1-e)*φbg (uEps e,inv e p.2)
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ {p : ℝ × ℝ | p.1=Elem.uEps ε ∧ p.2 ∈ Icc (Elem.uEps ε) (X ε)}, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(Elem.b0c n)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)),

    ∀ {H5 H6 : Prop}
      (_hBncdZ :
        (∃ M > 0, ∀ i : Fin 6, i.val < 4 → ∀ ε ∈ Icc (sInf J) (sSup J),
          let S := bncdClosedPiece n Λ uIn (uEps (sInf J)/4) ε (X ε) i
          ∀ p ∈ S, M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV S (r ε) p| + |partialV S (φ ε) p| +
            |partialV S (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M) ∧
        (H5 → H6 → ∃ M > 0, ∀ ε ∈ Icc (sInf J) (sSup J), ∀ i : Fin 6,
          let S := bncdClosedPiece n Λ uIn (uEps (sInf J)/4) ε (X ε) i
          ∀ p ∈ S,
          M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV S (r ε) p| + |partialV S (φ ε) p| +
            |partialV S (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M)),
    H5 → H6 →
    ∃ B > 0,
      (∀ ε ∈ J, ∀ p ∈ D ε,
      (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
        (|((partialU (D ε))^[i] ((partialV (D ε))^[j] (Ω ε))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (r ε))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (φ ε))) p|)) ≤ B ∧
      B⁻¹ ≤ Ω ε p ∧ B⁻¹ ≤ partialV (D ε) (r ε) p) ∧
      (∀ ε ∈ J,
        YClass.ckNorm 4 V0 (bnTildeV n uIn V0 Ω2 rbg ε) +
          YClass.ckNorm 4 (bnTildeV n uIn V0 Ω2 rbg ε V0)
            (Function.invFunOn (bnTildeV n uIn V0 Ω2 rbg ε) (Icc 0 V0)) ≤ B) ∧
      ∀ ε ∈ J,
        let c := uEps ε
        let Vε := coordV n (vCurveEps (b0c n) Λ ε c)
        let F := fun V => ∫ t in (0 : ℝ)..V,
          (2*|c|^(b0c n^2)/(Ω2 (c,t)/partialV (b0P n uIn V0) rbg (c,t)))^(ε*(2-ε))
        let Iphys := Icc Vε V0
        let Wphys := Icc (F Vε) (F V0)
        let G := invFunOn F Iphys
        IsIncrDiffeoOn 4 F G Iphys Wphys ∧
        EqOn F (bnTildeV n uIn V0 Ω2 rbg ε) (Icc 0 V0) ∧
        sSup {x : ℝ | ∃ j ≤ (4 : ℕ), ∃ V ∈ Iphys, x = |iteratedDerivWithin j F Iphys V|} +
          sSup {x : ℝ | ∃ j ≤ (4 : ℕ), ∃ w ∈ Wphys, x = |iteratedDerivWithin j G Wphys w|} ≤ B := by
  intro κ₁ Ω r φ Vcut Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd
    hBn05 H5 H6 hBncdZ h5 h6
  obtain ⟨B,hB,hFields,hChart⟩ :=
    bn05f_on_compact_at_actual_cutoff_of_inputs hn hΛ huIn hu1 hV0
      hCompact hNonempty hJ hbg hExterior hCurveCone hCurveRange hW hWidth
      (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) hBn05 hBncdZ h5 h6
  have hlo := hCompact.sInf_mem hNonempty
  have hhi := hCompact.sSup_mem hNonempty
  have hab := le_csSup hCompact.bddAbove hlo
  have hHull : Icc (sInf J) (sSup J) ⊆
      Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) :=
    fun _ he => ⟨(hJ hlo).1.trans_le he.1,he.2.trans_lt (hJ hhi).2⟩
  obtain ⟨M,hM,hFullChart⟩ :=
    bn05f_full_physical_chart_norm hn hΛ huIn hu1 hV0 hab hHull hbg hExterior hCurveCone
      (hCurveRange hhi).2
  have hBM : B ≤ max B M := le_max_left _ _
  have hi : (max B M)⁻¹ ≤ B⁻¹ := (inv_le_inv₀ (hB.trans_le hBM) hB).mpr hBM
  refine ⟨max B M,hB.trans_le hBM,?_,fun ε he => (hChart ε he).trans hBM,?_⟩
  · intro ε he p hp
    obtain ⟨hb,hΩ,hr⟩ := hFields ε he p hp
    exact ⟨hb.trans hBM,hi.trans hΩ,hi.trans hr⟩
  · intro ε he
    have he' : ε ∈ Icc (sInf J) (sSup J) :=
      ⟨csInf_le hCompact.bddBelow he,le_csSup hCompact.bddAbove he⟩
    obtain ⟨hd,heq,_,hnorm⟩ := hFullChart ε he'
    exact ⟨hd,heq,hnorm.trans (le_max_right _ _)⟩

end CriticalCollapse.BnChainC
