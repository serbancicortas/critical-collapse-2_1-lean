module

public import CriticalCollapse.Proofs.BnChainB.CommonLateOutgoingChart
public import CriticalCollapse.Proofs.BnChainB.PrescribedExteriorOnCommon
public import CriticalCollapse.Proofs.BnChainB.PrescribedExteriorRows
public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function B0 B0x287 BnChainA DoubleNull Elem Eps290 GammaCe Gcc258
  Geom LocRi191 NCData P51x289 RrChainD Rrx294

/-- Graph node BNCD-Z (BNCD-CLOSE §3.3, Z₆).
The prescribed exterior size estimates give the H6 rows on the retained
common polygon for each compact parameter interval. The native and
common integral coordinates are identified on the physical subinterval.
The constant is independent of the retained cutoff and the member. -/
theorem bncdZ_H6_on_prescribed_retained_family {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0 : ℝ) Vstar, ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω₀ r₀ φ₀ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω₀) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r₀ (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ₀ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r₀ (u,b0VGamma n u)=0 ∧
          hawkingMass Λ (b0P n uIn V₀) Ω₀ r₀ (u,b0VGamma n u)=0 ∧
          φ₀ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V₀) r₀ (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) →
    (∀ p ∈ regionExt uIn V₀,
      kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r₀ p ∧
      0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)) →
    let c := b0c n
    HasCurveCData c Λ uIn (regionI c Λ uIn) A (paperLapse n Ω₀) (r₀ ∘ toUV n) (φ₀ ∘ toUV n) →
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F₀ : ExteriorAuxiliaryFamily B V₀),
    localCkLimit 3 uIn V₀ F₀.lapse Ω₀ →
    localCkLimit 4 uIn V₀ F₀.radius r₀ →
    localCkLimit 3 uIn V₀ F₀.scalar φ₀ →
    ∃ δ > 0, ∀ {vStar εa εb : ℝ}, vStar < 0 → 0 < εa → εb < δ →
    ∃ M ≥ (1 : ℝ), ∀ eps ∈ Icc εa εb,
    let t := uEps eps
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c eps)
    let H := bnc01CommonCoordinate n vStar
    t ≤ vStar →
    ∀ cut ∈ Ioc (0 : ℝ) V₀, ∀ Ω r φ : ℝ × ℝ → ℝ,
    let D := kM uIn t (H cut)
    let Q := Icc uIn t ×ˢ Icc (H 0) (H cut)
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ D, p ∉ centerLine → 0 < r p) →
    (∀ p ∈ D ∩ centerLine, r p = 0 ∧ partialV D r p = 1/2 ∧ Ω p = 1 ∧ φ p = a p.1) →
    (∀ y ∈ Icc t (H cut), 0 < partialV D r (t,y)) →
    (∀ V ∈ Icc L cut, r (t,H V) = r₀ (t,V) ∧ φ (t,H V) = (1-eps)*φ₀ (t,V)) →
    ∀ p ∈ Q, M⁻¹ ≤ Ω p ∧ Ω p ≤ M ∧ 0 ≤ r p ∧ r p ≤ M ∧
      |partialV D r p|+|partialV D φ p|+|partialV D (fun q => Real.log (Ω q)) p| ≤ M := by
  obtain ⟨U,hU,Vstar,hVstar,Cext,hCext,CP,hCP,hNative⟩ :=
    bncdZ_prescribed_native_exterior_rows hn hΛ heta heta1 A hA C_H hCH
  obtain ⟨US,hUS,eS,heS,_,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  let U' := min (1/2) (min U US)
  refine ⟨U',lt_min (by norm_num) (lt_min hU hUS),Vstar,hVstar,?_⟩
  intro uIn hu V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hAdata B F₀ hΩlim hRlim hφlim
  have huU : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have huAbs : |uIn| ≤ U' := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have huS : |uIn| ≤ US := huAbs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have huSmall : -1 < uIn := by
    have h := huAbs.trans (min_le_left (1/2 : ℝ) (min U US))
    rw [abs_of_neg hu.2] at h
    linarith
  obtain ⟨δ,hδ,hMembers⟩ := hNative uIn huU V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt
    hAdata B F₀ hΩlim hRlim hφlim
  let δ' := min δ (min eS (eps1 uIn))
  have hCap : 0 < eps1 uIn := by
    unfold eps1
    have hAbs : |uIn| < 1 := by rw [abs_of_neg hu.2]; linarith
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using hAbs)))
  have hδ' : 0 < δ' := lt_min hδ (lt_min heS hCap)
  refine ⟨δ',hδ',?_⟩
  intro vStar εa εb hStar hεa hεb
  have heδ {e : ℝ} (he : e ∈ Icc εa εb) : e < δ' := he.2.trans_lt hεb
  have hTime {e : ℝ} (he : e ∈ Icc εa εb) : uEps e ∈ Ioo uIn 0 :=
    (bn01_between_iff hu.2 huSmall (hεa.trans_le he.1)).2
      ((heδ he).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨K,hK,_,_,hCharts⟩ := bncdCH_compact_common_to_late_chart hn hΛ hu.2 hV₀.1
    hBG hExt huSmall hεa hStar (fun e he => ⟨(hTime he).1.le,(hTime he).2⟩)
  obtain ⟨M,hM,hTransfer⟩ := bncdZ_prescribed_H6_on_retained (sq_nonneg c) hCext hCP hK hεa
  refine ⟨M,hM,?_⟩
  intro eps he t L a H htStar cut hCut Ω r φ D Q hSol hPos hCentre hSlope hTrace
  have ht := hTime he
  have hePos := hεa.trans_le he.1
  have hn1 : 1 ≤ n := by omega
  obtain ⟨htv,hvb,hb,_,_⟩ := hSeam uIn hu.2 huS eps hePos
    ((heδ he).le.trans ((min_le_right _ _).trans (min_le_left _ _))) ht.1
  let A₀ := b0VGamma n uIn
  let z := b0Vchart n (vCurveEps (b0c n) Λ eps t)
  let I := Icc L V₀
  let J := Icc (H 0) (H cut)
  let S := Icc (H L) (H V₀)
  let Fwide := fun V => ∫ s in (0:ℝ)..V,
    (2*|t|^(c^2)/(Ω₀ (t,s)/partialV (b0P n uIn V₀) r₀ (t,s)))^(eps*(2-eps))
  let F := fun V => ∫ s in (0:ℝ)..V,
    (2*|t|^(c^2)/(Ω₀ (t,s)/derivWithin (fun v => r₀ (t,v)) (Icc z V₀) s))^(eps*(2-eps))
  let Hwide := invFunOn H (Icc A₀ V₀)
  let Hsmall := invFunOn H I
  let x := F ∘ Hwide
  let xwide := Fwide ∘ Hsmall
  obtain ⟨_,hLz,hz,hlo,hhi,_,hF,K₀,J₀,O,G,XL,d,_,_,hKc,hK₀,_,hOut,
    _,_,_,_,_,hDom,_,_,_,_,Ωw,rw,φw,hSolW,hFields,hRows⟩ :=
    hMembers eps ⟨hePos,(heδ he).trans_le (min_le_left _ _)⟩
  have hL : L < 0 := b0Vchart_neg ht.2
  have hAL : A₀ < L := (b0Vchart_lt_iff hn1 hu.2 ht.2).2 ht.1
  have hA₀ := hAL.trans hL
  have hH := (bnc01_common_smooth hn1 hStar).2.1
  have hHwide := (bnc01_common_compact_charts hn1 hStar (hA₀.trans hV₀.1)).1
  have hHsmall := (bnc01_common_compact_charts hn1 hStar (hL.trans hV₀.1)).1
  have hSI : S ⊆ Icc (H A₀) (H V₀) := Icc_subset_Icc_left (hH.monotone hAL.le)
  have hJS : J ⊆ S := Icc_subset_Icc (hH.monotone hL.le) (hH.monotone hCut.2)
  have hInv (ξ : ℝ) (hξ : ξ ∈ S) : Hwide ξ = Hsmall ξ := by
    apply hH.injective
    exact (hHwide.rightInvOn (hSI hξ)).trans (hHsmall.rightInvOn hξ).symm
  have hDer (s : ℝ) (hs : s ∈ Icc z V₀) :
      derivWithin (fun v => r₀ (t,v)) (Icc z V₀) s =
        partialV (b0P n uIn V₀) r₀ (t,s) := by
    have hSub : Icc z V₀ ⊆ I := Icc_subset_Icc_left hLz.le
    have hp : (t,s) ∈ b0P n uIn V₀ := ⟨ht.1.le,ht.2,(hSub hs).1,hs.2⟩
    have hd := hBG.1.2.2.2.1.differentiableOn (by norm_num) _ hp
    have hSlice : BondiConv2.fixedUSlice (b0P n uIn V₀) t = I := by
      ext v
      change (uIn ≤ t ∧ t < 0 ∧ L ≤ v ∧ v ≤ V₀) ↔ _
      exact ⟨fun hv => hv.2.2,fun hv => ⟨ht.1.le,ht.2,hv.1,hv.2⟩⟩
    have hUniq : UniqueDiffWithinAt ℝ (BondiConv2.fixedUSlice (b0P n uIn V₀) t) s := by
      rw [hSlice]
      exact uniqueDiffOn_Icc (hL.trans hV₀.1) s (hSub hs)
    have hEq := BondiConv2.derivWithin_fixedUSlice_eq_partialV hUniq hd
    rw [hSlice] at hEq
    have hLine : DifferentiableWithinAt ℝ (fun v => r₀ (t,v)) I s :=
      hd.comp s ((differentiableAt_const _).prodMk differentiableAt_id).differentiableWithinAt
        (fun v hv => ⟨ht.1.le,ht.2,hv.1,hv.2⟩)
    rw [← derivWithin_subset hSub (uniqueDiffOn_Icc (hz.trans hV₀.1) s hs) hLine] at hEq
    exact hEq
  have hIntegral : EqOn F Fwide (Icc 0 V₀) := by
    intro V hV
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' := uIcc_subset_Icc ⟨le_rfl,hV₀.1.le⟩ hV hs
    simp only [hDer s ⟨hz.le.trans hs'.1,hs'.2⟩]
  have hEq : EqOn x xwide J := by
    intro ξ hξ
    have hξ' := hJS hξ
    have hV := hHsmall.mapsTo_inv hξ'
    have hh := hHsmall.rightInvOn hξ'
    have hV0 : 0 ≤ Hsmall ξ := hH.le_iff_le.mp (hh.symm ▸ hξ.1)
    change F (Hwide ξ) = Fwide (Hsmall ξ)
    rw [hInv ξ hξ']
    exact hIntegral ⟨hV0,hV.2⟩
  obtain ⟨hWide,_,_,hLower,hJets,_,_⟩ := hCharts eps he
  have hWide' : ContDiffOn ℝ 4 xwide S := hWide.contDiffOn
  have hJU := uniqueDiffOn_Icc (hH hCut.1)
  have hJet (j : ℕ) (hj : j ≤ 4) (ξ : ℝ) (hξ : ξ ∈ J) :
      iteratedDerivWithin j x J ξ = iteratedDerivWithin j xwide S ξ := by
    rw [iteratedDerivWithin_congr hEq hξ]
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hJS hJU hWide.uniqueDiffOn
      (hWide'.of_le (by exact_mod_cast hj)) hξ]
  have hLow (ξ : ℝ) (hξ : ξ ∈ J) : K⁻¹ ≤ derivWithin x J ξ := by
    have hh := hJet 1 (by norm_num) ξ hξ
    rw [iteratedDerivWithin_one,iteratedDerivWithin_one] at hh
    rw [hh]
    exact hLower ξ (hJS hξ)
  exact hTransfer hn1 hΛ he huSmall ht.1 htStar hStar (htv.trans hvb) hb
    hz hCut.1 hCut.2 hlo hhi (F := F) hF (by simp [F]) hK₀ hKc
    (fun j hj hj4 ξ hξ => (hJet j hj4 ξ hξ).symm ▸ (hJets j hj hj4).1 ξ (hJS hξ))
    hLow d hDom (fun V hV => ⟨(hOut V hV).1,(hOut V hV).2.2⟩)
    hSol hPos hCentre hSlope hTrace hSolW hFields hRows

end CriticalCollapse.BnChainB
