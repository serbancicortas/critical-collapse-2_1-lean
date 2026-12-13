module

public import CriticalCollapse.Proofs.BnChainB.FirstStripNativeRows
public import CriticalCollapse.Proofs.BnChainB.RegionIRowsOnCommonChart
public import CriticalCollapse.Proofs.BnChainB.CommonFirstStripTransition
public import CriticalCollapse.Proofs.BnChainB.EarlyRadiusWeights

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function B0 B0x287 BnChainA DoubleNull Elem EpsChainB Geom LocRi191 NCData
  RrChainA RrChainC Rrx294

/-- Graph node BNCD-Z (BNCD-CLOSE §3.3, Z₃–Z₄). The first-strip
solution with the prescribed data agrees with the retained development.
The power chart is used with the physical anomaly included. Its
closed-domain bounds are transferred to the common BNC chart. -/
theorem bncdZ_first_strip_rows_on_retained_development
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ {εa εb vStar : ℝ}, 0 < εa → εb < e → vStar < 0 →
    ∃ C ≥ (1 : ℝ),
    ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Icc εa εb, ε < eps1 uIn → uIn < uEps ε → uEps ε ≤ vStar →
    ∀ {cut : ℝ}, 0 ≤ cut →
    let c := b0c n
    let t := uEps ε
    let a := phiCenterLog (cEps c ε)
    let H := bnc01CommonCoordinate n vStar
    let χ := H ∘ b0Vchart n
    let X := H cut
    let P := kM uIn t X
    ∀ Ωξ rξ φξ : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ P Ωξ rξ φξ →
    (∀ p ∈ P, p ∉ centerLine → 0 < rξ p) →
    (∀ p ∈ P ∩ centerLine, rξ p = 0 ∧ partialV P rξ p = 1/2 ∧ Ωξ p = 1 ∧ φξ p = a p.1) →
    (∀ v ∈ Icc t X, 0 < partialV P rξ (t,v)) →
    (∀ V ∈ Icc (b0VGamma n t) cut, rξ (t,H V) = rb (t,V) ∧ φξ (t,H V) = (1-ε)*φb (t,V)) →
    ∀ p ∈ firstStrip c Λ uIn ε,
      let q := (p.1,χ p.2)
      q ∈ P ∧ C⁻¹ ≤ Ωξ q ∧ Ωξ q ≤ C ∧ 0 ≤ rξ q ∧ rξ q ≤ C ∧
        |partialV P rξ q| + |partialV P φξ q| +
          |partialV P (fun z => Real.log (Ωξ z)) q| ≤ C := by
  obtain ⟨US,hUS,e,he,he16,hNative⟩ := bncdZ_first_strip_native_rows hn hΛ
  obtain ⟨UC,hUC,hCover⟩ := EpsChainB.firstStrip_compactPastCover hΛ
  refine ⟨min US UC,lt_min hUS hUC,e,he,he16,?_⟩
  intro uIn hu εa εb vStar ha hb hStar
  have huS : uIn ∈ Ico (-US) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  obtain ⟨M,hM,hSource⟩ := hNative uIn huS ha hb
  let c := b0c n
  have hc := b0c_sq_eq n hn
  have hcne : c ≠ 0 := (b0Par_c_pos n hn).ne'
  have hb1 : εb < 1 := hb.trans (he16.trans_lt (by norm_num))
  obtain ⟨d,hd,hBand⟩ := bncdW_early_coordinate_bands (n := n) (uIn := uIn) hΛ hcne ha hb1
  let B := max (-d) (uIn/2)
  have huB : uIn < B := (show uIn < uIn/2 by linarith [hu.2]).trans_le (le_max_right _ _)
  have hB : B < 0 := max_lt (neg_lt_zero.mpr hd) (by linarith [hu.2])
  have hn₁ : 1 ≤ n := by omega
  let l := (2*(n:ℝ))⁻¹
  have hl : 0 < l := by dsimp [l]; positivity
  obtain ⟨K,hK,_,_,hChart⟩ := bncdCH_common_to_first_strip_chart hn₁ hStar huB hB
    (M := Icc l 1) isCompact_Icc (fun _ h => hl.trans_le h.1) 1 le_rfl
  let C := K*(M+K^2)
  have hC : 1 ≤ C :=
    (hM.trans (le_add_of_nonneg_right (sq_nonneg _))).trans (le_mul_of_one_le_left (by positivity) hK)
  refine ⟨C,hC,?_⟩
  intro V₀ hV₀ Ωb rb φb hs hCentreB ε hε hCap hut htStar cut hCut
    c' t a H χ X P Ωξ rξ φξ hSolP hPos hCentreP hSlope hTrace
  let b := 1-(cEps c ε)^2
  let S := firstStrip c Λ uIn ε
  let vCut := vCurveEps c Λ ε t
  let Q := kM uIn t vCut
  let J := Icc uIn vCut
  let pow := negativePowerChart b
  let inv := negativePowerChart b⁻¹
  let W := Icc (pow uIn) (pow vCut)
  let Y := Icc (χ uIn) (χ vCut)
  let F := fun q : ℝ × ℝ => (q.1,pow q.2)
  let T := F '' S
  let w := fun q : ℝ × ℝ => (q.1,inv q.2)
  let ξ := χ ∘ inv
  have hε0 := ha.trans_le hε.1
  have hε16 := hε.2.trans (hb.le.trans he16)
  have ht := uEps_neg hε0
  obtain ⟨htCut,hvCut,Ω,r,φ,hSolQ,hCentreQ,hOut,hSolT,hRows⟩ :=
    hSource V₀ hV₀ Ωb rb φb hs hCentreB ε hε hCap
  let L := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
  have hJ : uIn < vCut := hut.trans htCut
  have hJSub : J ⊆ Icc uIn B := by
    have hv := ((hBand ε hε).1 (t,vCut)
      (show (t,vCut) ∈ regionIEps uIn t c Λ ε from ⟨hut.le,le_rfl,htCut.le,le_rfl⟩)).2.1.1
    rw [abs_of_neg hvCut] at hv
    exact Icc_subset_Icc_right ((show vCut ≤ -d by linarith only [hv]).trans (le_max_left _ _))
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 hε0.le hε16
  have hbPos : 0 < b := sub_pos.mpr (hShift.2.2.2.2.1.trans_lt hc1)
  have hbl : l ≤ b := by
    have hi : 1-c^2 = l := by dsimp [l]; change 1-b0c n^2 = _; rw [hc]; field_simp; ring
    rw [← hi]
    exact sub_le_sub_left hShift.2.2.2.2.1 1
  have hb1' : b ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hH := bnc01_common_smooth hn₁ hStar
  have hχ : ContDiffOn ℝ 4 χ J :=
    (hH.1.of_le (by simp)).contDiffOn.comp
      (((bnc01_power_chart hn₁).1.of_le (by simp)).mono
        (fun v hv => hv.2.trans_lt hvCut)) (fun _ _ => mem_univ _)
  have hχPos (v : ℝ) (hv : v ∈ J) : 0 < derivWithin χ J v := by
    obtain ⟨hPower,hPowerPos⟩ := bnc01_power_chart hn₁
    have hv0 : v < 0 := hv.2.trans_lt hvCut
    have hP := (hPower.differentiableOn (by simp) v hv0).differentiableAt (isOpen_Iio.mem_nhds hv0)
    rw [((hH.1.differentiable (by simp) _).hasDerivAt.comp v hP.hasDerivAt).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hJ v hv)]
    exact mul_pos (hH.2.2 _) (hPowerPos v hv0)
  obtain ⟨hχD,_,_,_⟩ := bnc01_compact_diffeomorphism hJ hχ hχPos
  have hPowFull := negativePowerChart_diffeomorphism hbPos 4
  obtain ⟨hPowD,_⟩ := bnasm_native_chart_restrict hPowFull (hu.2 : uIn ∈ Iio 0)
    (hvCut : vCut ∈ Iio 0) hJ
  have hid : IsIncrDiffeoOn 4 id id W W :=
    ⟨hPowD.ordConnected',hPowD.ordConnected',hPowD.nontrivial',
      (fun _ h => h),(fun _ h => h),(fun _ _ => rfl),(fun _ _ => rfl),
      contDiffOn_id,contDiffOn_id,fun _ _ _ _ h => h⟩
  have hidJet (j : ℕ) (hj : 1 ≤ j) (_hj4 : j ≤ 4) (z : ℝ) (hz : z ∈ W) :
      |iteratedDerivWithin j (id : ℝ → ℝ) W z| ≤ 1 := by
    have hIdDer : EqOn (derivWithin (id : ℝ → ℝ) W) (fun _ => 1) W :=
      fun y hy => (hasDerivWithinAt_id y W).derivWithin (hid.uniqueDiffOn y hy)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr hIdDer hz]
    cases k <;> simp [iteratedDerivWithin_const]
  have hidLow (z : ℝ) (hz : z ∈ W) : (1:ℝ)⁻¹ ≤ derivWithin id W z := by
    rw [(hasDerivWithinAt_id z W).derivWithin (hid.uniqueDiffOn z hz),inv_one]
  obtain ⟨hXi,hJets,_,_,_⟩ := hChart b ⟨hbl,hb1'⟩ uIn vCut hJ hJSub id id W hid
    (fun j hj hj4 => ⟨hidJet j hj hj4,hidJet j hj hj4⟩) hidLow
  have hξJ (z : ℝ) (hz : z ∈ W) :
      K⁻¹ ≤ derivWithin ξ W z ∧ derivWithin ξ W z ≤ K ∧
        |iteratedDerivWithin 2 ξ W z| ≤ K := by
    let ψ := pow ∘ invFunOn χ (Icc uIn B)
    have hXi' : IsIncrDiffeoOn 4 ψ ξ Y W := hXi
    have hXPos := hXi'.derivWithin_pos (by norm_num) (hXi'.mapsTo_inv hz)
    have hInv := hXi'.derivWithin_inv_eq (by norm_num) hz
    have hHigh : |iteratedDerivWithin 1 ξ W z| ≤ K := (hJets 1 le_rfl (by norm_num)).2 z hz
    have hInvHigh : |iteratedDerivWithin 1 ψ Y (ξ z)| ≤ K :=
      (hJets 1 le_rfl (by norm_num)).1 _ (hXi'.mapsTo_inv hz)
    rw [iteratedDerivWithin_one,abs_of_pos (hXi'.symm.derivWithin_pos (by norm_num) hz)] at hHigh
    rw [iteratedDerivWithin_one,abs_of_pos hXPos] at hInvHigh
    exact ⟨hInv.symm ▸ inv_anti₀ hXPos hInvHigh,hHigh,(hJets 2 (by norm_num) (by norm_num)).2 z hz⟩
  have hId : EqOn χ id (Icc uIn t) := fun v hv =>
    bnc01_common_centre hn₁ hStar (hv.2.trans htStar)
  have hCap' : χ vCut ≤ X := hH.2.1.monotone ((b0Vchart_neg hvCut).le.trans hCut)
  have hMap (p : ℝ × ℝ) (hp : p ∈ Q) : (p.1,χ p.2) ∈ P := by
    have hJp : p.2 ∈ J := ⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩
    have hlo := hχD.strictMonoOn.monotoneOn ⟨hp.1,hp.2.1.trans htCut.le⟩ hJp hp.2.2.1
    rw [hId ⟨hp.1,hp.2.1⟩] at hlo
    exact ⟨hp.1,hp.2.1,hlo,(hχD.mapsTo hJp).2.trans hCap'⟩
  have hCapPos : t < χ vCut := by
    calc
      t = χ t := (hId ⟨hut.le,le_rfl⟩).symm
      _ < χ vCut := hχD.strictMonoOn ⟨hut.le,htCut.le⟩ (right_mem_Icc.mpr hJ.le) htCut
  let dev : BackwardDevelopment 3 Λ P (dataM uIn t X) centerLine a Ωξ rξ φξ :=
    { domain := P
      lapse := Ωξ
      radius := rξ
      scalar := φξ
      sub := subset_rfl
      relativeOpen := ⟨univ,isOpen_univ,by simp⟩
      past := ⟨subset_rfl,fun _ _ _ h _ => h⟩
      contains := by
        rintro p (hp | hp)
        · exact ⟨hp.2.1,hp.2.2,hp.1.le,hp.1.symm ▸ hp.2.2.trans (hCapPos.le.trans hCap')⟩
        · exact ⟨hp.1.symm ▸ hut.le,hp.1.le,hp.1.symm ▸ hp.2.1,hp.2.2⟩
      solution := hSolP
      data := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      positive := hPos
      centre := hCentreP }
  have hCone (v : ℝ) (hv : v ∈ Icc t vCut) : (t,v) ∈ Q := ⟨hut.le,le_rfl,hv⟩
  have hOutEq (v : ℝ) (hv : v ∈ Icc t vCut) :
      r (t,v) = rξ (t,χ v) ∧ φ (t,v) = φξ (t,χ v) := by
    have hv0 := hv.2.trans_lt hvCut
    have hvV : b0Vchart n v ∈ Icc (b0VGamma n t) cut :=
      ⟨(b0Vchart_le_iff hn₁ ht hv0).2 hv.1,(b0Vchart_neg hv0).le.trans hCut⟩
    exact ⟨(hOut v hv).1.trans (hTrace _ hvV).1.symm,
      (hOut v hv).2.trans (hTrace _ hvV).2.symm⟩
  have hNativeSlope (v : ℝ) (hv : v ∈ Icc t vCut) : 0 < partialV Q r (t,v) := by
    let I := Icc t vCut
    have hvJ : v ∈ J := ⟨hut.le.trans hv.1,hv.2⟩
    have hpath : HasDerivWithinAt (fun y => ((t,χ y) : ℝ × ℝ)) (0,derivWithin χ J v) I v :=
      (hasDerivWithinAt_const v I t).prodMk
        ((hχD.hasDerivWithinAt (by norm_num) hvJ).mono (Icc_subset_Icc_left hut.le))
    have hDiff := hSolP.2.2.2.1.differentiableOn (by norm_num) _ (hMap _ (hCone v hv))
    have hChain := hDiff.hasFDerivWithinAt.comp_hasDerivWithinAt v hpath
      (fun y hy => hMap _ (hCone y hy))
    have hDer : fderivWithin ℝ rξ P (t,χ v) (0,derivWithin χ J v) =
        derivWithin χ J v * partialV P rξ (t,χ v) := by
      simpa [partialV] using (fderivWithin ℝ rξ P (t,χ v)).map_smul
        (derivWithin χ J v) ((0,1) : ℝ × ℝ)
    rw [hDer] at hChain
    have hNative := GammaCe.trace_hasDerivWithinAt hCone
      (hSolQ.2.2.2.1.differentiableOn (by norm_num) _ (hCone v hv))
    have heq := (uniqueDiffOn_Icc htCut v hv).eq_deriv _ hNative
      (hChain.congr (fun y hy => (hOutEq y hy).1) (hOutEq v hv).1)
    rw [heq]
    exact mul_pos (hχPos v hvJ) (hSlope _ (hMap _ (hCone v hv)).2.2)
  have hAgree := bncdZ_retained_eq_prescribed_on_overlap hΛ hut htCut hχD hId hCap' dev
    hSolQ
    (fun p hp hpc => lt_of_le_of_ne (hCentreQ.1 p hp).1
      (fun hz => hpc ((hCentreQ.1 p hp).2.mp hz.symm)))
    (fun p hp => ⟨(hCentreQ.1 p hp.1).2.mpr hp.2,(hCentreQ.2 p hp.1 hp.2).1,
      (hCentreQ.2 p hp.1 hp.2).2.2.2.2.1,(hCentreQ.2 p hp.1 hp.2).2.1⟩)
    hNativeSlope hOutEq
  have hSQ : S ⊆ Q := fun p hp => by
    change p ∈ kM uIn (uEps ε) (vCurveEps c Λ ε (uEps ε))
    rw [← (hCover c ε hε0 hShift.2.2.2.1.le uIn huC vCut le_rfl).1]
    exact Or.inr hp
  have hProj : MapsTo Prod.snd T W := by
    rintro q ⟨p,hp,rfl⟩
    have hQ := hSQ hp
    exact hPowD.mapsTo ⟨hQ.1.trans hQ.2.2.1,hQ.2.2.2⟩
  have hPull (q : ℝ × ℝ) (hq : q ∈ T) : w q ∈ Q := by
    obtain ⟨p,hp,rfl⟩ := hq
    have hQ := hSQ hp
    have hv : p.2 ∈ J := ⟨hQ.1.trans hQ.2.2.1,hQ.2.2.2⟩
    have he : w (F p) = p := Prod.ext rfl (hPowD.leftInvOn hv)
    rw [he]
    exact hQ
  have hMapT : MapsTo (fun q : ℝ × ℝ => (q.1,ξ q.2)) T P := fun q hq => hMap _ (hPull q hq)
  have hFields (q : ℝ × ℝ) (hq : q ∈ T) :
      L q = paperChartLapse W ξ Ωξ q ∧
      (r ∘ w) q = paperChartField ξ rξ q ∧ (φ ∘ w) q = paperChartField ξ φξ q := by
    have huv := hPull q hq
    obtain ⟨hO,hR,hF⟩ := hAgree _ huv (hMap _ huv)
    have hqW := hProj hq
    have hvJ := hPowD.mapsTo_inv hqW
    have hpDer : derivWithin pow J (inv q.2) = b*(-inv q.2)^(b-1) :=
      (negativePowerChart_hasDerivAt (p := b) (hvJ.2.trans_lt hvCut)).hasDerivWithinAt.derivWithin
        (hPowD.uniqueDiffOn _ hvJ)
    have hInv := hPowD.derivWithin_inv_eq (by norm_num) hqW
    rw [hpDer] at hInv
    have hξ : derivWithin ξ W q.2 = derivWithin χ J (inv q.2) * derivWithin inv W q.2 :=
      derivWithin_comp _ (hχ.differentiableOn (by norm_num) _ hvJ)
        (hPowD.contDiffOn_inv.differentiableOn (by norm_num) _ hqW) hPowD.mapsTo_inv
    refine ⟨?_,hR,hF⟩
    change Ω (w q)/(b*(-inv q.2)^(b-1)) = Ωξ (q.1,ξ q.2)*derivWithin ξ W q.2
    change Ω (w q) = Ωξ (q.1,ξ q.2)*derivWithin χ J (inv q.2) at hO
    rw [hO,hξ,hInv,div_eq_mul_inv,mul_assoc]
  have hTransfer := bncdZ_first_order_chart_transfer hK hM
    (Ω := L) hSolT hSolP hPowD.uniqueDiffOn' (hXi.symm.contDiffOn.of_le (by norm_num))
    hProj hMapT hξJ hFields hRows
  intro p hp q
  have hpQ := hSQ hp
  have hvJ : p.2 ∈ J := ⟨hpQ.1.trans hpQ.2.2.1,hpQ.2.2.2⟩
  have hAt : (p.1,ξ (F p).2) = q := Prod.ext rfl (congrArg χ (hPowD.leftInvOn hvJ))
  exact ⟨hMap _ hpQ,hAt ▸ hTransfer (F p) (mem_image_of_mem F hp)⟩

end CriticalCollapse.BnChainB
