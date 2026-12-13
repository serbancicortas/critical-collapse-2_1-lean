module

public import CriticalCollapse.Proofs.BnChainB.RegionIFirstOrderRows
public import CriticalCollapse.Proofs.BnChainB.FirstOrderRegionTransfer
public import CriticalCollapse.Proofs.BnChainB.PrescribedMixedOverlap
public import CriticalCollapse.Proofs.BnChainA.NativeRegionalRestriction
public import CriticalCollapse.Proofs.NonColl.CentreNormalization
public import CriticalCollapse.Proofs.Prio8.ClippedContinuationDomain

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function B0 B0x287 BnChainA DoubleNull Elem Geom LocRi191 NCData RrChainA

/-- Graph node BNCD-Z (BNCD-CLOSE §3.3, Z₁–Z₂). The corrected
Region-I first-order bounds hold on the actual retained common
development, with one constant for the compact perturbation
interval. The common chart may start its transition below the
matching curve. -/
theorem bncdZ_regionI_rows_on_retained_development
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e ∈ Ioo (0 : ℝ) (1/16),
    ∀ uIn ∈ Ico (-U) 0, ∀ {εa εb vStar : ℝ}, 0 < εa → εb < e → vStar < 0 →
    ∃ C ≥ (1 : ℝ),
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0D uIn) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Icc εa εb, uIn < uEps ε → uEps ε ≤ vStar →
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
    (∀ V ∈ Icc (b0VGamma n t) cut, rξ (t,H V) = rb (t,V) ∧ φξ (t,H V) = (1-ε)*φb (t,V)) →
    ∀ p ∈ regionIEps uIn t c Λ ε,
      let q := (p.1,χ p.2)
      q ∈ P ∧ C⁻¹ ≤ Ωξ q ∧ Ωξ q ≤ C ∧ 0 ≤ rξ q ∧ rξ q ≤ C ∧
        |partialV P rξ q| + |partialV P φξ q| +
          |partialV P (fun z => Real.log (Ωξ z)) q| ≤ C := by
  obtain ⟨U,hU,e,he,hRegion⟩ := bncdZ_regionI_native_rows hn hΛ
  refine ⟨U,hU,e,he,?_⟩
  intro uIn hu εa εb vStar hεa hεb hStar
  obtain ⟨M,hM,hnative⟩ := hRegion uIn hu hεa hεb
  let c := b0c n
  have hc : c ≠ 0 := (b0Par_c_pos n hn).ne'
  have he1 : εb < 1 := hεb.trans (he.2.trans (by norm_num))
  obtain ⟨b,hb,hband⟩ := bncdW_early_coordinate_bands (n := n) (uIn := uIn) hΛ hc hεa he1
  let B := max (-b) (uIn/2)
  have huB : uIn < B := (show uIn < uIn/2 by linarith [hu.2]).trans_le (le_max_right _ _)
  have hB : B < 0 := max_lt (neg_lt_zero.mpr hb) (by linarith [hu.2])
  let J := Icc uIn B
  let H := bnc01CommonCoordinate n vStar
  let χ := H ∘ b0Vchart n
  have hneg : J ⊆ Iio (0 : ℝ) := fun _ hv => hv.2.trans_lt hB
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨hPower,hPowerPos⟩ := bnc01_power_chart hn₁
  obtain ⟨hCommon,_,hCommonPos⟩ := bnc01_common_smooth hn₁ hStar
  have hχ : ContDiffOn ℝ 4 χ J :=
    (hCommon.of_le (by simp)).contDiffOn.comp ((hPower.of_le (by simp)).mono hneg)
      (fun _ _ => mem_univ _)
  have hχPos (v : ℝ) (hv : v ∈ J) : 0 < derivWithin χ J v := by
    have hP : DifferentiableAt ℝ (b0Vchart n) v :=
      ((hPower.differentiableOn (by simp)) v (hneg hv)).differentiableAt
        (isOpen_Iio.mem_nhds (hneg hv))
    have hG : DifferentiableAt ℝ H (b0Vchart n v) := hCommon.differentiable (by simp) _
    rw [(hG.hasDerivAt.comp v hP.hasDerivAt).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc huB v hv)]
    exact mul_pos (hCommonPos _) (hPowerPos v (hneg hv))
  obtain ⟨hChart,K₀,_,hJets⟩ := bnc01_compact_diffeomorphism huB hχ hχPos
  let K := max 1 K₀
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hJChart (v : ℝ) (hv : v ∈ J) :
      K⁻¹ ≤ derivWithin χ J v ∧ derivWithin χ J v ≤ K ∧
        |iteratedDerivWithin 2 χ J v| ≤ K := by
    have hInv := hChart.derivWithin_inv_eq (by norm_num) (hChart.mapsTo hv)
    rw [hChart.leftInvOn hv] at hInv
    have hlo := ((hJets 1 (by norm_num)).2 _ (hChart.mapsTo hv)).trans (le_max_right 1 K₀)
    rw [iteratedDerivWithin_one,hInv,abs_of_pos (inv_pos.mpr (hχPos v hv))] at hlo
    have hhi := ((hJets 1 (by norm_num)).1 v hv).trans (le_max_right 1 K₀)
    rw [iteratedDerivWithin_one,abs_of_pos (hχPos v hv)] at hhi
    exact ⟨by simpa using (inv_anti₀ (inv_pos.mpr (hχPos v hv)) hlo),hhi,
      ((hJets 2 (by norm_num)).1 v hv).trans (le_max_right 1 K₀)⟩
  let C := K*(M+K^2)
  have hC : 1 ≤ C := (hM.trans (le_add_of_nonneg_right (sq_nonneg _))).trans
    (le_mul_of_one_le_left (by positivity) hK)
  refine ⟨C,hC,?_⟩
  intro Ωb rb φb hs hbCentre ε he' hut htStar cut hcut
    c' t a H' χ' X P Ωξ rξ φξ hSolP hPositive hCentreP hOut
  let RI := regionIEps uIn t c Λ ε
  let vCut := vCurveEps c Λ ε t
  let Jv := Icc uIn vCut
  obtain ⟨hWidth,hNeg,Ω,r,φ,hSol,hCentre,hTrace,hRows⟩ :=
    hnative Ωb rb φb hs hbCentre ε he' hut
  have ht := uEps_neg (hεa.trans_le he'.1)
  have hUpper (p : ℝ × ℝ) (hp : p ∈ RI) : p.2 ≤ vCut :=
    hp.2.2.2.trans (Prio8.r63b3_sourceCurve_mono c Λ ε hp.2.1 ht.le)
  have hProj : MapsTo Prod.snd RI J := by
    intro p hp
    have hv := (hUpper p hp).trans_lt hNeg
    have hlow := ((hband ε he').1 p hp).2.1.1
    rw [abs_of_neg hv] at hlow
    exact ⟨hp.1.trans hp.2.2.1,(show p.2 ≤ -b by linarith only [hlow]).trans (le_max_left _ _)⟩
  have hTop : (t,vCut) ∈ RI := ⟨hut.le,le_rfl,hWidth.le,le_rfl⟩
  have hSub : Jv ⊆ J := Icc_subset_Icc_right (hProj hTop).2
  have hMap : MapsTo (fun p : ℝ × ℝ => (p.1,χ p.2)) RI P := by
    intro p hp
    have hv := (hUpper p hp).trans_lt hNeg
    have hu0 := hp.2.1.trans_lt ht
    have hId : χ p.1 = p.1 := bnc01_common_centre hn₁ hStar (hp.2.1.trans htStar)
    refine ⟨hp.1,hp.2.1,?_,?_⟩
    · rw [← hId]
      exact (bnc01_common_smooth hn₁ hStar).2.1.monotone
        ((b0Vchart_le_iff hn₁ hu0 hv).2 hp.2.2.1)
    · exact (bnc01_common_smooth hn₁ hStar).2.1.monotone ((b0Vchart_neg hv).le.trans hcut)
  have hId : EqOn χ id (Icc uIn t) := fun v hv =>
    bnc01_common_centre hn₁ hStar (hv.2.trans htStar)
  have hWidth' := hut.trans hWidth
  obtain ⟨hχv,hDer⟩ := bnasm_native_chart_restrict hChart
    (left_mem_Icc.mpr huB.le) (hProj hTop) hWidth'
  have hCap := (hMap hTop).2.2.2
  have hCapPos : t < χ vCut := by
    have hIdT : χ t = t := hId ⟨hut.le,le_rfl⟩
    calc
      t = χ t := hIdT.symm
      _ < χ vCut := hχv.strictMonoOn ⟨hut.le,hWidth.le⟩ (right_mem_Icc.mpr hWidth'.le) hWidth
  let d : BackwardDevelopment 3 Λ P (dataM uIn t X) centerLine a Ωξ rξ φξ :=
    { domain := P
      lapse := Ωξ
      radius := rξ
      scalar := φξ
      sub := subset_rfl
      relativeOpen := ⟨univ,isOpen_univ,by simp⟩
      past := ⟨subset_rfl,fun _ _ _ h _ => h⟩
      contains := by
        rintro p (hp | hp)
        · exact ⟨hp.2.1,hp.2.2,hp.1.le,hp.1.symm ▸ hp.2.2.trans (hCapPos.le.trans hCap)⟩
        · exact ⟨hp.1.symm ▸ hut.le,hp.1.le,hp.1.symm ▸ hp.2.1,hp.2.2⟩
      solution := hSolP
      data := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      positive := hPositive
      centre := hCentreP }
  let d₀ := bnasm_truncateMixedDevelopment hut hCapPos hCap d
  let dev := bnasm_pullbackMixedDevelopment hut hWidth hχv hId d₀
  have hRI : RI ⊆ dev.domain := by
    intro p hp
    have hq : (p.1,χ p.2) ∈ P := hMap hp
    have hpJv : p.2 ∈ Jv := ⟨hp.1.trans hp.2.2.1,hUpper p hp⟩
    change p ∈ kM uIn t vCut ∧ (p.1,χ p.2) ∈ P ∩ kM uIn t (χ vCut)
    exact ⟨⟨hp.1,hp.2.1,hp.2.2.1,hpJv.2⟩,hq,⟨hq.1,hq.2.1,hq.2.2.1,(hχv.mapsTo hpJv).2⟩⟩
  have hSol' := Model2.isDoubleNullSolution_mono dev.solution hRI hSol.2.1
  have hCentreFull := NonColl.nonCollapsingDataDefinition_centerNormalization hut (a := a)
    (fun u hu' => by
      have hNegU : -u ≠ 0 := neg_ne_zero.mpr (hu'.2.trans_lt ht).ne
      exact (differentiableAt_id.neg.log hNegU).const_mul _) dev
  have hCentre' := hasCenterData_restrict (gtContU_solution_two dev.solution) hCentreFull hRI hSol.2.1
  have hAt (v : ℝ) (hv : v ∈ Icc t vCut) : (t,v) ∈ RI := ⟨hut.le,le_rfl,hv⟩
  have hV (v : ℝ) (hv : v ∈ Icc t vCut) : b0Vchart n v ∈ Icc (b0VGamma n t) cut :=
    ⟨(b0Vchart_le_iff hn₁ ht (hv.2.trans_lt hNeg)).2 hv.1,
      (b0Vchart_neg (hv.2.trans_lt hNeg)).le.trans hcut⟩
  have hMatch := r63b4_prescribedRegionI_eq hΛ ht hut.le hWidth hSol' hSol hCentre' hCentre
    (fun v hv => (hOut _ (hV v hv)).1.trans (hTrace v hv).1.symm)
    (fun v hv => (hOut _ (hV v hv)).2.trans (hTrace v hv).2.symm)
    (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le (hRows _ (hAt v hv)).1)
  have hFields (p : ℝ × ℝ) (hp : p ∈ RI) :
      Ω p = paperChartLapse J χ Ωξ p ∧
      r p = paperChartField χ rξ p ∧ φ p = paperChartField χ φξ p := by
    obtain ⟨hL,hR,hP⟩ := hMatch p hp
    have hpJv : p.2 ∈ Jv := ⟨hp.1.trans hp.2.2.1,hUpper p hp⟩
    change Ωξ (p.1,χ p.2) * derivWithin χ Jv p.2 = Ω p at hL
    rw [hDer hpJv] at hL
    exact ⟨hL.symm,hR.symm,hP.symm⟩
  intro p hp q
  exact ⟨hMap hp,bncdZ_first_order_chart_transfer hK hM hSol hSolP
    (uniqueDiffOn_Icc huB) (hχ.of_le (by norm_num)) hProj hMap hJChart hFields
    (fun z hz => (hRows z hz).2) p hp⟩

end CriticalCollapse.BnChainB
