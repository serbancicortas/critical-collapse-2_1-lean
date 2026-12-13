module

public import CriticalCollapse.Proofs.NonColl.ConeRayIdentification
public import CriticalCollapse.Proofs.Boot271.Root
public import CriticalCollapse.Proofs.Eps290.InteriorLapse
public import CriticalCollapse.Proofs.RrChainA.CurveInclusions
public import CriticalCollapse.Proofs.RrChainA.CenterSource
public import CriticalCollapse.Proofs.RrChainA.ClippedInitial
public import CriticalCollapse.Proofs.RrChainA.Boundary

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory CentreExt LocRi191 Gcc258 Geom NCData Elem Rrx294 Ri211 MiscBGB GammaCe
open scoped ContDiff

/-- R63B-3, RR-63B-STEPS L161–165 and Definition 6.1: the normalized
lapse on the compact interior cone is obtained by integrating its
Raychaudhuri coefficient. The entire cone tuple satisfies the
within-interval constraint. -/
theorem r63b3_interiorConeTuple {seam top eps : ℝ} {R Φ : ℝ → ℝ}
    (htop : seam < top) (hR : ContDiffOn ℝ ∞ R (Icc seam top))
    (hΦ : ContDiffOn ℝ ∞ Φ (Icc seam top))
    (hdR : ∀ v ∈ Icc seam top, 0 < derivWithin R (Icc seam top) v) :
    ∃ XL : ℝ → ℝ × ℝ × ℝ,
      ContDiffOn ℝ ∞ XL (Icc seam top) ∧
      (∀ v ∈ Icc seam top, GtCore148.edgeRay (Icc seam top) XL v = 0) ∧
      (∀ v, (XL v).1 = R v ∧ (XL v).2.2 = (1-eps)*Φ v) ∧
      (XL seam).2.1 = 0 := by
  let I := Icc seam top
  let dR := derivWithin R I
  let dΦ := derivWithin Φ I
  let q := fun v => (derivWithin dR I v + R v*((1-eps)*dΦ v)^2)/dR v
  let L := Eps290.interiorLogLapse seam q
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc htop
  have hdRreg : ContDiffOn ℝ ∞ dR I := ((contDiffOn_infty_iff_derivWithin hu).1 hR).2
  have hddRreg := ((contDiffOn_infty_iff_derivWithin hu).1 hdRreg).2
  have hdΦreg : ContDiffOn ℝ ∞ dΦ I := ((contDiffOn_infty_iff_derivWithin hu).1 hΦ).2
  have hq : ContDiffOn ℝ ∞ q I :=
    (hddRreg.add (hR.mul ((contDiffOn_const.mul hdΦreg).pow 2))).div hdRreg
      (fun v hv => (hdR v hv).ne')
  have hL (v : ℝ) (hv : v ∈ I) : HasDerivWithinAt L (q v) I v := by
    let : Fact (v ∈ Icc seam top) := ⟨hv⟩
    have hi : IntervalIntegrable q volume seam v := by
      apply ContinuousOn.intervalIntegrable
      apply hq.continuousOn.mono
      rw [uIcc_of_le hv.1]
      exact Icc_subset_Icc le_rfl hv.2
    exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc seam top)
      (t := Icc seam top) hi
      (hq.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc v)
      (hq.continuousOn v hv)
  have hLreg : ContDiffOn ℝ ∞ L I := (contDiffOn_infty_iff_derivWithin hu).2
    ⟨fun v hv => (hL v hv).differentiableWithinAt,
      hq.congr (fun v hv => (hL v hv).derivWithin (hu v hv))⟩
  refine ⟨fun v => (R v,L v,(1-eps)*Φ v),
    hR.prodMk (hLreg.prodMk (contDiffOn_const.mul hΦ)),?_,
    fun _ => ⟨rfl,rfl⟩,by simp [L,Eps290.interiorLogLapse]⟩
  intro v hv
  change iteratedDerivWithin 2 R I v - derivWithin L I v * dR v +
    R v * (derivWithin (fun s => (1-eps)*Φ s) I v)^2 = 0
  rw [(hL v hv).derivWithin (hu v hv),derivWithin_const_mul_field]
  simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
  change derivWithin dR I v - q v*dR v + R v*((1-eps)*dΦ v)^2 = 0
  dsimp only [q]
  have hne : dR v ≠ 0 := (hdR v hv).ne'
  rw [div_mul_cancel₀ _ hne]
  ring

/-- R63B-3, RR-63B-STEPS L161–165: the repaired near-vertex solution
makes the characteristic tuple into mixed data on the full range of
centre times. The triangle used for corner compatibility may be
smaller than the eventual development's chart. -/
theorem r63b3_mixedData_of_prescribedCone
    {uIn a seam b top Λ c eps : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hIn : uIn < seam) (ha : a < seam) (hb : seam < b) (hb0 : b < 0)
    (hbtop : b ≤ top) (hΛ : Λ < 0) (hc : c ≠ 0) (he0 : 0 < eps) (he2 : eps < 2)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a b) Ω r φ)
    (hcentre : HasCenterData (centreTriangle a b) (phiCenterLog c) Ω r φ)
    {XL : ℝ → ℝ × ℝ × ℝ}
    (hXL : ContDiffOn ℝ 3 XL (Icc seam top))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc seam top))
    (hRay : ∀ v ∈ Icc seam top, GtCore148.edgeRay (Icc seam top) XL v = 0)
    (hpos : ∀ v ∈ Ioc seam top, 0 < (XL v).1)
    (hR : EqOn (fun v => (XL v).1) (fun v => r (seam,v)) (Icc seam b))
    (hΦ : EqOn (fun v => (XL v).2.2) (fun v => (1-eps)*φ (seam,v)) (Icc seam b))
    (hL0 : (XL seam).2.1 = 0) :
    ∃ η > 0, ∃ W R F : ℝ × ℝ → ℝ,
      MixedData 3 Λ uIn seam top η (phiCenterLog ((1-eps)*c)) XL W R F := by
  let T := centreTriangle a b
  have hm : MapsTo (fun v : ℝ => (seam,v)) (Icc seam b) T :=
    fun _ hv => ⟨ha.le,hv.1,hv.2⟩
  have hbSol := hs 3 (by norm_num)
  have hlower := LocPos.locexPos (hbSol.2.2.2.1.of_le (by norm_num)) hΛ.le
    hbSol.2.2.1.continuousOn (fun p hp => (hbSol.2.2.2.2.2.1 p hp).le)
    (fun p hp => (hbSol.2.2.2.2.2.2 p hp).2.1)
    (fun v hv => (hcentre.1 (v,v) ⟨hv.1,le_rfl,hv.2⟩).2.mpr rfl)
    (fun v hv => (hcentre.2 (v,v) ⟨hv.1,le_rfl,hv.2⟩ rfl).1)
  have hrv (v : ℝ) (hv : v ∈ Icc seam b) :
      0 < derivWithin (fun s => r (seam,s)) (Icc seam b) v := by
    have he := GammaCe.trace_hasDerivWithinAt hm
      (hbSol.2.2.2.1.differentiableOn (by norm_num) (seam,v) (hm hv))
    rw [he.derivWithin (uniqueDiffOn_Icc hb v hv)]
    linarith [(hlower (seam,v) (hm hv)).2.2.1]
  obtain ⟨w,hw,hwp,hw0,hODE,hInterior⟩ :=
    NonColl.nonCollapsingDataDefinition_coneRayIdentification hb hbtop hXL hrXL
      hRay hrv hR hΦ hL0
  obtain ⟨hvertex,δ,hδ,W,R,F,hsCorner,hcCorner,hcone,_⟩ :=
    NonColl.nonCollapsingDataDefinition_sourceConeCorner ha hb hb0 hΛ hc he0 he2
      hs hcentre hw hwp hw0 hODE hbtop hrXL hInterior
  let η := min δ (min (seam-uIn) (top-seam))
  have hη : 0 < η := lt_min hδ (lt_min (sub_pos.mpr hIn) (sub_pos.mpr (hb.trans_le hbtop)))
  have hηδ : η ≤ δ := min_le_left _ _
  have hηL : uIn ≤ seam-η := by
    have hh : η ≤ seam-uIn := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hh]
  have hηR : seam+η ≤ top := by
    have hh : η ≤ top-seam := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hh]
  have hsub : kM (seam-η) seam (seam+η) ⊆ kM (seam-δ) seam (seam+δ) := by
    intro p hp
    exact ⟨by linarith only [hp.1,hηδ],hp.2.1,hp.2.2.1,by linarith only [hp.2.2.2,hηδ]⟩
  have hUD : UniqueDiffOn ℝ (kM (seam-η) seam (seam+η)) :=
    gtContU_uniqueDiff_kM (sub_lt_self _ hη) (lt_add_of_pos_right _ hη)
  have hsol := Model2.isDoubleNullSolution_mono hsCorner hsub hUD
  obtain ⟨_,hD,hW,hRreg,hF,hposW,heq⟩ := hsCorner
  have hsCorner₂ : IsDoubleNullSolution 2 Λ (kM (seam-δ) seam (seam+δ)) W R F :=
    ⟨le_rfl,hD,hW.of_le (by norm_num),hRreg.of_le (by norm_num),
      hF.of_le (by norm_num),hposW,heq⟩
  have hdata := LocRi191.hasCenterData_restrict hsCorner₂ hcCorner hsub hUD
  have hcReg : ContDiffOn ℝ 4 (phiCenterLog ((1-eps)*c)) (Icc uIn seam) := by
    unfold phiCenterLog
    apply contDiffOn_const.mul
    apply contDiffOn_id.neg.log
    intro v hv
    change -v ≠ 0
    have hv0 := hv.2.trans_lt (hb.trans hb0)
    linarith
  refine ⟨η,hη,W,R,F,by norm_num,hIn,hη,hηL,hηR,hcReg,hXL,hrXL,hRay,
    hvertex,hpos,hsol,?_,?_,?_⟩
  · intro p hp hpc
    have hh := hdata.1 p hp
    exact lt_of_le_of_ne hh.1 (fun hz => hpc (hh.2.mp hz.symm))
  · intro t ht
    have htK : (t,t) ∈ kM (seam-η) seam (seam+η) :=
      ⟨ht.1,ht.2,le_rfl,ht.2.trans (le_add_of_nonneg_right hη.le)⟩
    have hh := hdata.2 (t,t) htK rfl
    exact ⟨(hdata.1 (t,t) htK).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  · intro v hv
    exact hcone v ⟨hv.1,hv.2.trans (add_le_add_right hηδ seam)⟩

/-- R63B-3, RR-63B-STEPS L161–165: the whole Region I outgoing edge
has a small background triangle around its vertex. The strict factor
in P4(ii) leaves room on the inward side of the cone. -/
theorem r63b3_backgroundConeTriangle {c Λ eps uIn : ℝ} (hΛ : Λ < 0)
    (hc0 : (7/8 : ℝ) ≤ c^2) (hc1 : c^2 < 1)
    (he0 : 0 < eps) (he1 : eps ≤ 1/16)
    (hecut : eps ≤ 1/(16*(1+|Real.log (|Λ|) / Real.log 4|)))
    (hIn : uIn < uEps eps) :
    ∃ a, a < uEps eps ∧
      centreTriangle a (vCurveEps c Λ eps (uEps eps)) ⊆
        regionK (c^2) (curveCoeffEps c Λ 0) uIn := by
  let seam := uEps eps
  let top := vCurveEps c Λ eps seam
  let K := curveCoeffEps c Λ 0
  let boundary := fun u : ℝ => -(K*|u|^(c^2+2))
  have hs : seam < 0 := uEps_neg he0
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hce : cEps c eps ≠ 0 := by
    have h := (rrP_parameterShifts hc0 hc1 he0.le he1).2.2.2.1
    exact sq_pos_iff.mp (by linarith only [h])
  have hTop : top < boundary seam := by
    change vCurveEps c Λ eps seam < _
    rw [rrP_curveFormula hce]
    have h := rrP_endpointCurveComparison hΛ hc0 hc1 he0 he1 hecut
    dsimp only [boundary]
    have hpos : 0 < K*|seam|^(c^2+2) :=
      mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hs.ne) _)
    change 2*(K*|seam|^(c^2+2)) ≤ _ at h
    linarith only [h,hpos]
  have hTop0 : top < 0 := vCurveEps_neg c Λ eps seam hΛ hce hs
  have hcont : Continuous boundary := by
    exact (continuous_const.mul
      (continuous_abs.rpow_const (fun _ => Or.inr (by positivity)))).neg
  have hopen : IsOpen {u : ℝ | top < boundary u} := isOpen_lt continuous_const hcont
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hopen seam hTop
  let a := seam - min (d/2) ((seam-uIn)/2)
  have hp : 0 < min (d/2) ((seam-uIn)/2) := lt_min (half_pos hd) (half_pos (sub_pos.mpr hIn))
  have ha : a < seam := sub_lt_self _ hp
  have haIn : uIn ≤ a := by
    have h := min_le_right (d/2) ((seam-uIn)/2)
    dsimp [a]
    linarith only [h,hIn]
  have haBall : a ∈ Metric.ball seam d := by
    rw [Metric.mem_ball,Real.dist_eq]
    have he : a-seam = -(min (d/2) ((seam-uIn)/2)) := by dsimp [a]; ring
    rw [he,abs_neg,abs_of_pos hp]
    exact (min_le_left _ _).trans_lt (by linarith only [hd])
  have haTop : top < boundary a := hball haBall
  refine ⟨a,ha,?_⟩
  intro p hpT
  have hu : p.1 < 0 := (hpT.2.1.trans hpT.2.2).trans_lt hTop0
  have habs : |p.1| ≤ |a| := by
    rw [abs_of_neg hu,abs_of_neg (ha.trans hs)]
    exact neg_le_neg hpT.1
  have hmono := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) habs (show 0 ≤ c^2+2 by positivity)) hK.le
  exact ⟨haIn.trans hpT.1,hu,hpT.2.1,hpT.2.2.trans
    (haTop.le.trans (neg_le_neg hmono))⟩

/-- R63B-3, RR-63B-STEPS L161–165: on the compact Region I part of the
physical cone the Definition 6.1 prescription supplies data for the
mixed continuation theorem. The
background fields agree with the selected source family on this cone. -/
theorem r63b3_sourceMixedData {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < epsRR → uIn < uEps eps →
    let seam := uEps eps
    let top := vCurveEps c Λ eps seam
    let BG := regionK (c^2) (curveCoeffEps c Λ 0) uIn
    curveCoeffEps c Λ eps*|uIn|^((cEps c eps)^2+1) < 1 ∧
    ∃ (ΩB rB φB : ℝ × ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ BG ΩB rB φB) ∧
      HasCenterData BG (phiCenterLog c) ΩB rB φB ∧
      (∀ v ∈ Icc seam top, (seam,v) ∈ BG ∧
        0 < partialV BG rB (seam,v) ∧
        (XL v).1 = rB (seam,v) ∧ (XL v).2.2 = (1-eps)*φB (seam,v)) ∧
      EqOn ΩB (bgSourceLapse hn hΛ uIn) BG ∧
      EqOn rB (bgSourceRadius hn hΛ uIn) BG ∧
      EqOn φB (fun p => (c/b0c n)*bgSourceScalar hn hΛ uIn p) BG ∧
      (XL seam).2.1 = 0 ∧
      ∃ η > 0, ∃ W R F : ℝ × ℝ → ℝ,
        MixedData 3 Λ uIn seam top η (phiCenterLog (cEps c eps)) XL W R F := by
  obtain ⟨_,_,_,_,UR,hUR,_,_,_,_,eR,heR,_,heRCap,HR⟩ :=
    rr63a_source (eta := 1) hn hΛ one_pos
  obtain ⟨_,_,Khi,hKhi,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let UC := 1/(2*Khi+1)
  have hUC : 0 < UC := by dsimp [UC]; positivity
  have hUC1 : UC ≤ 1 := by
    dsimp [UC]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have HUC {d K x : ℝ} (hd : 0 ≤ d) (hK : 0 ≤ K) (hKhi' : K ≤ Khi)
      (hx : 0 < x) (hxU : x ≤ UC) : K*x^(d+1) < 1 := by
    have hp := Real.rpow_le_rpow_of_exponent_ge hx (hxU.trans hUC1)
      (show 1 ≤ d+1 by linarith)
    rw [Real.rpow_one] at hp
    have hKUC : Khi*UC < 1 := by
      dsimp [UC]
      rw [mul_one_div,div_lt_iff₀ (by positivity)]
      linarith
    exact (mul_le_mul hKhi' (hp.trans hxU)
      (Real.rpow_nonneg hx.le _) hKhi.le).trans_lt hKUC
  let e4 := 1/(16*(1+|Real.log (|Λ|) / Real.log 4|))
  have he4 : 0 < e4 := by dsimp [e4]; positivity
  let e := min eR (min e4 (1/16))
  refine ⟨min UR UC,lt_min hUR hUC,e,lt_min heR (lt_min he4 (by norm_num)),
    (min_le_left _ _).trans heRCap,?_⟩
  intro c hc uIn huIn hU eps heps he hIn seam top BG
  have heR' := he.trans_le (min_le_left eR (min e4 (1/16)))
  have he4' : eps ≤ e4 := he.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he16 : eps ≤ 1/16 := he.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hKB : 0 < curveCoeffEps c Λ 0 := rrP_curveCoefficient_pos hΛ
  have hKE : 0 < curveCoeffEps c Λ eps := rrP_curveCoefficient_pos hΛ
  have hparE := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc heps.le he16
  have hcutB := HUC (sq_nonneg c) hKB.le
    (HK c 0 hc le_rfl (by norm_num)).2 (abs_pos.mpr huIn.ne) (hU.trans (min_le_right _ _))
  have hcutE := HUC (sq_nonneg (cEps c eps)) hKE.le
    (HK c eps hc heps.le he16).2 (abs_pos.mpr huIn.ne) (hU.trans (min_le_right _ _))
  have hce : cEps c eps ≠ 0 := by
    have h := ((Riabc272.riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparE).1
    exact sq_pos_iff.mp (by linarith only [h])
  have hs : seam < 0 := uEps_neg heps
  have hc0 := (rrP_sourceParameterBounds hn hc).1
  have hc1 := (rrP_sourceParameterBounds hn hc).2
  have htop : seam < top := (r63b3_mixedData_le_regionIEps hIn.le hs hΛ hce hcutE).1
  have hTop0 : top < 0 := vCurveEps_neg c Λ eps seam hΛ hce hs
  obtain ⟨a,ha,hTri⟩ := r63b3_backgroundConeTriangle hΛ hc0 hc1 heps he16 he4' hIn
  obtain ⟨⟨_,ΩB,rB,φB,hsol,hdata,hΩ,hr,hφ⟩,_⟩ :=
    HR c hc uIn huIn (hU.trans (min_le_left _ _)) eps heps heR' hIn
  have hbSub : BG ⊆ regionK (c^2) ((4 : ℝ)^(zC c-1)*|Λ|^(1/c^2)) uIn := by
    have hCoef : (4 : ℝ)^(zC c-1)*|Λ|^(1/c^2) ≤ curveCoeffEps c Λ 0 := by
      unfold curveCoeffEps zEps cEps zC
      simp only [sub_zero,one_mul]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        (Real.rpow_nonneg (abs_nonneg Λ) _)
    intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (neg_le_neg
      (mul_le_mul_of_nonneg_right hCoef (Real.rpow_nonneg (abs_nonneg _) _)))⟩
  have hUD : UniqueDiffOn ℝ BG := Riabc272.riaBc_region_uniqueDiff (sq_nonneg _) hKB huIn hcutB
  have hSolB (k : ℕ) (hk : 2 ≤ k) := Model2.isDoubleNullSolution_mono (hsol k hk) hbSub hUD
  have hDataB := LocRi191.hasCenterData_restrict (hsol 2 le_rfl) hdata hbSub hUD
  have hTriUD := uniqueDiffOn_centreTriangle (ha.trans htop)
  have hSolT (k : ℕ) (hk : 2 ≤ k) := Model2.isDoubleNullSolution_mono (hSolB k hk) hTri hTriUD
  have hDataT := LocRi191.hasCenterData_restrict (hSolB 2 le_rfl) hDataB hTri hTriUD
  have hLineT : MapsTo (fun v : ℝ => (seam,v)) (Icc seam top) (centreTriangle a top) :=
    fun _ hv => ⟨ha.le,hv.1,hv.2⟩
  have hLineB : MapsTo (fun v : ℝ => (seam,v)) (Icc seam top) BG :=
    fun _ hv => hTri (hLineT hv)
  have hLineReg : ContDiffOn ℝ ∞ (fun v : ℝ => (seam,v)) (Icc seam top) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hSmoothR : ContDiffOn ℝ ∞ (fun v => rB (seam,v)) (Icc seam top) := by
    apply contDiffOn_infty.2
    intro k
    exact (((hSolB (k+2) (by omega)).2.2.2.1.of_le
      (by exact_mod_cast (show k ≤ k+2+1 by omega))).comp (hLineReg.of_le (by norm_num)) hLineB)
  have hSmoothP : ContDiffOn ℝ ∞ (fun v => φB (seam,v)) (Icc seam top) := by
    apply contDiffOn_infty.2
    intro k
    exact (((hSolB (k+2) (by omega)).2.2.2.2.1.of_le
      (by exact_mod_cast (show k ≤ k+2 by omega))).comp (hLineReg.of_le (by norm_num)) hLineB)
  have hRder (v : ℝ) (hv : v ∈ Icc seam top) :
      derivWithin (fun t => rB (seam,t)) (Icc seam top) v = partialV BG rB (seam,v) :=
    (GammaCe.trace_hasDerivWithinAt hLineB
      ((hSolB 2 le_rfl).2.2.2.1.differentiableOn (by norm_num) _ (hLineB hv))).derivWithin
        (uniqueDiffOn_Icc htop v hv)
  have hlower := LocPos.locexPos ((hSolT 2 le_rfl).2.2.2.1.of_le (by norm_num)) hΛ.le
    (hSolT 2 le_rfl).2.2.1.continuousOn (fun p hp => ((hSolT 2 le_rfl).2.2.2.2.2.1 p hp).le)
    (fun p hp => ((hSolT 2 le_rfl).2.2.2.2.2.2 p hp).2.1)
    (fun v hv => (hDataT.1 (v,v) ⟨hv.1,le_rfl,hv.2⟩).2.mpr rfl)
    (fun v hv => (hDataT.2 (v,v) ⟨hv.1,le_rfl,hv.2⟩ rfl).1)
  have hDerPos (v : ℝ) (hv : v ∈ Icc seam top) : 0 < partialV BG rB (seam,v) := by
    have he := GammaCe.trace_hasDerivWithinAt hLineT
      ((hSolT 2 le_rfl).2.2.2.1.differentiableOn (by norm_num) _ (hLineT hv))
    rw [← hRder v hv,he.derivWithin (uniqueDiffOn_Icc htop v hv)]
    linarith only [(hlower (seam,v) (hLineT hv)).2.2.1]
  obtain ⟨XL,hXL,hRay,htrace,hL0⟩ := r63b3_interiorConeTuple (eps := eps) htop hSmoothR hSmoothP
    (fun v hv => (hRder v hv).symm ▸ hDerPos v hv)
  have hpos (v : ℝ) (hv : v ∈ Ioc seam top) : 0 < (XL v).1 := by
    rw [(htrace v).1]
    exact (hlower (seam,v) (hLineT ⟨hv.1.le,hv.2⟩)).2.2.2.2 hv.1
  refine ⟨hcutE,ΩB,rB,φB,XL,hSolB,hDataB,fun v hv => ⟨hLineB hv,hDerPos v hv,htrace v⟩,
    hΩ.mono hbSub,hr.mono hbSub,hφ.mono hbSub,hL0,?_⟩
  have hcn : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
  exact r63b3_mixedData_of_prescribedCone hIn ha htop hTop0 le_rfl hΛ hcn heps
    (he16.trans_lt (by norm_num)) hSolT hDataT
    (hXL.of_le (by norm_num)) (hXL.fst.of_le (by norm_num))
    hRay hpos (fun v _ => (htrace v).1) (fun v _ => (htrace v).2) hL0

/-- R63B-1 and R63B-3, RR-63B-STEPS L80–89,L161–165: the mixed
development realizes the cone prescription as actual solution data.
Its derivatives and vertex normalization use the development's
within-domain solution on the closed cone. -/
theorem r63b3_coneData_of_mixedDevelopment
    {uIn seam top Λ c eps : ℝ} {BG : Set (ℝ × ℝ)} {ΩB rB φB : ℝ × ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} (htop : seam < top)
    (hB : IsDoubleNullSolution 3 Λ BG ΩB rB φB)
    (hcB : HasCenterData BG (phiCenterLog c) ΩB rB φB)
    (hcone : ∀ v ∈ Icc seam top, (seam,v) ∈ BG ∧
      0 < partialV BG rB (seam,v) ∧
      (XL v).1 = rB (seam,v) ∧ (XL v).2.2 = (1-eps)*φB (seam,v))
    (hL0 : (XL seam).2.1 = 0)
    (d : BackwardDevelopment 3 Λ (kM uIn seam top) (dataM uIn seam top)
      centerLine (phiCenterLog (cEps c eps))
      (fun p => Real.exp (mixedDatum seam (phiCenterLog (cEps c eps)) XL p).2.1)
      (fun p => (mixedDatum seam (phiCenterLog (cEps c eps)) XL p).1)
      (fun p => (mixedDatum seam (phiCenterLog (cEps c eps)) XL p).2.2)) :
    ∃ D : GammaCe.NonCollapsingSolutionData seam top eps Λ,
      D.domain = BG ∧ D.domainEps = d.domain ∧
      D.OmegaSq = ΩB ∧ D.radius = rB ∧ D.phi = φB ∧
      D.OmegaEpsSq = d.lapse ∧ D.radiusEps = d.radius ∧ D.phiEps = d.scalar := by
  have he (v : ℝ) (hv : v ∈ Icc seam top) : (seam,v) ∈ dataM uIn seam top :=
    Or.inr ⟨rfl,hv⟩
  have h0 : seam ∈ Icc seam top := ⟨le_rfl,htop.le⟩
  have hc := hcB.2 _ (hcone seam h0).1 rfl
  let D : GammaCe.NonCollapsingSolutionData seam top eps Λ := {
    domain := BG
    domainEps := d.domain
    OmegaSq := ΩB
    OmegaEpsSq := d.lapse
    radius := rB
    radiusEps := d.radius
    phi := φB
    phiEps := d.scalar
    hab := htop
    solution := hB
    solutionEps := d.solution
    cone := fun v hv => (hcone v hv).1
    coneEps := fun v hv => d.contains (he v hv)
    radius_data := fun v hv => (by simpa [mixedDatum] using d.data.2.1 (he v hv) :
      d.radius (seam,v) = (XL v).1).trans (hcone v hv).2.2.1
    scalar_data := fun v hv => (by simpa [mixedDatum] using d.data.2.2 (he v hv) :
      d.scalar (seam,v) = (XL v).2.2).trans (hcone v hv).2.2.2
    dRadius_pos := fun v hv => (hcone v hv).2.1
    Omega_vertex := hc.2.2.2.2.1
    OmegaEps_vertex := by simpa [mixedDatum,hL0] using d.data.1 (he seam h0)
    dRadius_vertex := hc.1
  }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Graph node R63B-1 (RR-63B-STEPS L77–89): all four orders of
the tangential identities and the zero vertex anomaly for the actual
Region I part of the prescribed outgoing cone. The mixed development
and its source background are constructed before differentiating. -/
theorem r63b1_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < epsRR → uIn < uEps eps →
    let seam := uEps eps
    let top := vCurveEps c Λ eps seam
    ∃ D : NonCollapsingSolutionData seam top eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      EqOn D.OmegaSq (bgSourceLapse hn hΛ uIn) D.domain ∧
      EqOn D.radius (bgSourceRadius hn hΛ uIn) D.domain ∧
      EqOn D.phi (fun p => (c/b0c n)*bgSourceScalar hn hΛ uIn p) D.domain ∧
      (∀ k : ℕ, ∀ v ∈ Icc seam top,
        iteratedDerivWithin k (fun v => D.radiusEps (seam,v)-garfinkleR (seam,v)) (Icc seam top) v =
          iteratedDerivWithin k (fun v => D.radius (seam,v)-garfinkleR (seam,v)) (Icc seam top) v ∧
        iteratedDerivWithin k (fun v => D.phiEps (seam,v)-garfinklePhi ((1-eps)*c) (seam,v)) (Icc seam top) v =
          (1-eps)*iteratedDerivWithin k (fun v => D.phi (seam,v)-garfinklePhi c (seam,v)) (Icc seam top) v ∧
        iteratedDerivWithin k (fun v =>
          Real.log (D.OmegaEpsSq (seam,v)/partialV D.domainEps D.radiusEps (seam,v))-
            Real.log (garfinkleGamma ((1-eps)*c) (seam,v))) (Icc seam top) v =
          (1-eps)^2*iteratedDerivWithin k (fun v =>
            Real.log (D.OmegaSq (seam,v)/partialV D.domain D.radius (seam,v))-
              Real.log (garfinkleGamma c (seam,v))) (Icc seam top) v ∧
        iteratedDerivWithin k (fun v =>
          Real.log (D.OmegaEpsSq (seam,v))-Real.log (garfinkleGamma ((1-eps)*c) (seam,v)/2)) (Icc seam top) v =
          (1-eps)^2*iteratedDerivWithin k (fun v =>
            Real.log (D.OmegaSq (seam,v))-Real.log (garfinkleGamma c (seam,v)/2)) (Icc seam top) v +
          iteratedDerivWithin k (fun v =>
            eps*(2-eps)*Real.log (2*partialV D.domain D.radius (seam,v))) (Icc seam top) v) ∧
      eps*(2-eps)*Real.log (2*partialV D.domain D.radius (seam,seam)) = 0 := by
  obtain ⟨U,hU,e,he,heCap,H⟩ := r63b3_sourceMixedData hn hΛ
  refine ⟨U,hU,e,he,heCap,?_⟩
  intro c hc uIn huIn hcut eps he0 he1 hIn seam top
  obtain ⟨_,ΩB,rB,φB,XL,hs,hdata,hcone,hΩ,hr,hφ,hL0,η,hη,W,R,F,hDM⟩ :=
    H c hc uIn huIn hcut eps he0 he1 hIn
  obtain ⟨d,_,_,_⟩ := Boot271.gtContBoot_mixed_of_data hΛ hDM
  have htop : seam < top := (lt_add_of_pos_right _ hη).trans_le hDM.eta_right
  obtain ⟨D,hD,_,hDΩ,hDr,hDφ,_,_,_⟩ :=
    r63b3_coneData_of_mixedDevelopment htop (hs 3 (by norm_num)) hdata hcone hL0 d
  have hB : ContDiffOn ℝ ∞ D.OmegaSq D.domain ∧ ContDiffOn ℝ ∞ D.radius D.domain := by
    rw [hD,hDΩ,hDr]
    constructor
    · apply contDiffOn_infty.2
      intro k
      exact (hs (k+2) (by omega)).2.2.1.of_le
        (by exact_mod_cast (show k ≤ k+2 by omega))
    · apply contDiffOn_infty.2
      intro k
      exact (hs (k+2) (by omega)).2.2.2.1.of_le
        (by exact_mod_cast (show k ≤ k+2+1 by omega))
  have hc0 : c ≠ 0 := sq_pos_iff.mp (by linarith only [(rrP_sourceParameterBounds hn hc).1])
  have hepsCap : eps < 1 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hden : (1 : ℝ) < 200*(n : ℝ)^2 := by nlinarith
    have hCap : 1/(200*(n : ℝ)^2) < (1 : ℝ) :=
      (div_lt_iff₀ (by positivity)).2 (by simpa using hden)
    exact he1.trans (heCap.trans_lt hCap)
  have hce : cEps c eps ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hepsCap.ne') hc0
  have ht0 : top < 0 := vCurveEps_neg c Λ eps seam hΛ hce (uEps_neg he0)
  refine ⟨D,hD,?_,?_,?_,?_,r63b1_allBoundaryJets D ht0 c hB.1 hB.2⟩
  · simpa only [hD,hDΩ,hDr,hDφ] using hdata
  · simpa only [hD,hDΩ] using hΩ
  · simpa only [hD,hDr] using hr
  · simpa only [hD,hDφ] using hφ

end CriticalCollapse.RrChainA
