module

public import CriticalCollapse.Proofs.BnChainB.PrescribedRadialOverlap
public import CriticalCollapse.Proofs.BnChainB.RegionalBondiSlices
public import CriticalCollapse.Proofs.BnChainA.PrescribedStripExteriorData
public import CriticalCollapse.Proofs.RrChainD.PrescribedFiniteEstimates
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function B0 B0x287 BnChainA DoubleNull Elem GammaCe Geom LocRi191 NCData
  RrChainD Rrx294

/-- Graph node BN-05d (BRANCH-NEGATIVE L.168–171, second strip).
The full RR-65-5 supplier gives uniform positive-order scalar jets
on the actual retained incoming radial image between the second-strip
seam and zero. The native strip radius and scalar are identified by
mixed uniqueness on the same prescribed development. -/
theorem bn05d_second_strip_on_prescribed_cone {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ epsB > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0 : ℝ) 1, ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω₀ r₀ φ₀ ∧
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
    ∃ M > 0, ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
    let t := uEps eps
    let V := epsilonVSeam n c Λ eps
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c eps)
    ∀ vStar < 0, t ≤ vStar → ∀ cut ∈ Ioc 0 V₀,
    let H := bnc01CommonCoordinate n vStar
    let X := H cut
    let D := kM uIn t X
    ∀ Ωε rε φε : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ D Ωε rε φε →
    (∀ p ∈ D, p ∉ centerLine → 0 < rε p) →
    (∀ p ∈ D ∩ centerLine,
      rε p = 0 ∧ partialV D rε p = 1/2 ∧ Ωε p = 1 ∧ φε p = a p.1) →
    (∀ s ∈ Icc t X, 0 < partialV D rε (t,s)) →
    (∀ s ∈ Icc uIn X, 0 < partialV D rε (uIn,s)) →
    (∀ y ∈ Icc L cut, rε (t,H y) = r₀ (t,y) ∧ φε (t,H y) = (1-eps)*φ₀ (t,y)) →
    Icc (rε (uIn,H V)) (rε (uIn,H 0)) ⊆ Icc (rε (uIn,uIn)) (rε (uIn,X)) ∧
    ∀ j ∈ Icc (1 : ℕ) 3, ∀ ρ ∈ Icc (rε (uIn,H V)) (rε (uIn,H 0)),
      |iteratedDerivWithin j (coneDatum uIn uIn X rε φε)
        (Icc (rε (uIn,uIn)) (rε (uIn,X))) ρ| ≤ M := by
  obtain ⟨U,hU,hU1,e,he,_,C_B,hCB,hBondi⟩ :=
    regionIIEpsilonPart2_bondiC3Estimates_prescribedFiniteSource hn hΛ heta heta1 A hA
  obtain ⟨UG,hUG,_,eG,heG,_,CG,hCG,CJ,hCJ,CK,hCK,CN,hCN,B,hB,hWidth⟩ :=
    strip2GJ_prescribedSource_with_exterior_size_data hn hΛ heta heta1 A hA
  obtain ⟨US,hUS,eS,heS,_,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  let U' := min (1/2) (min U (min UG US))
  let e' := min e (min eG eS)
  refine ⟨U',lt_min (by norm_num) (lt_min hU (lt_min hUG hUS)),
    e',lt_min he (lt_min heG heS),?_⟩
  intro uIn hu V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hCurve
  have huAbs : |uIn| ≤ U' := by
    rw [abs_of_neg hu.2]
    exact neg_le.mp hu.1
  have hu0 : -1 < uIn := by
    have h := huAbs.trans (min_le_left (1/2 : ℝ) (min U (min UG US)))
    rw [abs_of_neg hu.2] at h
    linarith
  have hu1 : |uIn| ≤ 1 := huAbs.trans ((min_le_left _ _).trans (by norm_num))
  have ha : 0 < |uIn| := abs_pos.mpr hu.2.ne
  let M := C_B*(|uIn|^(-(3 : ℝ))+|uIn|^(-(20 : ℝ)))
  refine ⟨M,mul_pos hCB (add_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos ha _)),?_⟩
  intro eps he0 heB heCap t V L a vStar hStar htStar cut hCut H X D Ωε rε φε
    hSol hPos hCentre hSlope hInitial hTrace
  have huU : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have huG : uIn ∈ Ico (-UG) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).trans hu.1,hu.2⟩
  have huS : |uIn| ≤ US := huAbs.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hut : uIn < t := ((bn01_between_iff hu.2 hu0 he0).2 heCap).1
  have hJets := strip2_finiteBackgroundPaperJets hn hΛ hu.2 hV₀.1 hBG.1 hBG.2
  obtain ⟨K,J,O,G,XL,d,_,_,hKc,hK,_,hOut,_,_,_,_,_,DI,E,hDom,hΩ,hr,_,hCover,hRows⟩ :=
    hBondi uIn huU V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt hCurve eps he0
      (heB.trans (min_le_left _ _)) heCap
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,DG,EG,gDom,gΩ,gR,_,_,_,_,_,_,_,hWidthG,_,_⟩ :=
    hWidth uIn huG V₀ hV₀ Ω₀ r₀ φ₀ ⟨hBG.1,hJets,hBG.2⟩ hExt hCurve eps he0
      (heB.trans ((min_le_right _ _).trans (min_le_left _ _))) heCap
  obtain ⟨htv,hvb,hb,hLV,_⟩ := hSeam uIn hu.2 huS eps he0
    (heB.trans ((min_le_right _ _).trans (min_le_right _ _))) hut
  have hV : V < 0 := b0Vchart_neg (hvb.trans hb)
  have hn₁ : 1 ≤ n := by omega
  let w := tildeV eps (c^2) |t| (fun y => E.OmegaSq (t,y)/partialV E.domain E.radius (t,y))
  let wG := tildeV eps (c^2) |t| (fun y => EG.OmegaSq (t,y)/partialV EG.domain EG.radius (t,y))
  have hwEq : wG = w := by
    funext y
    simp only [wG,w,gDom,gΩ,gR,hDom,hΩ,hr]
  have hwidth : |w V| ≤ 1 := by
    change |wG V| ≤ 1 at hWidthG
    rwa [hwEq] at hWidthG
  let Fi := invFunOn w (Icc V 0)
  let Q := strip2 uIn t (w V)
  let rw := fun p : ℝ × ℝ => d.radius (p.1,K (Fi p.2))
  let φw := fun p : ℝ × ℝ => d.scalar (p.1,K (Fi p.2))
  have hWChart : IsIncrDiffeoOn 4 w Fi (Icc V 0) (Icc (w V) 0) :=
    strip2G_actualChartC4 (a := c^2) E hV hV₀.1.le
  have hw0 : w 0 = 0 := intervalIntegral.integral_same
  have hwLt : w V < 0 := hw0 ▸ hWChart.strictMonoOn ⟨le_rfl,hV.le⟩ ⟨hV.le,le_rfl⟩ hV
  have hFiV : Fi (w V) = V := hWChart.leftInvOn ⟨le_rfl,hV.le⟩
  have hFi0 : Fi 0 = 0 := by simpa only [hw0] using hWChart.leftInvOn ⟨hV.le,le_rfl⟩
  have hMatch := bn05_prescribed_radial_overlap (R := fun y => r₀ (t,y))
    (Φ := fun y => (1-eps)*φ₀ (t,y)) hn₁ hΛ hut (htv.trans hvb) hb hStar htStar
    hCut hK hKc d (fun y hy => ⟨(hOut y hy).1,(hOut y hy).2.2⟩)
    hSol hPos hCentre hSlope hTrace
  let χ := H ∘ Fi
  let I := Icc uIn X
  let W := Icc (w V) 0
  have hm : StrictMono H := (bnc01_common_smooth hn₁ hStar).2.1
  have hHL : H L = t := bnc01_common_centre hn₁ hStar htStar
  have hX : t < X := hHL ▸ hm (hLV.trans (hV.trans hCut.1))
  have hχ : MapsTo χ W I := by
    intro y hy
    have hz := hWChart.mapsTo_inv hy
    refine ⟨hut.le.trans ?_,hm.monotone (hz.2.trans hCut.1.le)⟩
    rw [← hHL]
    exact hm.monotone (hLV.le.trans hz.1)
  have hFields (w' : ℝ) (hw' : w' ∈ W) :
      rw (uIn,w') = rε (uIn,χ w') ∧ φw (uIn,w') = φε (uIn,χ w') := by
    have hy := hWChart.mapsTo_inv hw'
    have hMem := hCover (show (uIn,Fi w') ∈ strip2 uIn t V from ⟨le_rfl,hut.le,hy⟩)
    have h := hMatch uIn ⟨le_rfl,hut.le⟩ (Fi w')
      ⟨hLV.le.trans hy.1,hy.2.trans hCut.1.le⟩ hMem
    exact ⟨h.1.symm,h.2.symm⟩
  have hLine : MapsTo (fun s : ℝ => (uIn,s)) I D := fun _ hs => ⟨le_rfl,hut.le,hs⟩
  have hR : ContDiffOn ℝ 4 (fun y => rε (uIn,y)) I :=
    hSol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hLine
  have hφ : ContDiffOn ℝ 3 (fun y => φε (uIn,y)) I :=
    hSol.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hLine
  have hR' (s : ℝ) (hs : s ∈ I) : 0 < derivWithin (fun y => rε (uIn,y)) I s := by
    rw [(trace_hasDerivWithinAt hLine
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hLine hs))).derivWithin
        (uniqueDiffOn_Icc (hut.trans hX) s hs)]
    exact hInitial s hs
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show I.Nontrivial from ⟨uIn,⟨le_rfl,(hut.trans hX).le⟩,X,
      ⟨(hut.trans hX).le,le_rfl⟩,(hut.trans hX).ne⟩) hR (by norm_num) hR'
  have hReg : ContDiffOn ℝ 3 (coneDatum uIn uIn X rε φε) (Icc (rε (uIn,uIn)) (rε (uIn,X))) := by
    rw [← hR.continuousOn.image_Icc_of_monotoneOn (hut.trans hX).le hd.strictMonoOn.monotoneOn]
    exact hφ.comp (hd.contDiffOn_inv.of_le (by norm_num)) hd.mapsTo_inv
  have hχm : StrictMonoOn χ W := hm.comp_strictMonoOn hWChart.symm.strictMonoOn
  have hRwCont : ContinuousOn (fun s => rw (uIn,s)) W :=
    (hR.continuousOn.comp ((bnc01_common_smooth hn₁ hStar).1.continuous.comp_continuousOn
      hWChart.contDiffOn_inv.continuousOn) hχ).congr (fun s hs => (hFields s hs).1)
  have hRwMono : StrictMonoOn (fun s => rw (uIn,s)) W := by
    intro x hx y hy hxy
    change rw (uIn,x) < rw (uIn,y)
    rw [(hFields x hx).1,(hFields y hy).1]
    exact hd.strictMonoOn (hχ hx) (hχ hy) (hχm hx hy hxy)
  have hSlice : BondiConv2.fixedUSlice Q uIn = W := by
    ext v
    exact ⟨fun hv => hv.2.2,fun hv => ⟨le_rfl,hut.le,hv⟩⟩
  obtain ⟨hImage,hSub,hDer⟩ := bn05_regional_bondi_jets (m := 3) (φNative := φw)
    (hut.trans hX) hwLt hSlice hRwMono hRwCont hd.strictMonoOn hχ hFields hReg
  have hLeft : rw (uIn,w V) = rε (uIn,H V) := by
    simpa only [χ,Function.comp_apply,hFiV] using (hFields (w V) ⟨le_rfl,hwLt.le⟩).1
  have hRight : rw (uIn,0) = rε (uIn,H 0) := by
    simpa only [χ,Function.comp_apply,hFi0] using (hFields 0 ⟨hwLt.le,le_rfl⟩).1
  have hImage' : BondiConv2.fixedUSlice (Gt36.bondiMap rw '' Q) uIn =
      Icc (rε (uIn,H V)) (rε (uIn,H 0)) := by rwa [hLeft,hRight] at hImage
  refine ⟨fun x hx => hSub (hImage'.symm ▸ hx),?_⟩
  intro j hj ρ hρ
  have hρ' : ρ ∈ BondiConv2.fixedUSlice (Gt36.bondiMap rw '' Q) uIn := hImage'.symm ▸ hρ
  obtain ⟨⟨s,y⟩,hSy,hEq⟩ := hρ'
  have hs : s = uIn := congrArg Prod.fst hEq
  subst s
  have hyρ : rw (uIn,y) = ρ := congrArg Prod.snd hEq
  rw [← hDer j hj.2 ρ (hImage'.symm ▸ hρ), ← hyρ]
  have hRow := (hRows (uIn,y) hSy j hj.1 hj.2).2.2.2.1
  refine hRow.trans ?_
  have hyW : |y| ≤ 1 := (abs_le_abs_of_nonpos hSy.2.2.2 hSy.2.2.1).trans hwidth
  have hPow : |y|^((1 : ℝ)/2) ≤ 1 := Real.rpow_le_one (abs_nonneg _) hyW (by norm_num)
  have hjPow : |uIn|^(-(j : ℝ)) ≤ |uIn|^(-(3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge ha hu1 (neg_le_neg (by exact_mod_cast hj.2))
  exact mul_le_mul_of_nonneg_left (add_le_add hjPow
    (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hPow)) hCB.le

end CriticalCollapse.BnChainB
