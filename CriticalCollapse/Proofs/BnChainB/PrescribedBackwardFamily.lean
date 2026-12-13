module

public import CriticalCollapse.Proofs.BnChainA.PrescribedBndO1
public import CriticalCollapse.Proofs.BnChainA.PrescribedIntegralJacobian
public import CriticalCollapse.Proofs.BnChainA.PrescribedNegativeConeSlope
public import CriticalCollapse.Proofs.BnChainA.PrescribedConeUniqueness
public import CriticalCollapse.Proofs.BnChainA.RetainedConeFromExterior

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 B0x287 BnChainA DoubleNull Elem Eps290 GammaCe Gcc258 Geom
  LocRi191 NCData P51x289 RrChainC RrChainD Rrx294
open scoped ContDiff

/-- Graph node BN-05 (BRANCH-NEGATIVE L.160–167
§§2–3), on the prescribed background and exterior family. The two
uniform slope rows and the regularity and centre clauses use the same
maximal mixed development. The physical cutoff can be any closed
subcone endpoint in the exterior part of the natural width. -/
theorem bn05_on_prescribed_retained_cone {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) 0, ∃ c₀ > 0, ∀ V₀ ∈ Ioc (0 : ℝ) Vstar, ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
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
    ∃ δ > 0,
    ∀ eps ∈ Ioo 0 δ,
    let t := uEps eps
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c eps)
    ∃ vStar ∈ Ioo t 0,
    let H := bnc01CommonCoordinate n vStar
    let Aold := b0VGamma n uIn
    let Jold := Icc Aold V₀
    let JH := Icc uIn (H V₀)
    let FH := Function.invFunOn H Jold
    ∃ K O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let X := K V₀
    let Q := kM uIn t X
    ∃ d : BackwardDevelopment 3 Λ Q (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d ∧ d.domain = Q ∧
    (∃ η > 0, MixedData 3 Λ uIn t X η a XL d.lapse d.radius d.scalar) ∧
    ∃ Γ : ℝ → ℝ, EqOn Γ K (Icc L V₀) ∧
    let χ := Γ ∘ FH
    let ΩH := paperChartLapse JH χ d.lapse
    let rH := paperChartField χ d.radius
    let φH := paperChartField χ d.scalar
    let ΩV := paperChartLapse Jold Γ d.lapse
    let rV := paperChartField Γ d.radius
    let φV := paperChartField Γ d.scalar
    O t = 1 ∧
    (∀ x ∈ Ico L 0, G x = 2*(n:ℝ)*|x|^((2*n-1:ℕ):ℝ)*O (inverseOutgoingChart n x)) ∧
    (∀ x ∈ Ico t 0, HasDerivWithinAt (fun y => Real.log (O y))
      (interiorLapseCoefficient t eps (fun y => r₀ (t,b0Vchart n y))
        (fun y => φ₀ (t,b0Vchart n y)) x) (Ico t 0) x) ∧
    ∀ B' ∈ Icc 0 V₀,
      let D := kM uIn t (H B')
      let P := bndRetainedOldV n uIn t B'
      IsDoubleNullSolution 3 Λ D ΩH rH φH ∧
      IsDoubleNullSolution 3 Λ P ΩV rV φV ∧
      (∀ x ∈ Icc L B', rV (t,x) = r₀ (t,x) ∧ ΩV (t,x) = G x ∧
        φV (t,x) = (1-eps)*φ₀ (t,x)) ∧
      (∀ u ∈ Icc uIn t, rH (u,u) = 0 ∧ ΩH (u,u) = 1 ∧ partialV D rH (u,u) = 1/2 ∧
        hawkingMass Λ D ΩH rH (u,u) = 0 ∧ φH (u,u) = (1-eps)*phiCenterLog c u) ∧
      (∀ p ∈ D, 0 < partialV D rH p) ∧
      (∀ p ∈ D, p ∉ centerLine → 0 < rH p) ∧
      (∀ ξ ∈ Icc uIn (H B'), c₀ ≤ partialV D rH (uIn,ξ)) ∧
      (∀ x ∈ Icc Aold B', c₀ ≤ partialV P rV (uIn,x)) ∧
      let vn := b0Vchart n (vCurveEps c Λ eps t)
      let S := Icc vn V₀
      let γ := fun x => Ω₀ (t,x)/derivWithin (fun y => r₀ (t,y)) S x
      let W := fun x => ∫ z in (0 : ℝ)..x, (2*|t|^(c^2)/γ z)^(eps*(2-eps))
      let Jw := Icc (W vn) (W V₀)
      let χw := K ∘ Function.invFunOn W S
      IsDoubleNullSolution 3 Λ (kR uIn t (W vn) (W B'))
        (paperChartLapse Jw χw d.lapse) (paperChartField χw d.radius)
        (paperChartField χw d.scalar) := by
  obtain ⟨UB,hUB,VB,hVB,Cext,hCext,hBND⟩ :=
    bndO1_prescribed_source hn hΛ heta heta1 A hA C_H hCH
  obtain ⟨UJ,VJ,κ₁,hUJ,hVJ,hκ₁,hJac⟩ :=
    bnasmC0_background_integral_lower n hn Λ hΛ C_H hCH
  obtain ⟨UN,hUN,hNeg⟩ := bnasmC0_prescribed_negative_cone n hn Λ eta A hΛ heta heta1 hA
  obtain ⟨US,hUS,eS,heS,_,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  let U := min UB (min UJ (min UN US))
  let Vstar := min VB (min VJ 1)
  refine ⟨U,lt_min hUB (lt_min hUJ (lt_min hUN hUS)),Vstar,lt_min hVB (lt_min hVJ one_pos),?_⟩
  intro uIn hu
  have hAbs : |uIn| < U := by rw [abs_of_neg hu.2]; exact neg_lt.mp hu.1
  have huN : uIn ∈ Ioo (-UN) 0 :=
    ⟨(neg_le_neg (((min_le_right UB _).trans (min_le_right UJ _)).trans (min_le_left UN US))).trans_lt hu.1,hu.2⟩
  obtain ⟨cNeg,hcNeg,hNegative⟩ := hNeg uIn huN
  let cNative := Cext⁻¹ * |uIn|^(b0c n^2+2)
  have hcNative : 0 < cNative :=
    mul_pos (inv_pos.mpr hCext) (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
  have hn1 : 1 ≤ n := by omega
  obtain ⟨c₀,hc₀,hBoth⟩ := bnasmC0_retained_cone_from_exterior hn1
    (Λ := Λ) hu.2 hcNeg hcNative hκ₁
  refine ⟨c₀,hc₀,?_⟩
  intro V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hAdata B F₀ hΩlim hRlim hφlim
  have huB : uIn ∈ Ico (-UB) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1.le,hu.2⟩
  have huJ : |uIn| ≤ UJ :=
    hAbs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huS : |uIn| ≤ US :=
    hAbs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨δB,hδB,hFamily⟩ := hBND uIn huB V₀ ⟨hV₀.1,hV₀.2.trans (min_le_left _ _)⟩
    Ω₀ r₀ φ₀ hBG hExt hAdata B F₀ hΩlim hRlim hφlim
  obtain ⟨δJ,hδJ,hLower⟩ := hJac uIn V₀ hu.2 huJ hV₀.1
    (hV₀.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    Ω₀ r₀ φ₀ hBG B F₀ hΩlim hRlim hφlim
  obtain ⟨δN,hδN,hN⟩ := hNegative V₀
    ⟨hV₀.1,hV₀.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨_,hCentre⟩ := NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV₀.1 hBG
  obtain ⟨δT,hδT,hTime⟩ := P66ExtB.cutoff_uniform_threshold (abs_pos.mpr hu.2.ne) heS
  let δ := min (min δB δJ) (min δN δT)
  refine ⟨δ,lt_min (lt_min hδB hδJ) (lt_min hδN hδT.1),?_⟩
  intro eps he t L a
  have heB : eps ∈ Ioo 0 δB := ⟨he.1,he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have heJ : eps ∈ Ioo 0 δJ := ⟨he.1,he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have heN : eps ∈ Ioo 0 δN := ⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have heT : eps ∈ Ioo 0 δT := ⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have ht := uEps_neg he.1
  have hut : uIn < t := by
    have h := (hTime eps heT).2.2
    rw [abs_of_neg hu.2,abs_of_neg ht] at h
    linarith
  have htv := (hSeam uIn hu.2 huS eps he.1 (hTime eps heT).1.2.le hut).1
  obtain ⟨vStar,hStar,Oₙ,Rₙ,Pₙ,Gₙ,hOₙ,hRPₙ,hGₙ,dN,hMaxN,hCoverN,hLapseN,hNegV,hNegH⟩ :=
    hN (kappaLN n (b0c n) Λ) Ω₀ r₀ φ₀ hBG hExt hCentre hAdata eps heN
  have hStar' : vStar ∈ Ioo t 0 := ⟨htv.trans hStar.1,hStar.2⟩
  obtain ⟨K,J,O,G,XL,d,hMax,hDom,hMixed,Γ,hΓK,hsV,hsH,hsW,hTraceV,hO0,hGneg,hORay,
    hCentH,_,hFull,hVneg,hLo,hHi,hW0,
    ⟨Ωe,re,φe,hsE,hExtMatch,hExtLower⟩,m₁,hm₁,hRet⟩ := hFamily eps heB vStar hStar'
  let H := bnc01CommonCoordinate n vStar
  let Jold := Icc (b0VGamma n uIn) V₀
  let FH := Function.invFunOn H Jold
  let JH := Icc uIn (H V₀)
  let χ := Γ ∘ FH
  let ΩH := paperChartLapse JH χ d.lapse
  let rH := paperChartField χ d.radius
  let φH := paperChartField χ d.scalar
  let Q0 := kM uIn t (H 0)
  let D0 := bndRetainedOldV n uIn t 0
  let FNeg := Function.invFunOn H (Icc L V₀)
  have hMono := (bnc01_common_smooth hn1 hStar.2).2.1
  have hCt : H L = t := bnc01_common_centre hn1 hStar.2 hStar'.1.le
  have hL0 : L < 0 := b0Vchart_neg ht
  have hH0 : t < H 0 := by rw [← hCt]; exact hMono hL0
  have hT0 : H 0 ≤ H V₀ := hMono.monotone hV₀.1.le
  have hQ0 : UniqueDiffOn ℝ Q0 := gtContU_uniqueDiff_kM hut hH0
  have hnSol := Model2.isDoubleNullSolution_mono dN.solution hCoverN hQ0
  obtain ⟨hSol0,hPos0,hR0⟩ := hRet 0 ⟨le_rfl,hV₀.1.le⟩
  have hcN (p : ℝ × ℝ) (hp : p ∈ Q0 ∩ centerLine) :
      dN.radius p = 0 ∧ partialV Q0 dN.radius p = 1/2 ∧ dN.lapse p = 1 ∧ dN.scalar p = a p.1 := by
    have h := dN.centre p ⟨hCoverN hp.1,hp.2⟩
    rw [Model2.partialV_subset hCoverN hQ0 hp.1
      (dN.solution.2.2.2.1.differentiableOn (by norm_num) _ (hCoverN hp.1))]
    exact h
  have hcH (p : ℝ × ℝ) (hp : p ∈ Q0 ∩ centerLine) :
      rH p = 0 ∧ partialV Q0 rH p = 1/2 ∧ ΩH p = 1 ∧ φH p = a p.1 := by
    rcases p with ⟨u,z⟩
    have heq : u = z := hp.2
    subst z
    have hSub : Q0 ⊆ kM uIn t (H V₀) := fun _ h =>
      ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans hT0⟩
    have hDer := Model2.partialV_subset hSub hQ0 hp.1
      (hsH.2.2.2.1.differentiableOn (by norm_num) _ (hSub hp.1))
    obtain ⟨hr,hΩ,hv,hφ,_⟩ := hCentH u ⟨hp.1.1,hp.1.2.1⟩
    exact ⟨hr,hDer.trans hv,hΩ,hφ⟩
  have hHNeg := (bnc01_common_compact_charts hn1 hStar.2 (hL0.trans hV₀.1)).1
  change IsIncrDiffeoOn 4 H FNeg (Icc L V₀) (Icc (H L) (H V₀)) at hHNeg
  rw [hCt] at hHNeg
  have hJold := (bnc01_common_compact_charts hn1 hStar.2 ((b0Vchart_neg (n := n) hu.2).trans hV₀.1)).1
  change IsIncrDiffeoOn 4 H FH Jold (Icc (H (b0VGamma n uIn)) (H V₀)) at hJold
  have hSubL : Icc L V₀ ⊆ Jold :=
    Icc_subset_Icc ((b0Vchart_le_iff hn1 hu.2 ht).2 hut.le) le_rfl
  have hDataSame (ξ : ℝ) (hξ : ξ ∈ Icc t (H 0)) :
      dN.radius (t,ξ) = rH (t,ξ) ∧ dN.scalar (t,ξ) = φH (t,ξ) := by
    have hξ' : ξ ∈ Icc t (H V₀) := ⟨hξ.1,hξ.2.trans hT0⟩
    let x := FNeg ξ
    have hx : x ∈ Icc L V₀ := hHNeg.mapsTo_inv hξ'
    have hHx : H x = ξ := hHNeg.rightInvOn hξ'
    have hFH : FH ξ = x := by
      have h := hJold.leftInvOn (hSubL hx)
      rwa [hHx] at h
    have hpt : (t,ξ) ∈ dataM uIn t (H V₀) := Or.inr ⟨rfl,hξ'.1,hξ'.2⟩
    have hNRadius := dN.data.2.1 hpt
    have hNScalar := dN.data.2.2 hpt
    change dN.radius (t,ξ) = (mixedDatum t a
      (fun y => (Rₙ (FNeg y),Real.log (derivWithin FNeg (Icc t (H V₀)) y*Gₙ (FNeg y)),Pₙ (FNeg y))) (t,ξ)).1 at hNRadius
    change dN.scalar (t,ξ) = (mixedDatum t a
      (fun y => (Rₙ (FNeg y),Real.log (derivWithin FNeg (Icc t (H V₀)) y*Gₙ (FNeg y)),Pₙ (FNeg y))) (t,ξ)).2.2 at hNScalar
    have hTV := hTraceV x hx
    refine ⟨?_,?_⟩
    · change dN.radius (t,ξ) = d.radius (t,Γ (FH ξ))
      rw [hFH]
      have hRx : dN.radius (t,ξ) = Rₙ x := by simpa only [mixedDatum,ite_true] using hNRadius
      exact (hRx.trans (hRPₙ x hx).1).trans hTV.1.symm
    · change dN.scalar (t,ξ) = d.scalar (t,Γ (FH ξ))
      rw [hFH]
      have hPx : dN.scalar (t,ξ) = Pₙ x := by simpa only [mixedDatum,ite_true] using hNScalar
      exact (hPx.trans (hRPₙ x hx).2).trans hTV.2.2.symm
  obtain ⟨_,hAgree,_⟩ := bnasm_covered_cone_uniqueness hΛ hut hH0 hSol0 hnSol hR0
    (fun p hp h => dN.positive p (hCoverN hp) h) hcH hcN
    (fun x hx => hm₁.trans_le (hPos0 (t,x) ⟨hut.le,le_rfl,hx.1,hx.2⟩)) hDataSame
  have hChart0 := (bndO1_source_chart hn1 hut hStar'.1.le hStar.2 (le_refl (0 : ℝ))).2
  have hSameOld : EqOn (paperChartField H rH) (paperChartField H dN.radius) D0 :=
    fun p hp => hAgree ((hChart0.mem_image hp).1)
  have hNegativeRow (x : ℝ) (hx : x ∈ Icc (b0VGamma n uIn) 0) :
      cNeg ≤ partialV D0 (paperChartField H rH) (uIn,x) := by
    have hp : (uIn,x) ∈ D0 := ⟨le_rfl,hut.le,hx.1,hx.2⟩
    unfold partialV
    rw [fderivWithin_congr hSameOld (hSameOld hp)]
    exact hNegV x hx
  let vn := b0Vchart n (vCurveEps c Λ eps t)
  let S := Icc vn V₀
  let γ := fun x => Ω₀ (t,x)/derivWithin (fun y => r₀ (t,y)) S x
  let W := fun x => ∫ z in (0 : ℝ)..x, (2*|t|^(c^2)/γ z)^(eps*(2-eps))
  have hJκ : ∀ x ∈ Icc 0 V₀, κ₁ ≤ derivWithin W (Icc 0 V₀) x :=
    hLower eps heJ hFull
  have hWsub : Icc (0 : ℝ) V₀ ⊆ S := Icc_subset_Icc hVneg.le le_rfl
  have hW : IsIncrDiffeoOn 4 W (Function.invFunOn W (Icc 0 V₀))
      (Icc 0 V₀) (Icc (W 0) (W V₀)) :=
    (bnc01_compact_diffeomorphism hV₀.1 (hFull.contDiffOn.mono hWsub)
      (fun x hx => hκ₁.trans_le (hJκ x hx))).1
  have hZero : W 0 = 0 := hW0
  have hEsol : IsDoubleNullSolution 3 Λ (kR uIn t (W 0) (W V₀)) Ωe re φe := by
    rw [hZero]
    exact hsE
  have hEbound (w : ℝ) (hw : w ∈ Icc (W 0) (W V₀)) :
      cNative ≤ partialV (kR uIn t (W 0) (W V₀)) re (uIn,w) := by
    rw [hZero] at hw ⊢
    exact hExtLower (uIn,w) ⟨⟨le_rfl,hut.le⟩,hw⟩
  have hER (x : ℝ) (hx : x ∈ Icc 0 V₀) : re (uIn,W x) = rH (uIn,H x) := by
    have hOld : x ∈ Jold := ⟨(b0Vchart_neg hu.2).le.trans hx.1,hx.2⟩
    have hf := hJold.leftInvOn hOld
    change re (uIn,W x) = d.radius (uIn,Γ (FH (H x)))
    rw [hf]
    exact hExtMatch x hx
  have hBoth' := hBoth hut hStar'.1.le hStar.2 hV₀.1 hsH hNegativeRow hW hEsol hER hJκ hEbound
  refine ⟨vStar,hStar',K,O,G,XL,d,hMax,hDom,hMixed,Γ,hΓK,hO0,hGneg,hORay,?_⟩
  dsimp only
  intro B' hB
  let D := kM uIn t (H B')
  let P := bndRetainedOldV n uIn t B'
  have hMonoH := hMono.monotone hB.2
  have hDsub : D ⊆ kM uIn t (H V₀) :=
    fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hMonoH⟩
  have hD : UniqueDiffOn ℝ D :=
    gtContU_uniqueDiff_kM hut (hH0.trans_le (hMono.monotone hB.1))
  have hPsub : P ⊆ bndRetainedOldV n uIn t V₀ :=
    fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hB.2⟩
  obtain ⟨hDsol,hDv,hRpos⟩ := hRet B' hB
  have hP : UniqueDiffOn ℝ P :=
    (bndO1_source_representation hn1 hut hStar'.1.le hStar.2 hB.1 hDsol
      (fun p hp => hm₁.trans_le (hDv p hp))).1.2.1
  let rV := paperChartField Γ d.radius
  have hRv : EqOn rV (paperChartField H rH) (bndRetainedOldV n uIn t V₀) := by
    intro p hp
    have hx := ((bndO1_source_chart hn1 hut hStar'.1.le hStar.2 hV₀.1.le).2.sub hp).2
    change d.radius (p.1,Γ p.2) = d.radius (p.1,Γ (FH (H p.2)))
    rw [hJold.leftInvOn hx]
  refine ⟨hDsol,Model2.isDoubleNullSolution_mono hsV hPsub hP,
    fun x hx => hTraceV x (Icc_subset_Icc_right hB.2 hx),?_,
    fun p hp => hm₁.trans_le (hDv p hp),hRpos,(hBoth' B' hB).2,?_,?_⟩
  · intro u hu
    have hp : (u,u) ∈ D :=
      ⟨hu.1,hu.2,le_rfl,hu.2.trans (hH0.le.trans (hMono.monotone hB.1))⟩
    have hrDiff := hsH.2.2.2.1.differentiableOn (by norm_num) _ (hDsub hp)
    have hU := Model2.partialU_subset hDsub hD hp hrDiff
    have hV := Model2.partialV_subset hDsub hD hp hrDiff
    obtain ⟨hr,hΩ,hHalf,hφ,hM⟩ := hCentH u hu
    refine ⟨hr,hΩ,hV.trans hHalf,?_,?_⟩
    · change hawkingMass Λ D ΩH rH (u,u) = 0
      unfold hawkingMass
      rw [hU,hV]
      exact hM
    · rw [hφ]
      simp only [phiCenterLog,cEps]
      ring
  · intro x hx
    have hp : (uIn,x) ∈ P := ⟨le_rfl,hut.le,hx.1,hx.2⟩
    change c₀ ≤ partialV P rV (uIn,x)
    unfold partialV
    rw [fderivWithin_congr (hRv.mono hPsub) (hRv (hPsub hp))]
    exact (hBoth' B' hB).1 x hx
  · have hCut : B' ∈ S := ⟨hVneg.le.trans hB.1,hB.2⟩
    have hLeft : vn ∈ S := ⟨le_rfl,hVneg.le.trans hV₀.1.le⟩
    have hRight : V₀ ∈ S := ⟨hLeft.2,le_rfl⟩
    have hWlt : W vn < W B' :=
      hFull.strictMonoOn hLeft hCut (hVneg.trans_le hB.1)
    have hWle : W B' ≤ W V₀ :=
      hFull.strictMonoOn.monotoneOn hCut hRight hB.2
    apply Model2.isDoubleNullSolution_mono hsW
    · exact Set.prod_mono (Subset.rfl) (Icc_subset_Icc_right hWle)
    · exact (uniqueDiffOn_Icc hut).prod (uniqueDiffOn_Icc hWlt)

end CriticalCollapse.BnChainB
