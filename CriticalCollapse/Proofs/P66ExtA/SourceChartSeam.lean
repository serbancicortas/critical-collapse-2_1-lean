module

public import CriticalCollapse.Proofs.P66ExtA.SourceDatum
public import CriticalCollapse.Proofs.P66ExtA.SourceInverse
public import CriticalCollapse.Proofs.P66ExtA.SourceSlices
public import CriticalCollapse.Proofs.BnChainA.LandedConeData

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set B0 B0x287 B0ChainB BnChainA Elem EpsChainA
open scoped ContDiff
set_option autoImplicit false

/-- Graph nodes P66-JAC and P66-TRANS (TeX L.2686, L.2779–2793):
on the full matched old-coordinate cone interval the source integral has
its C4 inverse, and the positive restriction of that inverse agrees to
order four with the inverse calculated using only the exterior domain. -/
theorem sourceChart_inverse_acrossZero
    {n : ℕ} {a V₀ ε L Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hV : 0 < V₀) (hL : L < 0)
    (hSol : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hMap : MapsTo (fun v => (uEps ε,v)) (Icc L V₀) (b0P n a V₀))
    (hSlope : ∀ v ∈ Icc L V₀, 0 < partialV (b0P n a V₀) r (uEps ε,v)) :
    let b := uEps ε
    let D := b0P n a V₀
    let E := regionExt a V₀
    let q := b0c n^2
    let g := fun v => (2*|b|^q/Gt36.bondiGamma D Ω r (b,v))^(ε*(2-ε))
    let F := fun v => ∫ t in (0 : ℝ)..v, g t
    let Fpos := fun v => ∫ t in (0 : ℝ)..v,
      (2*|b|^q/Gt36.bondiGamma E Ω r (b,t))^(ε*(2-ε))
    let J := Icc (F L) (F V₀)
    let P := Icc 0 (Fpos V₀)
    let inv := Function.invFunOn F (Icc L V₀)
    let ipos := Function.invFunOn Fpos (Icc 0 V₀)
    EqOn F Fpos (Icc 0 V₀) ∧
    F L < 0 ∧ 0 < F V₀ ∧
    ContDiffOn ℝ 4 F (Icc L V₀) ∧ ContDiffOn ℝ 4 inv J ∧
    (∀ v ∈ Icc L V₀, derivWithin F (Icc L V₀) v = g v) ∧
    MapsTo inv J (Icc L V₀) ∧ RightInvOn inv F J ∧
    inv 0 = 0 ∧ inv (F V₀) = V₀ ∧ EqOn inv ipos P ∧
    ∀ j ≤ 4, ∀ w ∈ P,
      iteratedDerivWithin j inv J w = iteratedDerivWithin j ipos P w := by
  dsimp only
  let b := uEps ε
  let D := b0P n a V₀
  let E := regionExt a V₀
  let q := b0c n^2
  let k := 2*|b|^q
  let γ := fun v => Gt36.bondiGamma D Ω r (b,v)
  let g := fun v => (k/γ v)^(ε*(2-ε))
  let F := fun v => ∫ t in (0 : ℝ)..v, g t
  let Fpos := fun v => ∫ t in (0 : ℝ)..v,
    (k/Gt36.bondiGamma E Ω r (b,t))^(ε*(2-ε))
  have hb := uEps_neg hε
  have hk : 0 < k := mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have hline : ContDiffOn ℝ 3 (fun v : ℝ => (b,v)) (Icc L V₀) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hγ : ContDiffOn ℝ 3 γ (Icc L V₀) :=
    (hSol.2.2.1.comp hline hMap).div
      ((DoubleNull.contDiffOn_partialV (n := 3) hSol.2.2.2.1 hSol.2.1).comp hline hMap)
      (fun v hv => (hSlope v hv).ne')
  have hγpos (v : ℝ) (hv : v ∈ Icc L V₀) : 0 < γ v :=
    div_pos (hSol.2.2.2.2.2.1 _ (hMap hv)) (hSlope v hv)
  have hg : ContDiffOn ℝ 3 g (Icc L V₀) :=
    (contDiffOn_const.div hγ (fun v hv => (hγpos v hv).ne')).rpow_const_of_ne
      (fun v hv => (div_pos hk (hγpos v hv)).ne')
  have hgpos (v : ℝ) (hv : v ∈ Icc L V₀) : 0 < g v :=
    Real.rpow_pos_of_pos (div_pos hk (hγpos v hv)) _
  have hE : E = Ico a 0 ×ˢ Icc 0 V₀ := by
    ext p
    simp only [E,regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
    tauto
  have hsub : E ⊆ D := by
    intro p hp
    exact ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hUE : UniqueDiffOn ℝ E := by
    rw [hE]
    exact (uniqueDiffOn_Ico a 0).prod (uniqueDiffOn_Icc hV)
  have hab : a ≤ b := (hMap (show (0 : ℝ) ∈ Icc L V₀ from ⟨hL.le,hV.le⟩)).1
  have hFF : EqOn F Fpos (Icc 0 V₀) := by
    intro v hv
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hv.1]
    intro t ht
    have hp : (b,t) ∈ E := ⟨hab,hb,ht.1,ht.2.trans hv.2⟩
    have hSlopeEq := Model2.partialV_subset hsub hUE hp
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hsub hp))
    change (k/(Ω (b,t)/partialV D r (b,t)))^(ε*(2-ε)) =
      (k/(Ω (b,t)/partialV E r (b,t)))^(ε*(2-ε))
    rw [hSlopeEq]
  obtain ⟨hF0,_,_,hF,hMapInv,_,hRight,hInv,hDeriv,_⟩ :=
    integralCoordinate_chart hL.le hV hg hgpos
  change F 0 = 0 at hF0
  have hMono : StrictMonoOn F (Icc L V₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc L V₀) hF.continuousOn
    intro v hv
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv),
      hDeriv v (interior_subset hv)]
    exact hgpos v (interior_subset hv)
  have hz : (0 : ℝ) ∈ Icc L V₀ := ⟨hL.le,hV.le⟩
  have hEnd : F V₀ = Fpos V₀ := hFF ⟨hV.le,le_rfl⟩
  obtain ⟨hi0,hiV,hEq,hJets⟩ := sourceIntegral_inverse_positive_restriction hL.le hV hg hgpos
  have hInvEq : EqOn (Function.invFunOn F (Icc 0 V₀))
      (Function.invFunOn Fpos (Icc 0 V₀)) (Icc 0 (F V₀)) := by
    obtain ⟨_,_,_,_,hMapPos,_,hRightPos,_,_,_⟩ :=
      integralCoordinate_chart (a := (0 : ℝ)) le_rfl hV
        (hg.mono (Icc_subset_Icc hL.le le_rfl))
        (fun v hv => hgpos v (Icc_subset_Icc hL.le le_rfl hv))
    intro w hw
    have hw' : w ∈ Icc (F 0) (F V₀) := by simpa only [hF0] using hw
    have hmp := hMapPos hw'
    have hkey : Fpos ((Function.invFunOn F (Icc 0 V₀)) w) = w :=
      (hFF hmp).symm.trans (hRightPos hw')
    have hleftPos := ((hMono.injOn.mono (Icc_subset_Icc hL.le le_rfl)).congr hFF).leftInvOn_invFunOn hmp
    exact (congrArg (Function.invFunOn Fpos (Icc 0 V₀)) hkey).symm.trans hleftPos |>.symm
  have hPos : 0 < F V₀ := by
    rw [← hF0]
    exact hMono hz ⟨hL.le.trans hV.le,le_rfl⟩ hV
  have hNeg : F L < 0 := by
    rw [← hF0]
    exact hMono ⟨le_rfl,hL.le.trans hV.le⟩ hz hL
  change EqOn F Fpos _ ∧ _
  refine ⟨hFF,hNeg,hPos,hF,hInv,hDeriv,hMapInv,hRight,hi0,hiV,?_,?_⟩
  · change EqOn (Function.invFunOn F (Icc L V₀)) (Function.invFunOn Fpos (Icc 0 V₀))
      (Icc 0 (Fpos V₀))
    rw [← hEnd]
    exact hEq.trans hInvEq
  · intro j hj w hw
    change w ∈ Icc 0 (Fpos V₀) at hw
    change iteratedDerivWithin j (Function.invFunOn F (Icc L V₀)) (Icc (F L) (F V₀)) w =
      iteratedDerivWithin j (Function.invFunOn Fpos (Icc 0 V₀)) (Icc 0 (Fpos V₀)) w
    rw [← hEnd] at hw ⊢
    exact (hJets j hj w hw).trans (iteratedDerivWithin_congr hInvEq hw)

/-- Graph nodes P66-TRANS and P66-CORNER (Definition 6.1 and TeX
L.2686–2692, L.2789–2793): the actual positive ODE lapse, radius and
scalar on the exterior-formula interval give the prescribed data in the
extended source chart. The exterior inverse calculated with the
background rectangle has the same positive restriction and jets. -/
theorem sourceChart_actualConeDatum
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ a V₀ : ℝ, a < 0 → |a| ≤ U → 0 < V₀ → V₀ ≤ 1 →
    ∀ (κ : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    (IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0, r (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u)=0 ∧
        φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n a V₀) r (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) →
    (∀ p ∈ regionExt a V₀,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt a V₀) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2)) →
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo 0 δ,
    let b := uEps ε
    let L := b0VC n Λ b
    let q := b0c n^2
    let D := b0P n a V₀
    let g := fun v => (2*|b|^q/Gt36.bondiGamma D Ω r (b,v))^(ε*(2-ε))
    let F := fun v => ∫ t in (0 : ℝ)..v, g t
    let W := bnTildeV n a V₀ Ω r ε V₀
    let J := Icc (F L) W
    let P := Icc 0 W
    let inv := Function.invFunOn F (Icc L V₀)
    let ipos := Function.invFunOn (bnTildeV n a V₀ Ω r ε) (Icc 0 V₀)
    a < b ∧ F L < 0 ∧ 0 < W ∧ F V₀ = W ∧
    ContDiffOn ℝ 4 F (Icc L V₀) ∧ ContDiffOn ℝ 4 inv J ∧
    (∀ v ∈ Icc L V₀, derivWithin F (Icc L V₀) v = g v ∧ 0 < g v) ∧
    MapsTo inv J (Icc L V₀) ∧ RightInvOn inv F J ∧
    inv 0 = 0 ∧ inv W = V₀ ∧ EqOn inv ipos P ∧
    (∀ j ≤ 4, ∀ w ∈ P,
      iteratedDerivWithin j inv J w = iteratedDerivWithin j ipos P w) ∧
    ∃ O OB R S : ℝ → ℝ,
      ContDiffOn ℝ ∞ O (Ico b 0) ∧ (∀ v ∈ Ico b 0, 0 < O v) ∧ O b = 1 ∧
      (∀ v ∈ Ico b 0, HasDerivWithinAt (fun t => Real.log (O t))
        (Eps290.interiorLapseCoefficient b ε (fun t => r (b,b0Vchart n t))
          (fun t => φ (b,b0Vchart n t)) v) (Ico b 0) v) ∧
      ContDiffOn ℝ 3 OB (Icc L V₀) ∧ (∀ v ∈ Icc L V₀, 0 < OB v) ∧
      OB L = 2*(n:ℝ)*|L|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n L) ∧
      (∀ v ∈ Icc L V₀, HasDerivWithinAt (fun t => Real.log (OB t))
        (Eps290.exteriorLapseCoefficient L V₀ ε (fun t => r (b,t))
          (fun t => φ (b,t)) v) (Icc L V₀) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Icc L V₀, 0 < other v) → other L = OB L →
        (∀ v ∈ Icc L V₀, HasDerivWithinAt (fun t => Real.log (other t))
          (Eps290.exteriorLapseCoefficient L V₀ ε (fun t => r (b,t))
            (fun t => φ (b,t)) v) (Icc L V₀) v) → EqOn other OB (Icc L V₀)) ∧
      (∀ w ∈ J, R (inv w) = r (b,inv w) ∧ S (inv w) = (1-ε)*φ (b,inv w) ∧
        OB (inv w)/derivWithin F (Icc L V₀) (inv w) = |b|^(-ε*q*(2-ε))*Ω (b,inv w)) := by
  obtain ⟨UG,hUG,_,geo⟩ := nonCollapsingData_canonicalCone n hn Λ hΛ
  obtain ⟨UD,hUD,data⟩ := bn02_coneData_of_solution n hn Λ hΛ
  refine ⟨min UG UD/2,by positivity,?_⟩
  intro a V₀ ha haU hV hV1 κ Ω r φ hSol hExt
  have hGa : a ∈ Ioo (-UG) (0 : ℝ) := by
    refine ⟨?_,ha⟩
    have h := min_le_left UG UD
    linarith only [haU,h,neg_abs_le a,hUG]
  have hDa : a ∈ Ioo (-UD) (0 : ℝ) := by
    refine ⟨?_,ha⟩
    have h := min_le_right UG UD
    linarith only [haU,h,neg_abs_le a,hUD]
  obtain ⟨eG,heG,hGeo⟩ := geo a hGa V₀ ⟨hV,hV1⟩
  obtain ⟨eD,heD,hData⟩ := data a hDa V₀ ⟨hV,hV1⟩
  refine ⟨min eG (min eD 1),⟨by positivity,
    (min_le_right _ _).trans (min_le_right _ _)⟩,?_⟩
  intro ε hε b L q D g F W J P inv ipos
  have hG : ε ∈ Ioo 0 eG := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hD : ε ∈ Ioo 0 eD := ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨hab,hb,_,_,_,_,hbL,hL,hStart,_⟩ := hGeo ε hG
  have hmap : MapsTo (fun v => (b,v)) (Icc L V₀) D :=
    fun v hv => ⟨hab.le,hb,hbL.le.trans hv.1,hv.2⟩
  obtain ⟨_,_,_,_,_,hTrace,_,_,_⟩ :=
    nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ ha hV hSol hExt
      ⟨hab.le,hb⟩ hL hStart
  have hSlope (v : ℝ) (hv : v ∈ Icc L V₀) : 0 < partialV D r (b,v) := by
    have hd := (B0.hasDerivWithinAt_vslice
      (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ (hmap hv)) hmap).derivWithin
        (uniqueDiffOn_Icc (hL.trans hV) v hv)
    rw [← hd]
    exact hTrace v hv
  obtain ⟨hEq,hNeg,hPos,hF,hInv,hDeriv,hMapInv,hRight,hZero,hEnd,hSeam,hJets⟩ :=
    sourceChart_inverse_acrossZero hε.1 hV hL hSol.1 hmap hSlope
  have hW : F V₀ = W := hEq ⟨hV.le,le_rfl⟩
  have hΩ (v : ℝ) (hv : v ∈ Icc L V₀) : 0 < Ω (b,v) :=
    hSol.1.2.2.2.2.2.1 _ (hmap hv)
  have hGP (v : ℝ) (hv : v ∈ Icc L V₀) : 0 < g v :=
    Real.rpow_pos_of_pos (div_pos
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _))
      (div_pos (hΩ v hv) (hSlope v hv))) _
  have hWpos : 0 < W := hW ▸ hPos
  change ContDiffOn ℝ 4 inv (Icc (F L) (F V₀)) at hInv
  change MapsTo inv (Icc (F L) (F V₀)) (Icc L V₀) at hMapInv
  change RightInvOn inv F (Icc (F L) (F V₀)) at hRight
  change inv (F V₀) = V₀ at hEnd
  rw [hW] at hInv hMapInv hRight hEnd
  refine ⟨hab,hNeg,hWpos,hW,hF,hInv,fun v hv => ⟨hDeriv v hv,hGP v hv⟩,
    hMapInv,hRight,hZero,hEnd,hSeam,?_,?_⟩
  · intro j hj w hw
    change iteratedDerivWithin j inv (Icc (F L) W) w = _
    rw [← hW]
    exact hJets j hj w hw
  obtain ⟨O,OB,R,S,_,_,hRaw,⟨_,hLog⟩,⟨_,_,hO0⟩,_,_,cO,pO,dO,_,cOB,pOB,OB0,dOB,uOB,_⟩ :=
    hData κ Ω r φ hSol hExt ε hD
  refine ⟨O,OB,R,S,cO,pO,hO0,dO,cOB,pOB,OB0,dOB,?_,?_⟩
  · intro other ho h0 hd
    exact uOB other ho (h0.trans OB0) hd
  · intro w hw
    have hv := hMapInv hw
    have hLraw : inv w ∈ Icc (b0VGamma n b) V₀ :=
      ⟨hbL.le.trans hv.1,hv.2⟩
    refine ⟨(hRaw _ hLraw).1,(hRaw _ hLraw).2,?_⟩
    rw [hDeriv _ hv]
    exact bn02_lapse_rescaling_algebra (hΩ _ hv) (pOB _ hv) (hSlope _ hv)
      (abs_pos.mpr hb.ne) (hLog _ hv)

end CriticalCollapse.P66ExtA
