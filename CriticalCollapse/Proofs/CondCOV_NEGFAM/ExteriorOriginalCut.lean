module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.ExteriorEdge
import CriticalCollapse.Proofs.NonColl.SharedPhysicalCone

@[expose] public section
namespace CriticalCollapse.Cond

open Set Function B0 B0x287 B0ChainA B0ChainB BnChainA BnChainB DoubleNull Elem
  FrontierBP GammaCe Geom LocRi191 NCData NonColl P66ExtA Remainder Rrx294

set_option autoImplicit false

/-- The standing exterior size theorem and the two zero-edge differences
give paired scalar jets through order two on the original physical cut. -/
theorem COV_NEGFAM_exterior_original_cut (h₆ : Skel.COV_V6) {n : ℕ} (hn : 4 ≤ n)
    {Λ η : ℝ} (hΛ : Λ < 0)
    (hη : η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4))) (CE CI : ℝ) :
    let κ := kappaLN n (b0c n) Λ
    let q := b0c n^2
    ∃ U > (0:ℝ), ∃ W > (0:ℝ), ∀ u ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 W,
    ∀ Ω r φ : ℝ × ℝ → ℝ, IsB0Background n Λ κ CE CI u V₀ Ω r φ →
    ∃ δ > (0:ℝ), ∃ B > (0:ℝ), ∃ M > (0:ℝ), ∀ ε ∈ Ioo 0 δ,
    let t := uEps ε
    let L := b0VGamma n t
    let I := Icc L V₀
    let T := bnTildeV n u V₀ Ω r ε
    let Z := invFunOn T (Icc 0 V₀)
    let a₀ := phiCenterLog (cEps (b0c n) ε)
    ∃ K J : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    ∃ d : BackwardDevelopment 3 Λ (kM u t (K V₀)) (dataM u t (K V₀)) centerLine a₀
      (fun p => Real.exp (Gcc258.mixedDatum t a₀ XL p).2.1)
      (fun p => (Gcc258.mixedDatum t a₀ XL p).1) (fun p => (Gcc258.mixedDatum t a₀ XL p).2.2),
    u < t ∧ d.domain = kM u t (K V₀) ∧
    IsIncrDiffeoOn 4 K (invFunOn K I) I (Icc t (K V₀)) ∧
    EqOn K (inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    (∀ v, HasDerivAt K (J v) v ∧ 0 < J v) ∧
    (∀ v ∈ I, d.radius (t,K v) = r (t,v) ∧ d.scalar (t,K v) = (1-ε)*φ (t,v)) ∧
    ∀ s ∈ Ioc (0:ℝ) V₀, s ≤ T V₀ →
    let H := K ∘ Z
    let R := outgoingChartField H d.radius
    let G := outgoingChartField H d.scalar
    let f := coneDatum u 0 s R G
    let Jε := Icc (R (u,0)) (R (u,s))
    let Jb := Icc 0 (r (u,V₀))
    ∀ w ∈ Icc 0 s, |R (u,w)-r (u,w)| ≤ B*ε*|u|^(q+2-2*η) ∧
      ∀ j ∈ Icc (1:ℕ) 2, |iteratedDerivWithin j f Jε (R (u,w)) -
        (1-ε)*iteratedDerivWithin j (initialScalar n u V₀ r φ) Jb (r (u,w))| ≤ M*ε := by
  intro κ q
  let C₀ := max 1 CE
  have hC₀ : 0 < C₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hκ : 0 < κ := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hΛ' := abs_pos.mpr hΛ.ne
    dsimp only [κ,kappaLN]
    positivity
  obtain ⟨UE,hUE,VE,hVE,CD,hCD,edge⟩ := COV_NEGFAM_exterior_edge h₆ hn hΛ hη CE CI
  obtain ⟨UN,C,CH,CP,hUN,_,hC,_,_,nat⟩ :=
    exteriorRegionEpsilonProposition_bootstrap_definition62_with_pointwise_rows n hn (C_I := CI)
      hΛ hη.1 (hη.2.trans (min_le_left _ _)) hC₀
  let C₁ := max C₀ C
  let k := min (κ/4) C⁻¹
  have hk : 0 < k := lt_min (by positivity) (inv_pos.mpr hC)
  obtain ⟨US,hUS,S,hS,size⟩ := exteriorComparison_sizeFromPrintedRows (q := q) (sq_nonneg _)
    (hC₀.trans_le (le_max_left _ _) : 0 < C₁) hk
  let A := max 4 (max C₀ CI)
  obtain ⟨UC,hUC,δC,hδC,B,hB,cmp⟩ := bn05e_exteriorIncoming_ofZeroEdge n hn hΛ hη.1
    (hη.2.trans (min_le_right _ _)) (show 4 ≤ A from le_max_left _ _) hCD hS
  obtain ⟨UG,hUG,_,gap⟩ := b0_source_cutoff n Λ hΛ
  let U := min UE (min UN (min US (min UC UG)))
  let Vstar := min 1 (128*(max (max (max (max C₀ (C₀*(κ/2))) 1) (4/κ)) 1)^2)⁻¹
  have hmin : 0 < Vstar := lt_min one_pos (by positivity)
  refine ⟨U,lt_min hUE (lt_min hUN (lt_min hUS.1 (lt_min hUC.1 hUG))),
    min VE Vstar,lt_min hVE hmin,?_⟩
  intro u hu V₀ hV Ω r φ bg
  have ux : |u| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have us := ux.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left US _)))
  have uCG := ux.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right US _)))
  have vstar := hV.2.trans (min_le_right _ _)
  have big := NegativeCut.enlarge_exterior (le_max_right 1 CE) bg
  obtain ⟨δN,hδN,member⟩ := nat u V₀ Ω r φ hu.2
    (ux.trans ((min_le_right _ _).trans (min_le_left UN _))) hV.1 vstar ⟨⟨big.1.1,big.1.2.2⟩,big.2⟩
  obtain ⟨δE,hδE,hEdge⟩ := edge u ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
    V₀ ⟨hV.1,hV.2.trans (min_le_left _ _)⟩ Ω r φ bg
  let M := max ((S+S*S^2)*B*|u|^(-1-η)) ((S^2+4*S*S^3+3*S^2*S^4)*B*|u|^(-2-η))
  have hM : 0 < M := lt_of_lt_of_le (mul_pos (mul_pos (by positivity) hB)
    (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)) (le_max_left _ _)
  refine ⟨min δN (min δE δC),lt_min hδN (lt_min hδE hδC.1),B,hB,M,hM,?_⟩
  intro ε he t L I T Z a₀
  have ht : t < 0 := uEps_neg he.1
  let P := b0P n u V₀
  let D := regionExt u V₀
  let vS := epsilonVSeam n (b0c n) Λ ε
  let F := tildeV ε q |t| (fun v => Ω (t,v)/partialV P r (t,v))
  let ZF := invFunOn F (Icc vS V₀)
  let Dp := exteriorRectangle u t (F V₀)
  obtain ⟨K,J,O,G,XL,d,hMax,hJ,hInner,hK,hTr,hg,_,_,hO,_,hut,_,hvS,_,hFV,hF,_,_,hDom,_,actual⟩ :=
    member ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have tr := fun v hv => And.intro (hTr v hv).1 (hTr v hv).2.2
  obtain ⟨_,out,_,solE,_,printed⟩ := actual _ _ _ d hMax tr
  let H := K ∘ ZF
  let R := outgoingChartField H d.radius
  let Gp := outgoingChartField H d.scalar
  let Op := outgoingChartLapse (Icc 0 (F V₀)) H d.lapse
  change IsDoubleNullSolution 3 Λ Dp Op R Gp at solE
  have hterm := COV_NEGFAM_native_terminal hn hΛ hV.1 he.1 hut bg.1 bg.2.2.1 d hJ hK hTr hg hO
  have hDP : D ⊆ P := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hD := CovRootA.uniqueDiffOn_regionExt (uIn := u) hV.1
  have solD := Model2.isDoubleNullSolution_mono bg.1.1 hDP hD
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have z0 : ZF 0 = 0 := by
    have hi : ZF (F 0) = 0 := hF.leftInvOn ⟨hvS.le,hV.1.le⟩
    rwa [hF0] at hi
  have hFT : EqOn F T (Icc 0 V₀) := by
    intro v hv
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hv.1]
    intro y hy
    have hp : (t,y) ∈ D := ⟨hut.le,ht,hy.1,hy.2.trans hv.2⟩
    have hder := Model2.partialV_subset hDP hD hp
      (bg.1.1.2.2.2.1.differentiableOn (by norm_num) _ (hDP hp))
    change (2*|t|^q/(Ω (t,y)/partialV P r (t,y)))^(ε*(2-ε)) =
      (2*|t|^q/(Ω (t,y)/partialV D r (t,y)))^(ε*(2-ε))
    rw [hder]
  have endF := hFT (right_mem_Icc.mpr hV.1.le)
  have hFinv := exteriorPositiveChart_of_full_chart hvS.le hV.1 hF hF0 rfl
  have hZi : EqOn ZF Z (Icc 0 (F V₀)) := by
    intro w hw
    have hmem : ZF w ∈ Icc 0 V₀ := hFinv.1.mapsTo_inv hw
    have hfw : F (ZF w) = w := hFinv.1.rightInvOn hw
    have hmF : StrictMonoOn F (Icc 0 V₀) := hFinv.1.strictMonoOn
    have hi : Z (T (ZF w)) = ZF w := (hmF.congr hFT).injOn.leftInvOn_invFunOn hmem
    rw [← hFT hmem,hfw] at hi
    exact hi.symm
  refine ⟨K,J,XL,d,hut,hDom,hK,hInner,hJ,tr,?_⟩
  intro s hs hsT KZ R' G' f Jε Jb
  let Q := exteriorRectangle u t s
  have hsW : s ≤ F V₀ := endF.symm ▸ hsT
  have hQD : Q ⊆ D := fun _ hp => ⟨hp.1.1,hp.1.2.trans_lt ht,hp.2.1,hp.2.2.trans hs.2⟩
  have hQP := hQD.trans hDP
  have hQp : Q ⊆ Dp := Set.prod_mono Subset.rfl (Icc_subset_Icc_right hsW)
  have hQ := (uniqueDiffOn_Icc hut).prod (uniqueDiffOn_Icc hs.1)
  have hSolQ := Model2.isDoubleNullSolution_mono solE hQp hQ
  have Ed := hEdge ε ⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    d hMax hK hJ hInner (fun v hv => ⟨(tr v hv).1,(tr v hv).2,hterm v hv⟩)
    (W := s) (O := Op) (R := R) (G := Gp)
  have hEdges := Ed hs.1 hs.2 hSolQ (fun v _ => by change d.radius (v,K (ZF 0)) = _ ∧ d.scalar (v,K (ZF 0)) = _; simp only [z0,and_self])
  have bgRows := big.2.2.2.2.2.2.2.2
  have grow {C' x y : ℝ} (h : x ≤ C'*y) (h' : C' ≤ C₁) (hy : 0 ≤ y) :=
    h.trans (mul_le_mul_of_nonneg_right h' hy)
  have szB := size hut ht us hs.1 hQD solD (by
    intro p hp
    obtain ⟨_,_,_,du,dv,_,rad,ru,_,jets,_,_,_,lapse,_,logv,_⟩ := bgRows p hp
    have der := (bg.2.2.1 p hp).1
    refine ⟨grow rad (le_max_left _ _) (by positivity),grow ru (le_max_left _ _) (by positivity),
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans der,
      fun i hi => grow (jets i (by omega)) (le_max_left _ _) (by positivity),
      grow lapse (le_max_left _ _) (by positivity),?_,
      fun j hj => grow (dv j hj.1 (hj.2.trans (by decide))) (le_max_left _ _) (by positivity),?_⟩
    · exact grow (by simpa [q,D] using logv 1 le_rfl (by omega)) (le_max_left _ _) (by positivity)
    · exact grow (by simpa only [Real.rpow_neg_one] using du) (le_max_left _ _) (by positivity))
  have szE := size hut ht us hs.1 hQp solE (by
    intro p hp
    obtain ⟨rad,ru,der,_,jets,_,lapse,logv,phiv,du⟩ := printed p hp
    refine ⟨grow rad (le_max_right _ _) (by positivity),grow ru (le_max_right _ _) (by positivity),
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans der,
      fun i hi => grow (jets i (by omega)) (le_max_right _ _) (by positivity),
      grow lapse (le_max_right _ _) (by positivity),?_,
      fun j hj => grow (phiv j ⟨hj.1,hj.2.trans (by decide)⟩) (le_max_right _ _) (by positivity),?_⟩
    · exact grow (by simpa [q,Dp,Op] using logv 1 ⟨le_rfl,by omega⟩) (le_max_right _ _) (by positivity)
    · exact grow (by simpa only [Real.rpow_neg_one] using du) (le_max_right _ _) (by positivity))
  have hL : L < 0 := b0Vchart_neg ht
  have hNeg : Icc u t ×ˢ Icc L 0 ⊆ P := fun p hp =>
    ⟨hp.1.1,hp.1.2.trans_lt ht,((b0Vchart_le_iff (by omega : 1 ≤ n) (hp.1.2.trans_lt ht) ht).2 hp.1.2).trans hp.2.1,hp.2.2.trans hV.1.le⟩
  have lead := exterior_boot_background_incoming_scalar n hn hΛ hV.1 le_rfl hut ht hL
    (gap u (uCG.trans (min_le_right _ _))) bg.1.1 hNeg (A := CI) (fun p hp => by
      obtain ⟨_,_,_,_,_,_,_,_,hh,_⟩ := bg.2.2.2.2.2.2.2.1.1 p hp
      exact hh)
  have hsD : s ≤ 1 := hs.2.trans (vstar.trans (min_le_left _ _))
  have hLine (v : ℝ) (hv : v ∈ Icc (b0VGamma n u) V₀) : (u,v) ∈ P := ⟨le_rfl,hu.2,hv⟩
  have hGauge := b0GaugeFf_fromSolution_of_inputs hn hΛ hu.2 bg.1 bg.2.2.1 hV.1
  have corner := out 0 (show (0:ℝ) ∈ Icc 0 (F V₀) from ⟨le_rfl,hFV.le⟩)
  change (R (t,0),Real.log (Op (t,0)),Gp (t,0)) =
    (r (t,ZF 0),-ε*q*(2-ε)*Real.log |t|+Real.log (Ω (t,ZF 0)),(1-ε)*φ (t,ZF 0)) at corner
  rw [z0] at corner
  have paired := cmp hut (uCG.trans (min_le_left _ _)) ⟨hs.1,hsD⟩
    ⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ hs.2 le_rfl
    (b0Vchart_neg (n := n) hu.2).le hQP hQp bg.1.1 solE hLine
    (fun v hv => ⟨⟨le_rfl,hut.le⟩,hv.1,hv.2.trans hsW⟩)
    (fun v hv => by have hh := hGauge.2.1 v hv; linarith only [hh.1,hh.2])
    (fun v hv => (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)).trans_le
      (printed (u,v) ⟨⟨le_rfl,hut.le⟩,hv.1,hv.2.trans hsW⟩).2.2.1)
    (by rintro _ _ _ (h|h) p hp <;> cases h; exact szB p hp; exact szE p hp)
    (by
      intro v hv
      have hp : (v,0) ∈ Q := ⟨hv,le_rfl,hs.1.le⟩
      have bgU {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D) :=
        Model2.partialU_subset hQD hQ hp (hf _ (hQD hp))
      have hnp : (v,0) ∈ Icc u t ×ˢ Icc L 0 := ⟨hv,hL.le,le_rfl⟩
      have hh := lead v hv
      rw [Model2.partialU_subset hNeg ((uniqueDiffOn_Icc hut).prod (uniqueDiffOn_Icc hL))
        hnp (bg.1.1.2.2.2.2.1.differentiableOn (by norm_num) _ (hNeg hnp))] at hh
      rw [bgU (solD.2.2.2.1.differentiableOn (by norm_num)),Model2.partialU_subset hQP hQ hp
        (bg.1.1.2.2.2.2.1.differentiableOn (by norm_num) _ (hQP hp))]
      obtain ⟨_,_,_,_,_,_,hr,hu',_⟩ := bgRows (v,0) (hQD hp)
      have hCA : C₀ ≤ A := (le_max_left C₀ CI).trans (le_max_right 4 _)
      have hIA : CI ≤ A := (le_max_right C₀ CI).trans (le_max_right 4 _)
      exact ⟨hr.trans (mul_le_mul_of_nonneg_right hCA (by positivity)),
        hu'.trans (mul_le_mul_of_nonneg_right hCA (by positivity)),
        hh.trans (mul_le_mul_of_nonneg_right hIA (by positivity))⟩)
    (congrArg Prod.fst corner) (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) corner) hEdges
  have eqR (w : ℝ) (hw : w ∈ Icc 0 s) : R (u,w) = R' (u,w) := by
    change d.radius (u,K (ZF w)) = d.radius (u,K (Z w))
    rw [hZi ⟨hw.1,hw.2.trans hsW⟩]
  have eqG (w : ℝ) (hw : w ∈ Icc 0 s) : Gp (u,w) = G' (u,w) := by
    change d.scalar (u,K (ZF w)) = d.scalar (u,K (Z w))
    rw [hZi ⟨hw.1,hw.2.trans hsW⟩]
  have hmono := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hGauge.1.continuousOn
    (fun v hv => (hGauge.2.1 v hv).2)
  have hmB : StrictMonoOn (fun v => r (u,v)) (Icc (b0VGamma n u) V₀) := by
    intro v hv w hw hvw
    have hg := hmono hv hw hvw
    change 2*r (u,v) < 2*r (u,w) at hg
    linarith
  have hzero := (bg.1.2.2 u ⟨le_rfl,hu.2⟩).1
  have hcont := bg.1.1.2.2.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hLine
  have imageB := hcont.image_Icc_of_monotoneOn ((b0Vchart_neg (n := n) hu.2).trans hV.1).le hmB.monotoneOn
  change (fun v => r (u,v)) '' Icc (b0VGamma n u) V₀ = Icc (r (u,b0VGamma n u)) (r (u,V₀)) at imageB
  rw [hzero] at imageB
  change (fun v => r (u,v)) '' Icc (b0VGamma n u) V₀ = Jb at imageB
  have bijB : BijOn (fun v => r (u,v)) (Icc (b0VGamma n u) V₀) Jb :=
    imageB ▸ ⟨mapsTo_image _ _,hmB.injOn,surjOn_image _ _⟩
  have bEq := bn11_radialDatum_eqOn_of_nestedCones (φ := fun v => φ (u,v)) le_rfl bijB hmB
  have hleft := eqR 0 (left_mem_Icc.mpr hs.1.le)
  have hright := eqR s (right_mem_Icc.mpr hs.1.le)
  have hMaps (w : ℝ) (hw : w ∈ Icc 0 s) : (u,w) ∈ Dp := ⟨⟨le_rfl,hut.le⟩,hw.1,hw.2.trans hsW⟩
  obtain ⟨hmE,hbijE,_,_⟩ := incomingConeBondiJetIdentities hs.1 solE.2.1 hMaps
    (solE.2.2.2.1.of_le (by norm_num)) (solE.2.2.2.2.1.of_le (by norm_num))
    (fun v hv => (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)).trans_le
      (printed (u,v) (hMaps v hv)).2.2.1)
  have hm' := hmE.congr eqR
  have eEq : EqOn (coneDatum u 0 s R Gp) f Jε := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hbijE.surjOn (show z ∈ Icc (R (u,0)) (R (u,s)) by rwa [hleft,hright])
    change Gp (u,invFunOn (fun y => R (u,y)) (Icc 0 s) (R (u,w))) =
      G' (u,invFunOn (fun y => R' (u,y)) (Icc 0 s) (R (u,w)))
    rw [hmE.injOn.leftInvOn_invFunOn hw,eqR w hw,hm'.injOn.leftInvOn_invFunOn hw,eqG w hw]
  intro w hw
  have hbw := bijB.mapsTo (show w ∈ Icc (b0VGamma n u) V₀ from
    ⟨(b0Vchart_neg hu.2).le.trans hw.1,hw.2.trans hs.2⟩)
  have hem := hbijE.mapsTo hw
  change R (u,w) ∈ Icc (R (u,0)) (R (u,s)) at hem
  rw [hleft,hright] at hem
  obtain ⟨rad,jets⟩ := paired w hw
  refine ⟨(eqR w hw) ▸ rad,?_⟩
  intro j hj
  have hjets := jets j hj
  change |iteratedDerivWithin j (coneDatum u 0 s R Gp) (Icc (R (u,0)) (R (u,s))) (R (u,w)) - (1-ε)*iteratedDerivWithin j (coneDatum u (b0VGamma n u) V₀ r φ)
    (Icc (r (u,b0VGamma n u)) (r (u,V₀))) (r (u,w))| ≤ M*ε at hjets
  rw [hzero,hleft,hright] at hjets
  rw [← eqR w hw,← iteratedDerivWithin_congr eEq hem]
  simpa only [Jb,iteratedDerivWithin_congr (show EqOn (coneDatum u (b0VGamma n u) V₀ r φ)
    (initialScalar n u V₀ r φ) Jb from bEq) hbw] using hjets

end CriticalCollapse.Cond
