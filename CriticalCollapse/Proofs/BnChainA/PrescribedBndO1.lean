module

public import CriticalCollapse.Proofs.BnChainA.PrescribedIntegralWhole
public import CriticalCollapse.Proofs.BnChainA.PrescribedRepresentations

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set B0 B0x287 BnChainB DoubleNull Elem Eps290 GammaCe Gcc258 Geom
  LocRi191 NCData P51x289 RrChainD Rrx294
open scoped ContDiff

/-- BND-O1 (BNC-D-BOUNDS L.292–331), after attaching the natural-width
exterior. The retained old, fixed common and integral coordinates
read the same maximal mixed fields and the same Definition 6.1 data. -/
theorem bndO1_prescribed_source {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0, ∃ Cext > 0,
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
    ∃ δ > 0,
    let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    let oldS := fun ε => Icc (vneg ε) V₀
    let γ := fun ε v => Ω₀ (Elem.uEps ε,v)/derivWithin (fun v => r₀ (Elem.uEps ε,v)) (oldS ε) v
    let F := fun ε v => ∫ t in (0 : ℝ)..v, (2*|Elem.uEps ε|^(c^2)/γ ε t)^(ε*(2-ε))
    let lo := fun ε => F ε (vneg ε)
    let W := fun ε => F ε V₀
    let V := fun ε => Function.invFunOn (F ε) (oldS ε)
    let dφ := fun ε w => (1-ε)*φ₀ (Elem.uEps ε,V ε w)
    let dω := fun ε w => -ε*c^2*(2-ε)*Real.log |Elem.uEps ε|+Real.log (Ω₀ (Elem.uEps ε,V ε w))
    let dr := fun ε w => r₀ (Elem.uEps ε,V ε w)
    ∀ eps ∈ Ioo 0 δ, ∀ vStar ∈ Ioo (uEps eps) 0,
    let t := uEps eps
    let Vneg := vneg eps
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c eps)
    let hi := W eps
    let H := bnc01CommonCoordinate n vStar
    let Aold := b0VGamma n uIn
    let Jold := Icc Aold V₀
    let JH := Icc uIn (H V₀)
    let FH := Function.invFunOn H Jold
    let DH := kM uIn t (H V₀)
    let DV := bndRetainedOldV n uIn t V₀
    ∃ K J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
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
    let Jw := Icc (lo eps) hi
    let χw := K ∘ V eps
    let Qw := kR uIn t (lo eps) hi
    IsDoubleNullSolution 3 Λ DV ΩV rV φV ∧
    IsDoubleNullSolution 3 Λ DH ΩH rH φH ∧
    IsDoubleNullSolution 3 Λ Qw (paperChartLapse Jw χw d.lapse)
      (paperChartField χw d.radius) (paperChartField χw d.scalar) ∧
    (∀ x ∈ Icc L V₀, rV (t,x) = r₀ (t,x) ∧ ΩV (t,x) = G x ∧
      φV (t,x) = (1-eps)*φ₀ (t,x)) ∧
    O t = 1 ∧
    (∀ x ∈ Ico L 0, G x = 2*(n:ℝ)*|x|^((2*n-1:ℕ):ℝ)*O (inverseOutgoingChart n x)) ∧
    (∀ x ∈ Ico t 0, HasDerivWithinAt (fun y => Real.log (O y))
      (interiorLapseCoefficient t eps (fun y => r₀ (t,b0Vchart n y))
        (fun y => φ₀ (t,b0Vchart n y)) x) (Ico t 0) x) ∧
    (∀ u ∈ Icc uIn t, rH (u,u) = 0 ∧ ΩH (u,u) = 1 ∧
      partialV DH rH (u,u) = 1/2 ∧ φH (u,u) = a u ∧
      hawkingMass Λ DH ΩH rH (u,u) = 0) ∧
    (∀ p ∈ DV, 0 < partialV DV rV p ∧
      hawkingMass Λ DV ΩV rV p = hawkingMass Λ Q d.lapse d.radius (p.1,Γ p.2)) ∧
    IsIncrDiffeoOn 4 (F eps) (V eps) (oldS eps) (Icc (lo eps) hi) ∧
    Vneg < 0 ∧ lo eps < 0 ∧ 0 < hi ∧ F eps 0 = 0 ∧
    (∃ Ωe re φe : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (kR uIn t 0 hi) Ωe re φe ∧
      (∀ x ∈ Icc 0 V₀, re (uIn,F eps x) = rV (uIn,x)) ∧
      (∀ p ∈ kR uIn t 0 hi, Cext⁻¹*|p.1|^(c^2+2) ≤ partialV (kR uIn t 0 hi) re p)) ∧
    ∃ c₁ > 0, ∀ B ∈ Icc 0 V₀,
      IsDoubleNullSolution 3 Λ (kM uIn t (H B)) ΩH rH φH ∧
      (∀ p ∈ kM uIn t (H B), c₁ ≤ partialV (kM uIn t (H B)) rH p) ∧
      ∀ p ∈ kM uIn t (H B), p ∉ centerLine → 0 < rH p := by
  obtain ⟨U,hU,Vstar,hVstar,Cext,hCext,hFamily⟩ :=
    bnasmB2_prescribed_integral hn hΛ heta heta1 A hA C_H hCH
  obtain ⟨US,hUS,eS,heS,_,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  refine ⟨min U US,lt_min hU hUS,Vstar,hVstar,Cext,hCext,?_⟩
  intro uIn hu V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hAdata B F₀ hΩlim hRlim hφlim
  obtain ⟨δ,hδ,hSol⟩ :=
    hFamily uIn ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩ V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt hAdata B F₀ hΩlim hRlim hφlim
  refine ⟨min δ eS,lt_min hδ heS,?_⟩
  intro vneg oldS γ F lo W V dφ dω dr eps he vStar hvStar t Vneg L a hi H Aold Jold JH FH DH DV
  obtain ⟨hut,hLV,hVneg,hlo,hhi,hhi1,hFull,K,J,O,G,XL,d,hMax,hJ,hK,hKChart,hData,
    hTrace,hNeg,hO,hOpos,hO0,hORay,hDom,hBound,c₁,hc₁,hRadius,Ωe,re,φe,hExtSol,hExtMatch,hExtSize⟩ := hSol eps ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  let X := K V₀
  let Q := kM uIn t X
  have hQ : d.domain = Q := hDom
  have hs : IsDoubleNullSolution 3 Λ Q d.lapse d.radius d.scalar := hQ ▸ d.solution
  have hSlope (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < partialV Q d.radius p := by
    rw [← hQ]
    exact hc₁.trans_le (hRadius p (hQ.symm ▸ hp)).1
  have hn1 : 1 ≤ n := by omega
  have ht := uEps_neg he.1
  have hb := b0vC_neg n hΛ ht
  let b := b0vC n Λ t
  have huS : |uIn| ≤ US := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans (min_le_right _ _)
  obtain ⟨htv,hvb,_,_,_⟩ := hSeam uIn hu.2 huS eps he.1
    (he.2.le.trans (min_le_right _ _)) hut
  have htb : t < b := htv.trans hvb
  obtain ⟨Γ,hΓK,hΓc,hR,hRH,hsV,hsH,hPosV,hPosH,hMassV⟩ :=
    bndO1_prescribed_representations hn1 hut htb hb hvStar.1.le hvStar.2 hV₀.1
      hKChart hK hs hSlope
  let χ := Γ ∘ FH
  let ΩH := paperChartLapse JH χ d.lapse
  let rH := paperChartField χ d.radius
  let φH := paperChartField χ d.scalar
  let I := Icc uIn t
  have hχc (u : ℝ) (hu' : u ∈ I) : χ u = u := by
    have hG := hΓc u hu'
    have hH : H (b0VGamma n u) = u := bnc01_common_centre hn1 hvStar.2 (hu'.2.trans hvStar.1.le)
    have hV : b0VGamma n u ∈ Jold :=
      ⟨(b0Vchart_le_iff hn1 hu.2 (hu'.2.trans_lt ht)).2 hu'.1,
        (b0Vchart_neg (hu'.2.trans_lt ht)).le.trans hV₀.1.le⟩
    have hFH : FH u = b0VGamma n u := by
      have hh := (bndO1_source_chart hn1 hut hvStar.1.le hvStar.2 hV₀.1.le).2.hg.leftInvOn hV
      change FH (H (b0VGamma n u)) = _ at hh
      rwa [hH] at hh
    exact (congrArg Γ hFH).trans hG
  have hMono := (bnc01_common_smooth hn1 hvStar.2).2.1
  have hH0 : t < H 0 := by
    have hCt : H (b0VGamma n t) = t := bnc01_common_centre hn1 hvStar.2 hvStar.1.le
    rw [← hCt]
    exact hMono (b0Vchart_neg ht)
  have hXH : t < H V₀ := hH0.trans_le (hMono.monotone hV₀.1.le)
  have hI : I ⊆ JH := Icc_subset_Icc le_rfl hXH.le
  have hDerχ (u : ℝ) (hu' : u ∈ I) : derivWithin χ JH u = 1 := by
    rw [← derivWithin_subset hI (uniqueDiffOn_Icc hut u hu')
      (hRH.hg.contDiffOn.differentiableOn (by norm_num) _ (hI hu')),
      derivWithin_congr hχc (hχc u hu')]
    exact derivWithin_id' _ _ (uniqueDiffOn_Icc hut u hu')
  have hC (u : ℝ) (hu' : u ∈ I) :
      rH (u,u) = 0 ∧ ΩH (u,u) = 1 ∧ partialV DH rH (u,u) = 1/2 ∧ φH (u,u) = a u := by
    have hp : (u,u) ∈ DH := ⟨hu'.1,hu'.2,le_rfl,hu'.2.trans hXH.le⟩
    have hImg := (hRH.mem_image hp).1
    change (u,χ u) ∈ Q at hImg
    rw [hχc u hu'] at hImg
    have hCenter := d.centre (u,u) ⟨hQ.symm ▸ hImg,rfl⟩
    have hCov := partials_r_of_reparam (k := 3) hRH (by norm_num) hsH.2.1
      (hsH.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl) hp
    have hInv := hRH.hg.derivWithin_inv_eq (by norm_num) (hRH.hg.mapsTo (hI hu'))
    let χi := H ∘ Function.invFunOn Γ Jold
    have hLeft : χi (χ u) = u := hRH.hg.leftInvOn (hI hu')
    change derivWithin χi (Icc uIn X) (χ u) = (derivWithin χ JH (χi (χ u)))⁻¹ at hInv
    rw [hLeft,hDerχ u hu',inv_one,hχc u hu'] at hInv
    rw [hQ] at hCenter
    have hCV := hCov.2
    change partialV Q d.radius (u,χ u) = derivWithin χi (Icc uIn X) (χ u) *
      partialV DH rH (u,u) at hCV
    rw [hχc u hu',hInv,one_mul] at hCV
    refine ⟨?_,?_,hCV.symm.trans hCenter.2.1,?_⟩
    · change d.radius (u,χ u) = 0
      rw [hχc u hu']
      exact hCenter.1
    · change d.lapse (u,χ u) * derivWithin χ JH u = 1
      rw [hχc u hu',hDerχ u hu',mul_one]
      exact hCenter.2.2.1
    · change d.scalar (u,χ u) = a u
      rw [hχc u hu']
      exact hCenter.2.2.2
  have hMassC := bndO1_centre_mass hut hXH.le hsH (fun p hp => by
    rcases p with ⟨u,y⟩
    have heq : u = y := hp.2
    subst y
    obtain ⟨hr,hΩ,hv,_⟩ := hC u ⟨hp.1.1,hp.1.2.1⟩
    exact ⟨hr,hv,hΩ⟩)
  have hQw : IsDoubleNullSolution 3 Λ (kR uIn t (lo eps) hi)
      (paperChartLapse (Icc (lo eps) hi) (K ∘ V eps) d.lapse)
      (paperChartField (K ∘ V eps) d.radius) (paperChartField (K ∘ V eps) d.scalar) := by
    have hVK : Vneg ∈ Icc L V₀ := ⟨hLV.le,hVneg.le.trans hV₀.1.le⟩
    have hVtop : V₀ ∈ Icc L V₀ := ⟨hVK.1.trans hVK.2,le_rfl⟩
    have hSubK := (bnasm_native_chart_restrict hKChart hVK hVtop (hVneg.trans hV₀.1)).1
    let χw := K ∘ V eps
    have hWchart : IsIncrDiffeoOn 4 χw (F eps ∘ Function.invFunOn K (Icc L V₀))
        (Icc (lo eps) hi) (Icc (K Vneg) X) :=
      bnc01_diffeomorphism_comp hFull.symm hSubK
    have hKL : K L = t :=
      (strip2G_wholeCone_seamChart hn1 htb le_rfl htb.le hb hK (fun x => (hJ x).1)).1
    have hLeft : t < K Vneg := by
      rw [← hKL]
      exact hKChart.strictMonoOn ⟨le_rfl,hVtop.1⟩ hVK hLV
    let QR := kR uIn t (K Vneg) X
    have hQR : QR ⊆ Q := fun _ hp =>
      ⟨hp.1.1,hp.1.2,hp.1.2.trans (hLeft.le.trans hp.2.1),hp.2.2⟩
    have hR' := Model2.isDoubleNullSolution_mono hs hQR
      ((uniqueDiffOn_Icc hut).prod (uniqueDiffOn_Icc (hKChart.strictMonoOn hVK hVtop
        (hVneg.trans hV₀.1))))
    have eDom : paperChartDomain I (Icc (lo eps) hi) χw QR = kR uIn t (lo eps) hi := by
      ext p
      exact ⟨fun hp => hp.1, fun hp => ⟨hp,⟨hp.1,hWchart.mapsTo hp.2⟩⟩⟩
    have hRP := (bn05_two_charts ordConnected_Icc
      (show I.Nontrivial from ⟨uIn,⟨le_rfl,hut.le⟩,t,⟨hut.le,le_rfl⟩,hut.ne⟩)
      hWchart (fun _ hp => hp) hR').2
    change IsDoubleNullSolution 3 Λ (paperChartDomain I (Icc (lo eps) hi) χw QR)
      (paperChartLapse (Icc (lo eps) hi) χw d.lapse)
      (paperChartField χw d.radius) (paperChartField χw d.scalar) at hRP
    rwa [eDom] at hRP
  have hTraceV (x : ℝ) (hx : x ∈ Icc L V₀) :
      paperChartField Γ d.radius (t,x) = r₀ (t,x) ∧
      paperChartLapse Jold Γ d.lapse (t,x) = G x ∧
      paperChartField Γ d.scalar (t,x) = (1-eps)*φ₀ (t,x) := by
    have hSub : Icc L V₀ ⊆ Jold :=
      Icc_subset_Icc ((b0Vchart_le_iff hn1 hu.2 ht).2 hut.le) le_rfl
    have hfd := hR.hg.contDiffOn.differentiableOn (by norm_num) _ (hSub hx)
    have hDer := derivWithin_subset hSub (uniqueDiffOn_Icc (hLV.trans (hVneg.trans hV₀.1)) x hx) hfd
    have hJx := (hJ x).1.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (hLV.trans (hVneg.trans hV₀.1)) x hx)
    rw [derivWithin_congr hΓK (hΓK hx),hJx] at hDer
    have hT := hTrace x hx
    simpa only [paperChartField,paperChartLapse,hΓK hx,← hDer] using hT
  have hW0 : F eps 0 = 0 := by
    change (∫ z in (0 : ℝ)..0, (2*|t|^(c^2)/γ eps z)^(eps*(2-eps))) = 0
    simp
  have hMatchExt (x : ℝ) (hx : x ∈ Icc 0 V₀) :
      re (uIn,F eps x) = paperChartField Γ d.radius (uIn,x) := by
    have hI' : x ∈ oldS eps := ⟨hVneg.le.trans hx.1,hx.2⟩
    have hI0 : (0 : ℝ) ∈ oldS eps := ⟨hVneg.le,hV₀.1.le⟩
    have hNonneg : F eps 0 ≤ F eps x := hFull.strictMonoOn.monotoneOn hI0 hI' hx.1
    rw [hW0] at hNonneg
    have hM := (hExtMatch (uIn,F eps x) ⟨⟨le_rfl,hut.le⟩,hNonneg,(hFull.mapsTo hI').2⟩).2.1
    change re (uIn,F eps x) = d.radius (uIn,K (V eps (F eps x))) at hM
    have hInv : V eps (F eps x) = x := hFull.leftInvOn hI'
    rw [hInv] at hM
    change re (uIn,F eps x) = d.radius (uIn,Γ x)
    rwa [hΓK ⟨hLV.le.trans hI'.1,hx.2⟩]
  refine ⟨K,J,O,G,XL,d,hMax,hQ,hData,Γ,hΓK,hsV,hsH,hQw,hTraceV,hO0,hNeg,hORay,?_,
    fun p hp => ⟨hPosV p hp,hMassV p hp⟩,hFull,hVneg,hlo,hhi,hW0,
    ⟨Ωe,re,φe,hExtSol,hMatchExt,fun p hp => (hExtSize p hp).2.1⟩,?_⟩
  · intro u hu'
    obtain ⟨hr,hΩ,hv,hφ⟩ := hC u hu'
    exact ⟨hr,hΩ,hv,hφ,(hMassC (u,u) ⟨⟨hu'.1,hu'.2,le_rfl,hu'.2.trans hXH.le⟩,rfl⟩).2⟩
  · have hpMin := contDiffOn_partialV (n := 0) (hsH.2.2.2.1.of_le (by norm_num)) hsH.2.1
    obtain ⟨p,hp,hMin⟩ := (isCompact_kM uIn t (H V₀)).exists_isMinOn
      ⟨(t,t),hut.le,le_rfl,le_rfl,hXH.le⟩ hpMin.continuousOn
    refine ⟨partialV DH rH p,hPosH p hp,?_⟩
    intro B' hB
    have hb' : t < H B' := hH0.trans_le (hMono.monotone hB.1)
    have hSub : kM uIn t (H B') ⊆ DH := fun _ h =>
      ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (hMono.monotone hB.2)⟩
    have hUD := gtContU_uniqueDiff_kM hut hb'
    refine ⟨Model2.isDoubleNullSolution_mono hsH hSub hUD,?_,?_⟩
    · intro q hq
      rw [Model2.partialV_subset hSub hUD hq (hsH.2.2.2.1.differentiableOn (by norm_num) _ (hSub hq))]
      exact hMin (hSub hq)
    · intro q hq hC'
      have hImg := (hRH.mem_image (hSub hq)).1
      change 0 < d.radius (q.1,χ q.2)
      apply d.positive _ (hQ.symm ▸ hImg)
      change q.1 ≠ χ q.2
      have hqu : q.1 ∈ I := ⟨hq.1,hq.2.1⟩
      have hqv : q.2 ∈ JH := ⟨hq.1.trans hq.2.2.1,(hSub hq).2.2.2⟩
      rw [← hχc q.1 hqu]
      exact (hRH.hg.strictMonoOn (hI hqu) hqv (lt_of_le_of_ne hq.2.2.1 hC')).ne

end CriticalCollapse.BnChainA
