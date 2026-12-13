module

public import CriticalCollapse.Proofs.BnChainA.PrescribedExteriorAssembly
public import CriticalCollapse.Proofs.BnChainA.PrescribedConeClosure
public import CriticalCollapse.Proofs.BnChainA.PrescribedIntegralOutgoing
public import CriticalCollapse.Proofs.BnChainA.PrescribedIntegralSeam
public import CriticalCollapse.Proofs.BnChainA.PrescribedIntegralAttachment

@[expose] public section

namespace CriticalCollapse.BnChainA

open Set B0 B0x287 BnChainB C3xCont212 DoubleNull Elem Eps290 GammaCe Gcc258 Geom
  LocRi191 NCData P51x289 RrChainC RrChainD Rrx294
open scoped ContDiff

/-- BNASM-B2 (BNASM-CLOSE L.44–61), applied to the prescribed entire
outgoing cone on an actual B0 exterior limit. Both fixed-epsilon lapse
bounds and the natural exterior comparison concern the same maximal
mixed development. A, the standing data-on-C bound, precedes the
smallness choices. -/
theorem bnasmB2_prescribed_integral {n : ℕ} {Λ eta : ℝ}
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
    ∀ eps ∈ Ioo 0 δ,
    let t := uEps eps
    let Vneg := vneg eps
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c eps)
    let hi := W eps
    uIn < t ∧ L < Vneg ∧ Vneg < 0 ∧ lo eps < 0 ∧ 0 < hi ∧ hi ≤ 1 ∧
    IsIncrDiffeoOn 4 (F eps) (V eps) (oldS eps) (Icc (lo eps) hi) ∧
    ∃ K J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let X := K V₀
    ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d ∧
    (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t X) ∧
    (∃ η > 0, MixedData 3 Λ uIn t X η a XL d.lapse d.radius d.scalar) ∧
    (∀ V ∈ Icc L V₀,
      d.radius (t,K V) = r₀ (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
      d.scalar (t,K V) = (1-eps)*φ₀ (t,V)) ∧
    (∀ V ∈ Ico L 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
    ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ x ∈ Ico t 0, 0 < O x) ∧ O t = 1 ∧
    (∀ x ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t eps (fun s => r₀ (t,b0Vchart n s))
        (fun s => φ₀ (t,b0Vchart n s)) x) (Ico t 0) x) ∧
    d.domain = kM uIn t X ∧
    (∀ B ∈ Icc 0 V₀, ∀ N : Set (ℝ × ℝ),
      ∃ M : ℝ, (∀ p ∈ (d.domain ∩ kM uIn t (K B)) \ N, d.lapse p ≤ M) ∧
        (∀ p ∈ d.domain ∩ (kM uIn t X ∩ {p | K 0 ≤ p.2}), d.lapse p ≤ M)) ∧
    ∃ cPos > 0, (∀ p ∈ d.domain, cPos ≤ partialV d.domain d.radius p ∧
      cPos*(p.2-p.1) ≤ d.radius p) ∧
    ∃ Ωe re φe : ℝ × ℝ → ℝ,
      let Q := kR uIn t 0 hi
      let χ := K ∘ V eps
      IsDoubleNullSolution 3 Λ Q Ωe re φe ∧
      (∀ p ∈ Q, Ωe p = paperChartLapse (Icc 0 hi) χ d.lapse p ∧
        re p = paperChartField χ d.radius p ∧ φe p = paperChartField χ d.scalar p) ∧
      ∀ p ∈ Q, 0 < re p ∧ Cext⁻¹*|p.1|^(c^2+2) ≤ partialV Q re p ∧
        Ωe p ≤ Cext*|p.1|^(c^2) := by
  obtain ⟨U,hU,Vstar,hVstar,Cext,hCext,hSize⟩ :=
    bnasm_prescribed_strip_and_exterior hn hΛ heta heta1 A hA C_H hCH
  obtain ⟨US,hUS,eS,heS,_,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  refine ⟨min U US,lt_min hU hUS,Vstar,hVstar,Cext,hCext,?_⟩
  intro uIn hu V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hAdata B F₀ hΩlim hRlim hφlim
  have huU : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huS : |uIn| ≤ US := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans (min_le_right _ _)
  obtain ⟨δ,hδ,hSolution⟩ :=
    hSize uIn huU V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt hAdata B F₀ hΩlim hRlim hφlim
  refine ⟨min δ eS,lt_min hδ heS,?_⟩
  intro vneg oldS γ F lo W V dφ dω dr eps he t Vneg L a hi
  have hpδ : eps ∈ Ioo 0 δ := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hut,hlo,hhi,hhi1,Ωs,rs,φs,hStrip,
    ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,hData,hTrace,hNeg,hO,hOpos,hO0,hORay,
      D,E,hEDom,hEO,hER,hEF,hV,hW0,hFull,hLeft,hEq,hCover,hΩs,hrs,hφs⟩,
    m,hmMax,hmDom,hm,hEst⟩ := hSolution eps hpδ
  obtain ⟨htv,hvb,hb,hLV,_⟩ :=
    hSeam uIn hu.2 huS eps he.1 (he.2.le.trans (min_le_right _ _)) hut
  obtain ⟨hK0,hSlope,D',E',hEO',hER',hETrace⟩ :=
    bnasm_prescribed_cone_closure hn hΛ hut htv hvb hb hV₀.1 hBG hExt hJ hK hChart d
      (fun x hx => ⟨(hTrace x hx).1,(hTrace x hx).2.2⟩)
  obtain ⟨η,hη,hMixed⟩ := hData
  let w := tildeV eps (c^2) |t| (fun x => E.OmegaSq (t,x)/partialV E.domain E.radius (t,x))
  let fi := Function.invFunOn w (Icc Vneg 0)
  let χ := K ∘ V eps
  have hwLo : w Vneg = lo eps := hEq (show Vneg ∈ Icc Vneg 0 from ⟨le_rfl,hV.le⟩)
  have hStrip' : IsDoubleNullSolution 3 Λ (strip2 uIn t (lo eps)) Ωs rs φs := hStrip
  rw [← hwLo,hΩs,hrs,hφs] at hStrip'
  have hIncoming := bnasm_attained_integral_seam (q := c^2) hV hV₀.1.le E
    (fun x => (hJ x).1) d.lapse d.radius d.scalar hStrip'
  have hIncoming' : ∀ u ∈ Icc uIn t, 0 < Ωs (u,0) ∧
      Ωs (u,0) = paperChartLapse (Icc (lo eps) 0) (K ∘ fi) d.lapse (u,0) ∧
      rs (u,0) = paperChartField (K ∘ fi) d.radius (u,0) ∧
      φs (u,0) = paperChartField (K ∘ fi) d.scalar (u,0) := by
    rw [hΩs,hrs,hφs,← hwLo]
    exact hIncoming
  have hNorm := bnasm_full_integral_outgoing_lapse (n := n) hV hV₀.1 E'
  dsimp only at hNorm
  rw [hEO',hER'] at hNorm
  let XE := fun z => (dr eps z,dω eps z,dφ eps z)
  have hOutgoing (z : ℝ) (hz : z ∈ Icc 0 hi) :
      Real.exp (XE z).2.1 = paperChartLapse (Icc 0 hi) χ d.lapse (t,z) ∧
      (XE z).1 = paperChartField χ d.radius (t,z) ∧
      (XE z).2.2 = paperChartField χ d.scalar (t,z) := by
    let x := V eps z
    have hz' : z ∈ Icc (lo eps) hi := ⟨hlo.le.trans hz.1,hz.2⟩
    have hx := hFull.mapsTo_inv hz'
    have hChain := (hJ x).1.comp_hasDerivWithinAt z
      (hFull.symm.hasDerivWithinAt (by norm_num) hz')
    have hDer := hChain.derivWithin (hFull.uniqueDiffOn' _ hz')
    have hChi : derivWithin χ (Icc 0 hi) z = J x * (derivWithin (F eps) (oldS eps) x)⁻¹ := by
      rw [derivWithin_subset (Icc_subset_Icc hlo.le le_rfl)
        (uniqueDiffOn_Icc hhi z hz) hChain.differentiableWithinAt]
      exact hDer.trans (congrArg (fun y => J x * y) (hFull.derivWithin_inv_eq (by norm_num) hz'))
    have hLapse := (hNorm x hx).2
    change E'.OmegaEpsSq (t,x) / derivWithin (F eps) (oldS eps) x =
      |t|^(-eps*c^2*(2-eps))*Ω₀ (t,x) at hLapse
    rw [hETrace x hx] at hLapse
    have hΩPos : 0 < Ω₀ (t,x) := by
      rw [← hEO]
      exact E.solution.2.2.2.2.2.1 _ (E.cone x hx)
    have hScale := Real.rpow_pos_of_pos (abs_pos.mpr (uEps_neg he.1).ne) (-eps*c^2*(2-eps))
    have hTrace' := hTrace x ⟨hLV.le.trans hx.1,hx.2⟩
    refine ⟨?_,hTrace'.1.symm,hTrace'.2.2.symm⟩
    change Real.exp (-eps*c^2*(2-eps)*Real.log |t|+Real.log (Ω₀ (t,x))) =
      d.lapse (t,K x)*derivWithin χ (Icc 0 hi) z
    rw [← Real.log_rpow (abs_pos.mpr (uEps_neg he.1).ne),← Real.log_mul hScale.ne' hΩPos.ne',
      Real.exp_log (mul_pos hScale hΩPos),hChi,← mul_assoc,← div_eq_mul_inv]
    exact hLapse.symm
  obtain ⟨hDom,hMatch,M,hM⟩ :=
    bnasm_attach_integral_exterior hΛ hut hLV.le hV hV₀.1 hlo hhi hChart hK0 hFull hW0
      rfl hLeft hEq hMixed hSlope d hMax hCover hIncoming' hOutgoing m hm
      (fun p hp => (hEst p hp).1)
  obtain ⟨cPos,hcPos,hRadius⟩ := bndO1_radius_bounds_from_data hΛ hMixed hSlope d
  exact ⟨hut,hLV,hV,hlo,hhi,hhi1,hFull,K,J,O,G,XL,d,hMax,hJ,hK,hChart,⟨η,hη,hMixed⟩,hTrace,hNeg,hO,hOpos,hO0,hORay,
    hDom,(fun B hB N => ⟨M,fun p hp => hM p hp.1.1,fun p hp => hM p hp.1⟩),
    cPos,hcPos,hRadius,m.lapse,m.radius,m.scalar,hm,hMatch,hEst⟩

end CriticalCollapse.BnChainA
