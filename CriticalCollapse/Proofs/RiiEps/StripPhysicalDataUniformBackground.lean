module

public import CriticalCollapse.Proofs.Prio12.Strip2UniformMixedCoverage
public import CriticalCollapse.Proofs.RrChainC.StripPrescribedConeFields
public import CriticalCollapse.Proofs.RrChainC.StripPrescribedSeam
public import CriticalCollapse.Proofs.RrChainC.StripSourceDispersion
public import CriticalCollapse.Proofs.EpsChainA.BackgroundTraces
public import CriticalCollapse.Proofs.RrChainC.StripIncomingSource

@[expose] public section
namespace CriticalCollapse.RiiEps
open Set Gcc258 RrChainC B0 B0x287 BnChainA DoubleNull Elem GammaCe Geom LocRi191 NCData Rrx294 RrChainA

/-- RIIE2-M (L.2653–2689). With one uniform epsilon cutoff and the source eps1 bound, the prescribed mixed solution retains
its dispersion and its incoming radius and scalar data together.
The original standing curve-data constant precedes all cutoffs. -/
theorem strip_physical_data_uniform_background (n : ℕ) (hn : 4 ≤ n) (Λ η A : ℝ)
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1/(4*(n : ℝ))) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsUniform > 0, epsUniform ≤ 1/16 ∧ ∃ C > 0, ∃ CI > 0,
      ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (κ : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ωb) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0,
          rb (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) rb (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      (∀ p ∈ regionExt uIn V0,
        κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)) →
      HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      HasCurveCData (b0c n) Λ uIn (regionI (b0c n) Λ uIn) A (paperLapse n Ωb)
        (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0 : ℝ) (min epsUniform (eps1 uIn)),
        let c := b0c n
        let T := uEps eps
        let v := epsilonSeam c Λ eps
        let V := epsilonVSeam n c Λ eps
        let b := (cEps c eps)^2
        let m := (2*(n : ℝ)-1)*(1-eps)^2
        let S := strip2 uIn T V
        uIn < T ∧ ∃ (I : NonCollapsingInteriorData T eps Λ)
          (E : NonCollapsingExteriorData I v V V0) (Ω r φ : ℝ × ℝ → ℝ),
          I.domain = b0D uIn ∧ I.OmegaSq = paperLapse n Ωb ∧
          I.radius = (fun p => rb (toUV n p)) ∧ I.phi = (fun p => φb (toUV n p)) ∧
          E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
          (∀ w ∈ Icc V 0, Ω (T,w) = E.OmegaEpsSq (T,w) ∧
            r (T,w) = E.radiusEps (T,w) ∧ φ (T,w) = E.phiEps (T,w)) ∧
          (∃ vStar ∈ Ioo v 0, ∃ XL : ℝ → ℝ × ℝ × ℝ,
            let H := bnc01CommonCoordinate n vStar
            let X := H V0
            let a₀ := phiCenterLog (cEps c eps)
            ∃ d : BackwardDevelopment 3 Λ (kM uIn T X) (dataM uIn T X) centerLine a₀
              (fun p => Real.exp (mixedDatum T a₀ XL p).2.1)
              (fun p => (mixedDatum T a₀ XL p).1)
              (fun p => (mixedDatum T a₀ XL p).2.2),
              IsMaximalBackwardDevelopment d ∧
              ∀ p ∈ S, (p.1,H p.2) ∈ d.domain ∧
                Ω p = d.lapse (p.1,H p.2)*derivWithin H (Icc V 0) p.2 ∧
                r p = d.radius (p.1,H p.2) ∧ φ p = d.scalar (p.1,H p.2)) ∧
          IsDoubleNullSolution 3 Λ S Ω r φ ∧
          (∀ u ∈ Icc uIn T,
            |r (u,V)-|u|/2| ≤ CI*|u|^(c^2+2) ∧
            |partialU S r (u,V)+1/2| ≤ CI*|u|^(c^2+1) ∧
            |Real.sqrt (r (u,V))*partialU S φ (u,V)| ≤ CI*|u|^(-(1 : ℝ)/2)) ∧
          let gEnd := fun w => E.OmegaEpsSq (T,w)/partialV E.domainEps E.radiusEps (T,w)
          let rVEnd := fun w => partialV E.domain E.radius (T,w)
          let ψ := stripPsi T V φ
          ∀ p ∈ S, let γ := Ω p/partialV S r p
            0 < r p ∧ 0 < γ ∧ 0 < partialV S r p ∧
            ((∫ t in V..p.2, (partialV S ψ (p.1,t))^2) +
              (∫ s in p.1..T, ∫ t in V..p.2, |s|⁻¹*(partialV S ψ (s,t))^2) ≤
              C*|p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2)-2*η)) ∧
            ((∫ s in p.1..T, |s|^(c^2)*(partialU S ψ (s,p.2))^2) ≤
              C*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*η)) ∧
            abs (|p.1|^b/γ-stripInvGammaWeight Λ b T gEnd p) ≤
              C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) ∧
            |partialV S r p-stripDvRA Λ b T gEnd rVEnd p| ≤
              C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) := by
  obtain ⟨U₁,hU₁,e₁,he₁,he₁16,B,hB,H₁⟩ :=
    Prio12.strip2B_uniformCoveredNegativeTriangle n hn Λ hΛ
  obtain ⟨U₂,hU₂,e,he,he16,C,hC,H₂⟩ := strip2B_sourceDispersion hn hΛ hη hη1 hA hB
  obtain ⟨_,_,K₀,hK₀,hCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  obtain ⟨UI,hUI,hUI1,CI,hCI,HI⟩ := strip2B_incomingSource hn hΛ hB
  let U := min U₁ (min U₂ (min UI (1/(2*K₀))))
  have hU : 0 < U := lt_min hU₁ (lt_min hU₂ (lt_min hUI (by positivity)))
  have hLeI : U ≤ UI := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  let AIn := CI + CI*Real.sqrt (1/2+CI)
  have hCIn : CI ≤ AIn := le_add_of_nonneg_right (by positivity)
  refine ⟨U,hU,hLeI.trans hUI1,min e₁ e,lt_min he₁ he,(min_le_right _ _).trans he16,
    C,hC,AIn,hCI.trans_le hCIn,?_⟩
  intro uIn huIn V0 hV0 κ Ωb rb φb hBg hBgPos hCenter hCurve eps hε c T v V b m S
  have hu₁ : uIn ∈ Ioo (-U₁) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans_lt huIn.1,huIn.2⟩
  have hu₂ : uIn ∈ Ico (-U₂) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans huIn.1.le,huIn.2⟩
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huOne : |uIn| ≤ 1 := huAbs.trans (hLeI.trans hUI1)
  have huI : -UI ≤ uIn := (neg_le_neg hLeI).trans huIn.1.le
  have huK : |uIn| ≤ 1/(2*K₀) :=
    huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε₁ : eps ∈ Ioo (0:ℝ) (min e₁ (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le (le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _))⟩
  have hε₂ : eps ≤ e := hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε16 := hε₂.trans he16
  have hn1 : 1 ≤ n := by omega
  have hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := b0c_sq_eq n hn
  have hcε : cEps c eps ≠ 0 := mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hRP,hG,_,_,_,_,_,_,τ,_,Ωc,rc,φc,hMix,d,hMax,
    _,_,_,_,hQ,_,_,_,hS₁,hRows,_⟩ := H₁ uIn hu₁ V0 hV0 κ Ωb rb φb hBg hBgPos hCenter eps hε₁
  have hu : uIn < T := hMix.u_lt
  have hT := uEps_neg hε.1
  have hSmall : curveCoeffEps c Λ eps*|uIn|^(b+1) < 1 := by
    have hp : |uIn|^(b+1) ≤ |uIn| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr huIn.2.ne) huOne
        (show (1 : ℝ) ≤ b + 1 from le_add_of_nonneg_left (sq_nonneg (cEps c eps)))
    calc
      _ ≤ K₀*|uIn| := mul_le_mul ((hCoeff c eps hc hε.1.le hε16).2) hp (by positivity) hK₀.le
      _ ≤ K₀*(1/(2*K₀)) := mul_le_mul_of_nonneg_left huK hK₀.le
      _ = 1/2 := by field_simp
      _ < 1 := by norm_num
  have htv : T < v := (r63b3_mixedData_le_regionIEps hu.le hT hΛ hcε hSmall).1
  have hv0 := hvStar.1.trans hvStar.2
  have hV : V < 0 := b0Vchart_neg hv0
  have hq (w : ℝ) (hw : w < 0) : b0Vchart n (inverseOutgoingChart n w) = w := by
    rw [inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hw]
  have hVInv : inverseOutgoingChart n V = v := bnc01_power_inverse hn1 hv0
  have hRv := (EpsChainA.nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ huIn.2 hV0.1
    hBg hBgPos ⟨hu.le,hT⟩ hV (hVInv.symm ▸ htv)).2.2.2.2.2.1
  obtain ⟨I,E,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,hInt,hOut⟩ :=
    strip2B_prescribedConeFields hn hΛ.le hu htv hvStar.1 hvStar.2 hV0.1 hBg.1
      hCenter _ O G R P hO hG hRP hRv d
  obtain ⟨hSub,hIS,hIΩS,hIRS,hIPS,hKnown,hIn⟩ := strip2B_prescribedSeam hn1 hΛ hε.1
    hcε hu hSmall htv hvStar.1 hvStar.2 hV0.1.le d hQ hS₁ I hInt
  have hThese : ∀ p ∈ firstStrip c Λ uIn eps,
      |I.radiusEps p-|p.1|/2| ≤ B*|p.1|^(b+2) ∧
      |partialU (firstStrip c Λ uIn eps) I.radiusEps p+1/2| ≤ B*|p.1|^2 ∧
      abs (partialU (firstStrip c Λ uIn eps) I.phiEps p-cEps c eps/|p.1|) ≤
        B*|p.1|^(1-alphaEps c eps) ∧
      |(I.OmegaEpsSq p/partialV (firstStrip c Λ uIn eps) I.radiusEps p)/gammaA (cEps c eps) Λ p-1| ≤
        B*|p.1|^(2-alphaEps c eps) := by
    intro p hp
    rw [hIRS hp,partialU_congr hIRS hp,partialU_congr hIPS hp,hIΩS hp,partialV_congr hIRS hp]
    exact hRows p hp
  have hW (w : ℝ) (hw : w < 0) :
      Eiib299.chartW n (T,w) = (T,inverseOutgoingChart n w) := by
    change (T,-|w|^(2*n)) = (T,-(-w)^(2*n))
    rw [abs_of_neg hw]
  have hr w (_ : w ∈ Icc V 0) (hw : w < 0) :
      E.radius (T,w) = I.radius (Eiib299.chartW n (T,w)) := by
    rw [hW w hw,hIR,hER]
    change rb (T,w) = rb (T,b0Vchart n (inverseOutgoingChart n w))
    rw [hq w hw]
  have hφ w (_ : w ∈ Icc V 0) (hw : w < 0) :
      E.phi (T,w) = I.phi (Eiib299.chartW n (T,w)) := by
    rw [hW w hw,hIP,hEP]
    change φb (T,w) = φb (T,b0Vchart n (inverseOutgoingChart n w))
    rw [hq w hw]
  have hΩ w (_ : w ∈ Icc V 0) (hw : w < 0) :
      E.OmegaSq (T,w) = (2*(n : ℝ)*|w|^(2*(n : ℝ)-1))*I.OmegaSq (Eiib299.chartW n (T,w)) := by
    rw [hW w hw,hIΩ,hEΩ]
    change Ωb (T,w) = (2*(n : ℝ)*|w|^(2*(n : ℝ)-1)) *
      (Ωb (T,b0Vchart n (inverseOutgoingChart n w))/
        (2*(n : ℝ)*|b0Vchart n (inverseOutgoingChart n w)|^(2*(n : ℝ)-1)))
    rw [hq w hw]
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hJ : (2*(n : ℝ)*|w|^(2*(n : ℝ)-1)) ≠ 0 :=
      (mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hw.ne) _)).ne'
    simpa only [mul_div_assoc] using (mul_div_cancel_left₀ (Ωb (T,w)) hJ).symm
  have hBgSol : IsDoubleNullSolution 2 Λ (b0D uIn) I.OmegaSq I.radius I.phi := by
    rw [← hID]
    exact gtContU_solution_two I.solution
  have hBgCentre : HasCenterData (b0D uIn) (phiCenterLog c) I.OmegaSq I.radius I.phi := by
    rw [hIΩ,hIR,hIP]
    exact hCenter
  have hBgCurve : HasCurveCData c Λ uIn (regionI c Λ uIn) A I.OmegaSq I.radius I.phi := by
    rw [hIΩ,hIR,hIP]
    exact hCurve
  let H := bnc01CommonCoordinate n vStar
  let K := fun p : ℝ × ℝ => (p.1,H p.2)
  let Ω := fun p => d.lapse (K p)*derivWithin H (Icc V 0) p.2
  let r := d.radius ∘ K
  let φ := d.scalar ∘ K
  have hSeam : T < H V := (show H V = v from bnc01_common_centre hn1 hvStar.2 hvStar.1.le).symm ▸ htv
  have hTop : H 0 ≤ H V0 := (bnc01_common_smooth hn1 hvStar.2).2.1.monotone hV0.1.le
  have hChart := (bnc01_common_compact_charts hn1 hvStar.2 hV).1
  have hOutgoing w (hw : w ∈ Icc V 0) : Ω (T,w) = E.OmegaEpsSq (T,w) ∧
      r (T,w) = E.radiusEps (T,w) ∧ φ (T,w) = E.phiEps (T,w) :=
    ⟨(hOut w hw).1.symm,(hOut w hw).2.1.symm,(hOut w hw).2.2.symm⟩
  have hFinal := H₂ hc hε.1 hε₂ hu₂ hu.le hV0.1.le I E hBgSol hBgCentre hBgCurve hr hΩ hφ
    hSub hIS hThese hMix d hMax hSeam hTop hChart hKnown hOutgoing hIn
  have hEq : S ∩ K ⁻¹' d.domain = S := inter_eq_left.mpr hFinal.1
  have hIn' := hIn
  change ∀ u ∈ Icc uIn T, r (u,V) = I.radiusEps (u,v) ∧
    partialU (S ∩ K ⁻¹' d.domain) r (u,V) = partialU (firstStrip c Λ uIn eps) I.radiusEps (u,v) ∧
    partialU (S ∩ K ⁻¹' d.domain) φ (u,V) = partialU (firstStrip c Λ uIn eps) I.phiEps (u,v) ∧
    Ω (u,V)/partialV (S ∩ K ⁻¹' d.domain) r (u,V) =
      I.OmegaEpsSq (u,v)/partialV (firstStrip c Λ uIn eps) I.radiusEps (u,v) at hIn'
  rw [hEq] at hIn'
  have hPoint (u : ℝ) (hm : u ∈ Icc uIn T) : (u,V) ∈ S := ⟨hm.1,hm.2,le_rfl,hV.le⟩
  have hIncoming := HI hc hε.1 hε16 huI hu.le hV0.1.le I E hSub hIS hThese hIn'
    (fun u hm => (hFinal.2.2 (u,V) (hPoint u hm)).2.1)
  refine ⟨hu,I,E,Ω,r,φ,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,hOutgoing,?_,hFinal.2.1,?_,hFinal.2.2⟩
  · let F := Function.invFunOn H (Icc (b0VGamma n T) V0)
    let XL := fun ξ => (R (F ξ),Real.log (derivWithin F (Icc T (H V0)) ξ*G (F ξ)),P (F ξ))
    refine ⟨vStar,hvStar,XL,d,hMax,?_⟩
    exact fun p hp => ⟨hFinal.1 hp,rfl,rfl,rfl⟩
  intro u hm
  obtain ⟨hp,hr,hrU,_⟩ := hIncoming u hm
  have hcSq : c^2 = 1-1/(2*(n : ℝ)) := b0Par_c_sq n hn
  have hcInv : c^2 = 1-(n : ℝ)⁻¹/2 := (strip2B_sourceExponents (eta := η) hn hc).1
  rw [← hcInv] at hr
  have hNeg : u < 0 := hm.2.trans_lt hT
  have hAbs : 0 < |u| := abs_pos.mpr hNeg.ne
  have hOne : |u| ≤ 1 := by
    rw [abs_of_neg hNeg]
    linarith only [hm.1,show -uIn ≤ 1 by simpa [abs_of_neg huIn.2] using huOne]
  have hcOne : c^2 ≤ 1 := by
    rw [hcSq]
    have : 0 ≤ 1/(2*(n : ℝ)) := by positivity
    linarith
  refine ⟨hr.trans (mul_le_mul_of_nonneg_right hCIn (by positivity)),?_,?_⟩
  · refine hrU.trans ((mul_le_mul_of_nonneg_left ?_ hCI.le).trans
        (mul_le_mul_of_nonneg_right hCIn (by positivity)))
    rw [← Real.rpow_natCast |u| 2]
    exact Real.rpow_le_rpow_of_exponent_ge hAbs hOne (show c^2+1 ≤ (2 : ℝ) by linarith)
  · have hRUpper : r (u,V) ≤ (1/2+CI)*|u| := by
      have hPow : |u|^(c^2+2) ≤ |u| := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hAbs hOne
            (show 1 ≤ c^2+2 by nlinarith only [sq_nonneg c])
      have hh := (le_abs_self _).trans (hr.trans (mul_le_mul_of_nonneg_left hPow hCI.le))
      linarith only [hh]
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt ((1/2+CI)*|u|) * (CI*|u|^(-(1 : ℝ))) :=
        mul_le_mul (Real.sqrt_le_sqrt hRUpper) hp (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = (CI*Real.sqrt (1/2+CI))*|u|^(-(1 : ℝ)/2) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 1/2+CI),Real.sqrt_eq_rpow |u|]
        calc
          _ = (CI*Real.sqrt (1/2+CI))*(|u|^((1 : ℝ)/2)*|u|^(-(1 : ℝ))) := by ring
          _ = _ := by rw [← Real.rpow_add hAbs]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCI.le) (by positivity)

end CriticalCollapse.RiiEps
