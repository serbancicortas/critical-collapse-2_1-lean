module

public import CriticalCollapse.Proofs.RrChainC.FirstStripSourceIncomingRows
public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedStrongGeometry
public import CriticalCollapse.Proofs.RrChainC.StripPrescribedConeFields
public import CriticalCollapse.Proofs.RrChainC.StripPrescribedSeam
public import CriticalCollapse.Proofs.RrChainC.StripSourceDispersion
public import CriticalCollapse.Proofs.EpsChainA.BackgroundTraces
public import CriticalCollapse.Proofs.RrChainA.SourceComparisons

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set B0 B0x287 DoubleNull Elem GammaCe Geom Gcc258 LocRi191 NCData Rrx294 RrChainA RrChainC RiiEps

/-- STRIP2-G, G0 (STRIP2-CLOSE §4.1) and the second-strip contribution
to BNASM-B2 and BNASM-C0 (BNASM-CLOSE §§2–3). The prescribed
maximal development has a finite lapse bound on the negative polygon
and a uniform first-strip slope in the centre coordinate. On the second
strip, the two dispersion errors preserve the two-sided old-coordinate
radius and lapse comparisons. The curve-data constant is standing. -/
theorem bnasm_prescribed_secondStrip_coefficients (n : ℕ) (hn : 4 ≤ n) (Λ η A : ℝ)
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1/(4*(n : ℝ))) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∃ L > 0, ∃ K > 0, ∃ L₁ > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∃ epsCap > 0, ∀ (κ : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ),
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
      ∀ eps ∈ Ioo (0 : ℝ) epsCap,
        let c := b0c n
        let T := uEps eps
        let v := epsilonSeam c Λ eps
        let V := epsilonVSeam n c Λ eps
        let b := (cEps c eps)^2
        let m := (2*(n : ℝ)-1)*(1-eps)^2
        let S := strip2 uIn T V
        ∃ vStar ∈ Ioo v 0, ∃ O R P G : ℝ → ℝ,
          O T = 1 ∧
          (∀ w ∈ Icc (b0VGamma n T) V0, R w = rb (T,w) ∧ P w = (1-eps)*φb (T,w)) ∧
          (∀ w ∈ Ico (b0VGamma n T) 0,
            G w = 2*(n : ℝ)*|w|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n w)) ∧
          let H := bnc01CommonCoordinate n vStar
          let X := H V0
          let F := Function.invFunOn H (Icc (b0VGamma n T) V0)
          let XL := fun x => (R (F x), Real.log (derivWithin F (Icc T X) x*G (F x)), P (F x))
          let a₀ := fun u => -((1-eps)*b0c n)*Real.log (-u)
          ∃ (d : BackwardDevelopment 3 Λ (kM uIn T X) (dataM uIn T X)
            centerLine a₀ (fun p => Real.exp (mixedDatum T a₀ XL p).2.1)
            (fun p => (mixedDatum T a₀ XL p).1) (fun p => (mixedDatum T a₀ XL p).2.2)),
          IsMaximalBackwardDevelopment d ∧
          kM uIn T (H 0) ⊆ d.domain ∧
          (∃ M > 0, ∀ p ∈ kM uIn T (H 0), d.lapse p ≤ M) ∧
          (∀ p ∈ firstStrip c Λ uIn eps, p ∈ d.domain ∧
            L₁*(1+|p.1|^(b+2)*|p.2|^(-b)) ≤ partialV d.domain d.radius p) ∧
          (∀ p ∈ S, (p.1,H p.2) ∈ d.domain) ∧
        ∃ (I : NonCollapsingInteriorData T eps Λ)
          (E : NonCollapsingExteriorData I v V V0) (Ω r φ : ℝ × ℝ → ℝ),
          I.domain = b0D uIn ∧ I.OmegaSq = paperLapse n Ωb ∧
          I.radius = (fun p => rb (toUV n p)) ∧ I.phi = (fun p => φb (toUV n p)) ∧
          E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
          (∀ w ∈ Icc V 0, Ω (T,w) = E.OmegaEpsSq (T,w) ∧
            r (T,w) = E.radiusEps (T,w) ∧ φ (T,w) = E.phiEps (T,w)) ∧
          (∀ p ∈ S, Ω p = d.lapse (p.1,H p.2)*derivWithin H (Icc V 0) p.2 ∧
            r p = d.radius (p.1,H p.2) ∧ φ p = d.scalar (p.1,H p.2)) ∧
          IsDoubleNullSolution 3 Λ S Ω r φ ∧
          (∀ p ∈ S,
            let Q := |p.1|^(b+2)+|p.2|^m
            L*|p.1|^(c^2+2) ≤ partialV S r p ∧
            L*Q ≤ partialV S r p ∧ partialV S r p ≤ K*Q ∧
            L*Q ≤ |p.1|^b/(Ω p/partialV S r p) ∧ |p.1|^b/(Ω p/partialV S r p) ≤ K*Q ∧
            (L/K)*|p.1|^b ≤ Ω p ∧ Ω p ≤ (K/L)*|p.1|^b) ∧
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
  obtain ⟨U₁,hU₁,Cγ,hCγ,Cr,hCr,Cu,hCu,Cφ,hCφ,H₁⟩ := rr64b1_sourceIncomingRows n hn Λ hΛ
  let B := 1+Cγ+Cr+Cu+Cφ
  have hB : 1 ≤ B := by dsimp [B]; linarith
  obtain ⟨U₂,hU₂,e,he,he16,C,hC,H₂⟩ := strip2B_sourceDispersion hn hΛ hη hη1 hA hB
  obtain ⟨Kmin,hKmin,K₀,hK₀,hCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  obtain ⟨U₃,hU₃,B₀,hB₀,hComparison⟩ := rr651_sourceComparisons n hn Λ hΛ
  let z := 2-alphaC (b0c n)-η
  have hz : 0 < z := by
    have hq := strip2B_sourceExponents (eta := η) hn (b0c_sq_eq n hn)
    have hnP : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hη' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4*(n : ℝ))).mp hη1
    have hρ := hq.2.1
    have hzEq := hq.2.2.1
    change (6*(n : ℝ)⁻¹-((n : ℝ)⁻¹)^2)/4-η = z at hzEq
    rw [← hzEq, hρ]
    apply sub_pos.mpr
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2*(n : ℝ))).mpr
    nlinarith only [hη', sq_nonneg (b0c n)]
  obtain ⟨U₄,hU₄,e₄,he₄,_,_,_,Cd,hCd,_,_,_,_,H₄⟩ :=
    rr64b1_prescribedStrongGeometry hn hΛ
  let τ := (2*(n:ℝ))⁻¹
  have hτ : 0 < τ := inv_pos.mpr (by positivity : 0 < (2:ℝ)*n)
  let δ₁ := (2*Cd)⁻¹
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  let U' := min U₄ (δ₁^(1/τ))
  have hU' : 0 < U' := lt_min hU₄ (Real.rpow_pos_of_pos hδ₁ _)
  let l := min (1/2:ℝ) (|Λ|/192)/2
  have hl : 0 < l := half_pos (lt_min (by norm_num) (div_pos (abs_pos.mpr hΛ.ne) (by norm_num)))
  let δ := (2*B₀*C)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let U := min U₁ (min U₂ (min U₃ (min 1 (min (1/(2*K₀)) (min (δ^(1/z)) U')))))
  have hU : 0 < U := lt_min hU₁ (lt_min hU₂ (lt_min hU₃
    (lt_min one_pos (lt_min (by positivity) (lt_min (Real.rpow_pos_of_pos hδ _) hU')))))
  have hU₁' : U ≤ U₁ := min_le_left _ _
  have hU₂' : U ≤ U₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hU₃' : U ≤ U₃ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hUrest : U ≤ min 1 (min (1/(2*K₀)) (min (δ^(1/z)) U')) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨U,hU,C,hC,B₀⁻¹/2,by positivity,B₀+B₀⁻¹/2,by positivity,l,hl,?_⟩
  intro uIn huIn V0 hV0
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hu₁ : uIn ∈ Ioo (-U₁) 0 := ⟨(neg_le_neg hU₁').trans_lt huIn.1,huIn.2⟩
  have hu₂ : uIn ∈ Ico (-U₂) 0 := ⟨(neg_le_neg hU₂').trans huIn.1.le,huIn.2⟩
  have hu₃ : uIn ∈ Ico (-U₃) 0 := ⟨(neg_le_neg hU₃').trans huIn.1.le,huIn.2⟩
  have huOne : |uIn| ≤ 1 := huAbs.trans (hUrest.trans (min_le_left _ _))
  have huK : |uIn| ≤ 1/(2*K₀) :=
    huAbs.trans ((hUrest.trans (min_le_right _ _)).trans (min_le_left _ _))
  obtain ⟨e₁,he₁,H₁'⟩ := H₁ uIn hu₁ V0 hV0
  have heps1 : 0 < eps1 uIn := by
    have hOne : |uIn| < 1 := by
      rw [abs_of_neg huIn.2]
      exact (neg_lt.mp huIn.1).trans_le (hUrest.trans (min_le_left _ _))
    unfold eps1
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr huIn.2.ne)).mpr (by simpa using hOne)))
  refine ⟨min e₁ (min e (min e₄ (eps1 uIn))),lt_min he₁ (lt_min he (lt_min he₄ heps1)),?_⟩
  intro κ Ωb rb φb hBg hBgPos hCenter hCurve eps hε c T v V b m S
  have hε₁ : eps ∈ Ioo (0:ℝ) e₁ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hε₂ : eps ≤ e := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε16 := hε₂.trans he16
  have hn1 : 1 ≤ n := by omega
  have hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := b0c_sq_eq n hn
  have hcε : cEps c eps ≠ 0 := mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hRP,hG,δmix,_,Ωc,rc,φc,hMix,d,hMax,
    hRI,hSolI,hCI,_,hQ,hS₁,hRows,hTrace⟩ := H₁' κ Ωb rb φb hBg hBgPos hCenter eps hε₁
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
    obtain ⟨hr,hru,hφ,hγ⟩ := hRows p hp
    have hCrB : Cr ≤ B := by dsimp [B]; linarith
    have hCuB : Cu ≤ B := by dsimp [B]; linarith
    have hCφB : Cφ ≤ B := by dsimp [B]; linarith
    have hCγB : Cγ ≤ B := by dsimp [B]; linarith
    exact ⟨hr.trans (mul_le_mul_of_nonneg_right hCrB (by positivity)),
      hru.trans (mul_le_mul_of_nonneg_right hCuB (by positivity)),
      hφ.trans (mul_le_mul_of_nonneg_right hCφB (by positivity)),
      hγ.trans (mul_le_mul_of_nonneg_right hCγB (by positivity))⟩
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
  have hCorner : (uIn,H 0) ∈ d.domain :=
    hFinal.1 (show (uIn,(0:ℝ)) ∈ S from ⟨le_rfl,hu.le,hV.le,le_rfl⟩)
  have hLowerPolygon : kM uIn T (H 0) ⊆ d.domain := by
    intro p hp
    have hpWide : p ∈ kM uIn T (H V0) :=
      ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hTop⟩
    exact d.past.2 (uIn,H 0) hCorner p hpWide ⟨hp.1,hp.2.2.2⟩
  have hUU' : U ≤ U' :=
    hUrest.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hu₄ : uIn ∈ Ico (-U₄) 0 :=
    ⟨(neg_le_neg (hUU'.trans (min_le_left _ _))).trans huIn.1.le,huIn.2⟩
  have heps₄ : eps ∈ Ioo (0:ℝ) (min e₄ (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hFirst := H₄ uIn hu₄ V0 hV0.1 Ωb rb φb hBg.1 hCenter eps heps₄ (H V0) δmix
    hu ((le_of_lt (show v < H 0 from by
      rw [show v = H V from (bnc01_common_centre hn1 hvStar.2 hvStar.1.le).symm]
      exact (bnc01_common_smooth hn1 hvStar.2).2.1 hV)).trans hTop)
    _ _ Ωc rc φc hMix d hMax hSolI.2.1 hRI hCI (fun w hw => by
      exact (hTrace w ⟨hw.2.2.1,hw.2.2.2⟩).2)
  have hSlope₁ : ∀ p ∈ firstStrip c Λ uIn eps, p ∈ d.domain ∧
      l*(1+|p.1|^(b+2)*|p.2|^(-b)) ≤ partialV d.domain d.radius p := by
    intro p hp
    obtain ⟨err,herr,heq⟩ := (hFirst.2 p hp).2.2.2.1
    have hp₀ : p.1 < 0 := hp.1.2.1.trans_lt hT
    have hpU : |p.1| ≤ U := by rw [abs_of_neg hp₀]; linarith only [hp.1.1,huIn.1]
    obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
    have hb₁ := (rrP_parameterShifts hc₀ hc₁ hε.1.le hε16).2.2.2.2.1
    have hcEq : c^2 = 1-τ := by rw [hc]; dsimp [τ]; field_simp
    have hGap : τ ≤ 1-b := by linarith only [hcEq,hb₁]
    have hb₀ : 0 ≤ b := sq_nonneg _
    have hb_le : b ≤ 1 := by linarith
    have hβ : τ ≤ 2-alphaC (cEps c eps) := by
      have heq : 2-alphaC (cEps c eps) = (1-b)*(b+2) := by dsimp [alphaC,b]; ring
      rw [heq]
      nlinarith only [hGap, hb_le, hb₀, mul_nonneg (sub_nonneg.mpr hb_le) hb₀]
    have hδBound : |p.1|^(2-alphaC (cEps c eps)) ≤ δ₁ := calc
      _ ≤ |p.1|^τ := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hp₀.ne)
        (hpU.trans (hUrest.trans (min_le_left _ _))) hβ
      _ ≤ (δ₁^(1/τ))^τ := Real.rpow_le_rpow (abs_nonneg _)
        (hpU.trans (hUU'.trans (min_le_right _ _))) hτ.le
      _ = δ₁ := by rw [← Real.rpow_mul hδ₁.le,one_div_mul_cancel hτ.ne',Real.rpow_one]
    have herr' : |err| ≤ 1/2 := herr.trans (calc
      _ ≤ Cd*δ₁ := mul_le_mul_of_nonneg_left hδBound hCd.le
      _ = _ := by dsimp [δ₁]; field_simp)
    have hhalf : (1/2:ℝ) ≤ 1+err := by linarith only [(abs_le.mp herr').1]
    let q := |p.1|^(b+2)*|p.2|^(-b)
    let k := (1/2:ℝ)*(4:ℝ)^(-2*b-1/2)*(|Λ|/(b+2))
    have hk₀ : (1/32:ℝ) ≤ (4:ℝ)^(-2*b-1/2) := calc
      _ = (4:ℝ)^(-(5/2):ℝ) := by
        rw [Real.rpow_neg (by norm_num),show (5/2:ℝ) = 1/2+2 by norm_num,
          Real.rpow_add (by norm_num),Real.rpow_two,← Real.sqrt_eq_rpow]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hk : |Λ|/192 ≤ k := calc
      _ = (1/2:ℝ)*(1/32)*(|Λ|/3) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hk₀ (by norm_num))
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith))
        (by positivity) (by positivity)
    have hmod : dvRA (cEps c eps) Λ p = 1/2+k*q := by simp only [dvRA,k,q,b]; ring
    have hLower : min (1/2:ℝ) (|Λ|/192)*(1+q) ≤ dvRA (cEps c eps) Λ p := by
      rw [hmod,mul_add,mul_one]
      exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans hk) (by dsimp [q]; positivity))
    have hNonneg : 0 ≤ dvRA (cEps c eps) Λ p := Phias301.dvRA_pos.le
    have hAbs : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hp₀,abs_of_neg huIn.2]
      linarith only [hp.1.1]
    have hCoeff₀ : 0 ≤ curveCoeffEps c Λ eps :=
      hKmin.le.trans (hCoeff c eps hc hε.1.le hε16).1
    have hSmall' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hAbs (by positivity : 0 ≤ b+1)) hCoeff₀) hSmall
    have hCurveLe := (r63b3_mixedData_le_regionIEps le_rfl hp₀ hΛ hcε hSmall').1.le
    refine ⟨hQ ⟨hp.1.1,hp.1.2.1,hCurveLe.trans hp.1.2.2.1,hp.2⟩,?_⟩
    rw [heq]
    calc
      _ = (min (1/2:ℝ) (|Λ|/192)*(1+q))/2 := by dsimp [l,q]; ring
      _ ≤ dvRA (cEps c eps) Λ p/2 := by linarith only [hLower]
      _ ≤ dvRA (cEps c eps) Λ p*(1+err) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa using hhalf) hNonneg
  obtain ⟨M,hM⟩ := (isCompact_kM uIn T (H 0)).exists_bound_of_continuousOn
    (d.solution.2.2.1.continuousOn.mono hLowerPolygon)
  have hLapsePolygon : ∃ M > 0, ∀ p ∈ kM uIn T (H 0), d.lapse p ≤ M :=
    ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _), fun p hp =>
      (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hM p hp : |d.lapse p| ≤ M).trans
        (le_max_right _ _))⟩
  refine ⟨vStar,hvStar,O,R,P,G,hO,hRP,hG,d,hMax,hLowerPolygon,hLapsePolygon,hSlope₁,hFinal.1,
    I,E,Ω,r,φ,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,hOutgoing,
    (fun _ _ => ⟨rfl,rfl,rfl⟩),hFinal.2.1,?_,hFinal.2.2⟩
  intro p hp
  let Q := |p.1|^(b+2)+|p.2|^m
  have hpNeg := hp.2.1.trans_lt hT
  have hpU : |p.1| ≤ U := by rw [abs_of_neg hpNeg]; linarith only [hp.1,huIn.1]
  have hpδ : |p.1|^z ≤ δ := calc
    _ ≤ (δ^(1/z))^z := Real.rpow_le_rpow (abs_nonneg _) (hpU.trans
      (((hUrest.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))) hz.le
    _ = δ := by rw [← Real.rpow_mul hδ.le,one_div_mul_cancel hz.ne',Real.rpow_one]
  have hSmall : C*|p.1|^z ≤ B₀⁻¹/2 := calc
    _ ≤ C*δ := mul_le_mul_of_nonneg_left hpδ hC.le
    _ = _ := by dsimp [δ]; field_simp
  have hApprox := (hComparison c eps uIn V0 hc hε.1 hε16 hu₃ hu.le hV0.1.le I E
    hBgSol hBgCentre hr hΩ).2.2 p hp
  let gEnd := fun w => E.OmegaEpsSq (T,w)/partialV E.domainEps E.radiusEps (T,w)
  let rVEnd := fun w => partialV E.domain E.radius (T,w)
  let x := |p.1|^b
  let vA := stripDvRA Λ b T gEnd rVEnd p
  let zA := stripInvGammaWeight Λ b T gEnd p
  let y := partialV S r p
  let g := Ω p/y
  let L := B₀⁻¹/2
  let K' := B₀+L
  have hy : 0 < y := (hFinal.2.2 p hp).2.2.1
  have hg : 0 < g := (hFinal.2.2 p hp).2.1
  have hx : 0 < x := Real.rpow_pos_of_pos (abs_pos.mpr hpNeg.ne) _
  have hQpos : 0 < Q := add_pos_of_pos_of_nonneg
    (Real.rpow_pos_of_pos (abs_pos.mpr hpNeg.ne) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hzA : B₀⁻¹*Q ≤ zA ∧ zA ≤ B₀*Q := by
    have h := hApprox.1
    have h' := hApprox.2.1
    change B₀⁻¹*Q ≤ x/(x/zA) at h
    change x/(x/zA) ≤ B₀*Q at h'
    have heq : x/(x/zA) = zA := by
      rw [div_div_eq_mul_div, mul_comm x zA, mul_div_cancel_right₀ _ hx.ne']
    rw [heq] at h h'
    exact ⟨h,h'⟩
  have hVA : B₀⁻¹*Q ≤ vA ∧ vA ≤ B₀*Q := ⟨hApprox.2.2.1,hApprox.2.2.2.1⟩
  have hBudget : C*|p.1|^z*(|p.2|^m+|p.1|^(b+2)) ≤ L*Q := by
    rw [add_comm (|p.2|^m)]
    exact mul_le_mul_of_nonneg_right hSmall hQpos.le
  have hGErr : |x/g-zA| ≤ L*Q := (hFinal.2.2 p hp).2.2.2.2.2.1.trans hBudget
  have hRErr : |y-vA| ≤ L*Q := (hFinal.2.2 p hp).2.2.2.2.2.2.trans hBudget
  have hRadius : L*Q ≤ y ∧ y ≤ K'*Q := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp hRErr
    dsimp [K',L] at *
    constructor <;> linarith only [hVA.1,hVA.2,hlo,hhi]
  have hWeight : L*Q ≤ x/g ∧ x/g ≤ K'*Q := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp hGErr
    dsimp [K',L] at *
    constructor <;> linarith only [hzA.1,hzA.2,hlo,hhi]
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K' := by dsimp [K']; positivity
  have hProduct : g*y = Ω p := div_mul_cancel₀ _ hy.ne'
  have hLowerG : x/(K'*Q) ≤ g := by
    apply (div_le_iff₀ (mul_pos hK hQpos)).2
    rw [mul_comm g]
    exact (div_le_iff₀ hg).mp hWeight.2
  have hUpperG : g ≤ x/(L*Q) := by
    apply (le_div_iff₀ (mul_pos hL hQpos)).2
    rw [mul_comm g]
    exact (le_div_iff₀ hg).mp hWeight.1
  have hLapseLower : (L/K')*x ≤ Ω p := by
    rw [← hProduct]
    calc
      _ = (x/(K'*Q))*(L*Q) := by field_simp
      _ ≤ g*y := mul_le_mul hLowerG hRadius.1 (by positivity) hg.le
  have hLapseUpper : Ω p ≤ (K'/L)*x := by
    rw [← hProduct]
    calc
      _ ≤ (x/(L*Q))*(K'*Q) := mul_le_mul hUpperG hRadius.2 hy.le (by positivity)
      _ = _ := by field_simp
  have hTLe : |T| ≤ |p.1| := by rw [abs_of_neg hT,abs_of_neg hpNeg]; exact neg_le_neg hp.2.1
  have hQ : |p.1|^(c^2+2) ≤ Q :=
    (strip2Z0_sourcePower hn hc hε.1 hε16 hTLe (hpU.trans
      (hUrest.trans (min_le_left _ _))) 2).1.trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  exact ⟨(mul_le_mul_of_nonneg_left hQ hL.le).trans hRadius.1,
    hRadius.1,hRadius.2,hWeight.1,hWeight.2,hLapseLower,hLapseUpper⟩

end CriticalCollapse.BnChainA
