module

public import CriticalCollapse.Proofs.RrChainC.FirstStripSourceIncomingRows
public import CriticalCollapse.Proofs.RrChainC.StripPrescribedConeFields
public import CriticalCollapse.Proofs.RrChainC.StripPrescribedSeam
public import CriticalCollapse.Proofs.RrChainC.StripSourceDispersion
public import CriticalCollapse.Proofs.EpsChainA.BackgroundTraces
public import CriticalCollapse.Proofs.RrChainA.SourceComparisons

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set B0 B0x287 DoubleNull Elem GammaCe Geom Gcc258 LocRi191 NCData Rrx294 RrChainA RrChainC

/-- BNASM-C0 (BNASM-CLOSE §3). The first-strip and dispersion arguments
cover the second strip of the prescribed maximal development. Retain that
development and its chart, and absorb the dispersion error to bound the
old-coordinate radius slope from below. The curve-data constant is standing. -/
theorem bnasmC0_prescribed_secondStrip_slope (n : ℕ) (hn : 4 ≤ n) (Λ η A : ℝ)
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1/(4*(n : ℝ))) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∃ L > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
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
          (∀ p ∈ S, L*|p.1|^(c^2+2) ≤ partialV S r p) ∧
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
  obtain ⟨_,_,K₀,hK₀,hCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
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
  let δ := (2*B₀*C)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let U := min U₁ (min U₂ (min U₃ (min 1 (min (1/(2*K₀)) (δ^(1/z))))))
  have hU : 0 < U := lt_min hU₁ (lt_min hU₂ (lt_min hU₃
    (lt_min one_pos (lt_min (by positivity) (Real.rpow_pos_of_pos hδ _)))))
  have hU₁' : U ≤ U₁ := min_le_left _ _
  have hU₂' : U ≤ U₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hU₃' : U ≤ U₃ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hUrest : U ≤ min 1 (min (1/(2*K₀)) (δ^(1/z))) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨U,hU,C,hC,B₀⁻¹/2,by positivity,?_⟩
  intro uIn huIn V0 hV0
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hu₁ : uIn ∈ Ioo (-U₁) 0 := ⟨(neg_le_neg hU₁').trans_lt huIn.1,huIn.2⟩
  have hu₂ : uIn ∈ Ico (-U₂) 0 := ⟨(neg_le_neg hU₂').trans huIn.1.le,huIn.2⟩
  have hu₃ : uIn ∈ Ico (-U₃) 0 := ⟨(neg_le_neg hU₃').trans huIn.1.le,huIn.2⟩
  have huOne : |uIn| ≤ 1 := huAbs.trans (hUrest.trans (min_le_left _ _))
  have huK : |uIn| ≤ 1/(2*K₀) :=
    huAbs.trans ((hUrest.trans (min_le_right _ _)).trans (min_le_left _ _))
  obtain ⟨e₁,he₁,H₁'⟩ := H₁ uIn hu₁ V0 hV0
  refine ⟨min e₁ e,lt_min he₁ he,?_⟩
  intro κ Ωb rb φb hBg hBgPos hCenter hCurve eps hε c T v V b m S
  have hε₁ : eps ∈ Ioo (0:ℝ) e₁ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hε₂ : eps ≤ e := hε.2.le.trans (min_le_right _ _)
  have hε16 := hε₂.trans he16
  have hn1 : 1 ≤ n := by omega
  have hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := b0c_sq_eq n hn
  have hcε : cEps c eps ≠ 0 := mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hRP,hG,τ,_,Ωc,rc,φc,hMix,d,hMax,
    _,_,_,_,hQ,hS₁,hRows,_⟩ := H₁' κ Ωb rb φb hBg hBgPos hCenter eps hε₁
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
  refine ⟨vStar,hvStar,O,R,P,G,hO,hRP,hG,d,hMax,hLowerPolygon,hFinal.1,
    I,E,Ω,r,φ,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,hOutgoing,
    (fun _ _ => ⟨rfl,rfl,rfl⟩),hFinal.2.1,?_,hFinal.2.2⟩
  intro p hp
  let Q := |p.1|^(b+2)+|p.2|^m
  have hpNeg := hp.2.1.trans_lt hT
  have hpU : |p.1| ≤ U := by rw [abs_of_neg hpNeg]; linarith only [hp.1,huIn.1]
  have hpδ : |p.1|^z ≤ δ := calc
    _ ≤ (δ^(1/z))^z := Real.rpow_le_rpow (abs_nonneg _) (hpU.trans
      ((hUrest.trans (min_le_right _ _)).trans (min_le_right _ _))) hz.le
    _ = δ := by rw [← Real.rpow_mul hδ.le,one_div_mul_cancel hz.ne',Real.rpow_one]
  have hSmall : C*|p.1|^z ≤ B₀⁻¹/2 := calc
    _ ≤ C*δ := mul_le_mul_of_nonneg_left hpδ hC.le
    _ = _ := by dsimp [δ]; field_simp
  have hApprox := (hComparison c eps uIn V0 hc hε.1 hε16 hu₃ hu.le hV0.1.le I E
    hBgSol hBgCentre hr hΩ).2.2 p hp
  have hLower : B₀⁻¹*Q ≤ stripDvRA Λ b T
      (fun w => E.OmegaEpsSq (T,w)/partialV E.domainEps E.radiusEps (T,w))
      (fun w => partialV E.domain E.radius (T,w)) p := hApprox.2.2.1
  have hError := (hFinal.2.2 p hp).2.2.2.2.2.2
  rw [add_comm] at hError
  have hError' := hError.trans (mul_le_mul_of_nonneg_right hSmall
    (show 0 ≤ Q by dsimp [Q]; positivity))
  have hRadius : B₀⁻¹/2*Q ≤ partialV S r p := by
    linarith only [hLower,(abs_le.mp hError').1]
  have hTLe : |T| ≤ |p.1| := by rw [abs_of_neg hT,abs_of_neg hpNeg]; exact neg_le_neg hp.2.1
  have hQ : |p.1|^(c^2+2) ≤ Q :=
    (strip2Z0_sourcePower hn hc hε.1 hε16 hTLe (hpU.trans
      (hUrest.trans (min_le_left _ _))) 2).1.trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  exact (mul_le_mul_of_nonneg_left hQ (by positivity)).trans hRadius

end CriticalCollapse.BnChainA
