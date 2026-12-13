module

public import CriticalCollapse.Proofs.RrChainC.FirstStripSourceIncomingRows
public import CriticalCollapse.Proofs.RrChainC.StripPrescribedConeFields
public import CriticalCollapse.Proofs.RrChainC.StripPrescribedSeam
public import CriticalCollapse.Proofs.RrChainC.StripSourceDispersion
public import CriticalCollapse.Proofs.EpsChainA.BackgroundTraces

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 B0x287 BnChainA DoubleNull Elem GammaCe Geom LocRi191 NCData Rrx294 RrChainA

/-- STRIP2-B, STRIP2-CLOSE §§2.1–2.10. On the actual prescribed
non-collapsing background the maximal mixed development covers the
closed second strip and satisfies all four corrected dispersion bounds.
The curve-data constant is fixed before all thresholds. -/
theorem strip2B_dispersionOnBackground (n : ℕ) (hn : 4 ≤ n) (Λ η A : ℝ)
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1/(4*(n : ℝ))) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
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
        ∃ (I : NonCollapsingInteriorData T eps Λ)
          (E : NonCollapsingExteriorData I v V V0) (Ω r φ : ℝ × ℝ → ℝ),
          I.domain = b0D uIn ∧ I.OmegaSq = paperLapse n Ωb ∧
          I.radius = (fun p => rb (toUV n p)) ∧ I.phi = (fun p => φb (toUV n p)) ∧
          E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
          (∀ w ∈ Icc V 0, Ω (T,w) = E.OmegaEpsSq (T,w) ∧
            r (T,w) = E.radiusEps (T,w) ∧ φ (T,w) = E.phiEps (T,w)) ∧
          IsDoubleNullSolution 3 Λ S Ω r φ ∧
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
  let U := min U₁ (min U₂ (min 1 (1/(2*K₀))))
  have hU : 0 < U := lt_min hU₁ (lt_min hU₂ (lt_min one_pos (by positivity)))
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn huIn V0 hV0
  have hu₁ : uIn ∈ Ioo (-U₁) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans_lt huIn.1,huIn.2⟩
  have hu₂ : uIn ∈ Ico (-U₂) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans huIn.1.le,huIn.2⟩
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huOne : |uIn| ≤ 1 :=
    huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huK : |uIn| ≤ 1/(2*K₀) :=
    huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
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
  exact ⟨I,E,Ω,r,φ,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,hOutgoing,hFinal.2.1,hFinal.2.2⟩

end CriticalCollapse.RrChainC
