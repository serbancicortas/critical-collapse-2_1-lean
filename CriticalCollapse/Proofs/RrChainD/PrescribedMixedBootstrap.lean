module

public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness

public import CriticalCollapse.Proofs.RrChainD.BootstrapApproximateData
public import CriticalCollapse.Proofs.RrChainD.StandingSecondStripIncomingBounds
public import CriticalCollapse.Proofs.RrChainD.MixedIncomingIdentification
public import CriticalCollapse.Proofs.RrChainC.StripMixedDispersion
public import CriticalCollapse.Proofs.RrChainC.StripWidthInputs
public import CriticalCollapse.Proofs.RrChainC.StripOutgoingScalar
public import CriticalCollapse.Proofs.RrChainC.StripConeIdentification

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set Elem NCData Rrx294 GammaCe RrChainA RrChainC Geom LocRi191 Gcc258 DoubleNull B0 B0x287

/-- STRIP2-CLOSE §§2.1–2.10. For the prescribed mixed development,
the first-strip construction supplies all four incoming rows and
covers the whole mixed past up to the seam. The outgoing rows and
approximate coefficients come from the source cone in the physical
chart. The strip bootstrap closes on this same development. -/
theorem strip2G_sourceBootstrap_onPrescribedMixed {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧ ∃ C > 0, ∃ C_N > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ,
      0 < eps → eps ≤ epsB → eps < eps1 uIn → uIn < uEps eps →
      ∀ V0 > (0 : ℝ),
      ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω₀ r₀ φ₀ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω₀) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r₀ (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ₀ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r₀ (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ω₀ r₀ (u,b0VGamma n u) = 0 ∧
          φ₀ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) r₀ (u,b0VGamma n u) /
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
      ∀ (I : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData I (epsilonSeam (b0c n) Λ eps) (epsilonVSeam n (b0c n) Λ eps) V0),
      let c := b0c n
      let t := uEps eps
      let v := epsilonSeam c Λ eps
      let V := epsilonVSeam n c Λ eps
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S I.OmegaSq I.radius I.phi →
      HasCenterData S (phiCenterLog c) I.OmegaSq I.radius I.phi →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A I.OmegaSq I.radius I.phi →
      (∀ z ∈ Icc V 0, z < 0 → E.radius (t,z) = I.radius (Eiib299.chartW n (t,z))) →
      (∀ z ∈ Icc V 0, z < 0 → E.phi (t,z) = I.phi (Eiib299.chartW n (t,z))) →
      (∀ z ∈ Icc V 0, z < 0 →
        E.OmegaSq (t,z) = (2*(n : ℝ)*|z|^(2*(n : ℝ)-1))*I.OmegaSq (Eiib299.chartW n (t,z))) →
      ∀ {X η : ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
        {Ωc rc φc : ℝ × ℝ → ℝ},
      let aCentre := phiCenterLog (cEps c eps)
      MixedData 3 Λ uIn t X η aCentre XL Ωc rc φc →
      ∀ (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
        centerLine aCentre (fun p => Real.exp (mixedDatum t aCentre XL p).2.1)
          (fun p => (mixedDatum t aCentre XL p).1)
          (fun p => (mixedDatum t aCentre XL p).2.2)),
      IsMaximalBackwardDevelopment d →
      ∀ {ξ ξi : ℝ → ℝ},
      t < v → ξ V = v → ξ 0 ≤ X →
      IsIncrDiffeoOn 4 ξ ξi (Icc V 0) (Icc (ξ V) (ξ 0)) →
      (∀ w ∈ Icc t v,
        d.radius (t,w) = r₀ (t,b0Vchart n w) ∧
        d.scalar (t,w) = (1-eps)*φ₀ (t,b0Vchart n w)) →
      let map := fun p : ℝ × ℝ => (p.1,ξ p.2)
      let Ω := fun p : ℝ × ℝ => d.lapse (map p)*derivWithin ξ (Icc V 0) p.2
      let R := d.radius ∘ map
      let P := d.scalar ∘ map
      (∀ z ∈ Icc V 0, R (t,z) = E.radius (t,z)) →
      (∀ z ∈ Icc V 0, P (t,z) = (1-eps)*E.phi (t,z)) →
      Ω (t,V) = E.OmegaEpsSq (t,V) →
      let B := strip2 uIn t V
      let b := (cEps c eps)^2
      let m := (2*(n : ℝ)-1)*(1-eps)^2
      let gEnd := fun z => E.OmegaEpsSq (t,z)/partialV E.domainEps E.radiusEps (t,z)
      let rVEnd := fun z => partialV E.domain E.radius (t,z)
      let ψ := stripPsi t V P
      let f := partialU B ψ
      let g := partialV B ψ
      B ⊆ map ⁻¹' d.domain ∧ IsDoubleNullSolution 3 Λ B Ω R P ∧
      (∀ u ∈ Icc uIn t,
        |partialU B P (u,V)| ≤ C_N*|u|^(-1 : ℝ) ∧
        |R (u,V)-|u|/2| ≤ C_N*|u|^(c^2+2) ∧
        |partialU B R (u,V)+1/2| ≤ C_N*|u|^2) ∧
      ∀ p ∈ B,
        let γ := Ω p/partialV B R p
        0 < R p ∧ 0 < γ ∧ 0 < partialV B R p ∧
        ((∫ z in V..p.2, g (p.1,z)^2) +
          (∫ s in p.1..t, ∫ z in V..p.2, |s|⁻¹ * g (s,z)^2) ≤
            C*|p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2)-2*eta)) ∧
        ((∫ s in p.1..t, |s|^(c^2)*f (s,p.2)^2) ≤
            C*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta)) ∧
        abs (|p.1|^b/γ - stripInvGammaWeight Λ b t gEnd p) ≤
          C*|p.1|^(2-c^2*(c^2+1)-eta)*(|p.2|^m+|p.1|^(b+2)) ∧
        |partialV B R p-stripDvRA Λ b t gEnd rVEnd p| ≤
          C*|p.1|^(2-c^2*(c^2+1)-eta)*(|p.2|^m+|p.1|^(b+2)) := by
  obtain ⟨K,hK,eW,heW,heW16,HW⟩ := strip2B_widthInputs hn hΛ
  obtain ⟨UA,hUA,_,CA,hCA,HA⟩ := strip2G_bootstrapApproximateData hn hΛ
  obtain ⟨UN,hUN,_,eN,heN,heN16,CN,hCN,HN⟩ := strip2G_standingIncomingBounds hn hΛ
  obtain ⟨UO,hUO,CO,hCO,HO⟩ := strip2B_outgoingScalar_of_curveData n hn Λ hΛ A hA
  let CA' := max CA (max 1 CN)
  have hCA' : 1 ≤ CA' := (le_max_left _ _).trans (le_max_right _ _)
  have hCAC : CA ≤ CA' := le_max_left _ _
  have hCNC : CN ≤ CA' := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C,hC,UB,hUB,hUB1,HB⟩ :=
    strip2B_mixedDispersion hn heta heta1 hΛ hK hCA'
      (B := K^(2*(n : ℝ))) (P := CA) (by positivity) hCN.le hCN.le hCO.le
  let U := min UB (min UA (min UN UO))
  let e := min eW (eN/2)
  have heW' : e ≤ eW := min_le_left _ _
  refine ⟨U,lt_min hUB (lt_min hUA (lt_min hUN hUO)),
    (min_le_left _ _).trans hUB1,e,lt_min heW (half_pos heN),
    heW'.trans heW16,C,hC,CN,hCN,?_⟩
  intro uIn huIn eps hε hεB hε1 hut V0 hV0 Ω₀ r₀ φ₀ hBG I E c t v V S
    hSol hCentre hCurve hRB hPB hOB X η XL Ωc rc φc aCentre hData d hMax ξ ξi
    hv hEq hTop hξ hTrace map Ω R P hRadius hScalarData hCorner B b m gEnd rVEnd ψ f g
  have hc := b0c_sq_eq n hn
  have cut {M : ℝ} (hM : U ≤ M) : uIn ∈ Ico (-M) 0 :=
    ⟨(neg_le_neg hM).trans huIn.1,huIn.2⟩
  have huA := cut ((min_le_right _ _).trans (min_le_left UA (min UN UO)))
  have huN := cut ((min_le_right _ _).trans ((min_le_right UA _).trans (min_le_left UN UO)))
  have huO := cut ((min_le_right _ _).trans ((min_le_right UA _).trans (min_le_right UN UO)))
  have hε16 := hεB.trans (heW'.trans heW16)
  have hεN : eps ∈ Ioo (0 : ℝ) (min eN (eps1 uIn)) :=
    ⟨hε,lt_min ((hεB.trans (min_le_right _ _)).trans_lt (half_lt_self heN)) hε1⟩
  have ht := uEps_neg hε
  have hV := (rrP_actualVSeamUnit I E hε).1
  have hvX : v ≤ X := by
    rw [← hEq]
    exact (hξ.strictMonoOn.monotoneOn ⟨le_rfl,hV.le⟩ ⟨hV.le,le_rfl⟩ hV.le).trans hTop
  obtain ⟨hCovered,hIncoming⟩ :=
    HN uIn huN V0 hV0 Ω₀ r₀ φ₀ hBG eps hεN X hvX XL hData d hMax hTrace
  have hKnown : kM uIn t X ∩ {p : ℝ × ℝ | p.2 ≤ ξ V} ⊆ d.domain := by
    intro p hp
    have hpv : p.2 ≤ v := by rw [← hEq]; exact hp.2
    exact hCovered ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hpv⟩
  let Sphys := B ∩ map ⁻¹' d.domain
  have hChart := strip2B_mixedChart d hut hV (hEq.symm ▸ hv) hTop hξ
  have hSub := Icc_subset_Icc (a₁ := V) (b₁ := (0 : ℝ)) le_rfl hV0.le
  have hRadiusEq (z : ℝ) (hz : z ∈ Icc V 0) : R (t,z) = E.radiusEps (t,z) :=
    (hRadius z hz).trans (E.radius_data z (hSub hz)).symm
  have hScalarEq (z : ℝ) (hz : z ∈ Icc V 0) : P (t,z) = E.phiEps (t,z) :=
    (hScalarData z hz).trans (E.scalar_data z (hSub hz)).symm
  have hLapseEq := strip2G_outgoingLapse_unique hV hChart.1 E.solutionEps hChart.2.2.2.1
    (fun z hz => E.coneEps z (hSub hz)) hRadiusEq hScalarEq
    (fun z hz => by rw [E.dRadius_eq (hSub hz)]; exact E.dRadius_pos z (hSub hz)) hCorner
  have hOut := strip2B_outgoingIdentification E hV hV0.le hChart.1 hChart.2.2.2.1
    (fun z hz => ⟨hLapseEq z hz,hRadiusEq z hz,hScalarEq z hz⟩)
  have hRead := strip2G_mixedIncomingIdentification d hut hV (hEq.symm ▸ hv) hTop hξ
  have hN (u : ℝ) (hu : (u,V) ∈ Sphys) :
      |partialU Sphys P (u,V)| ≤ CN*|u|^(-1 : ℝ) ∧
      |R (u,V)-|u|/2| ≤ CN*|u|^(c^2+2) ∧
      |partialU Sphys R (u,V)+1/2| ≤ CN*|u|^2 ∧
      |Real.log ((Ω (u,V)/partialV Sphys R (u,V))/
        stripGammaA Λ b t gEnd (u,V))| ≤ CN*|u|^(2-c^2*(c^2+1)) := by
    obtain ⟨hR,hRu,hFu,hγ⟩ := hRead u hu
    change R (u,V) = _ at hR
    change partialU Sphys R (u,V) = _ at hRu
    change partialU Sphys P (u,V) = _ at hFu
    change Ω (u,V)/partialV Sphys R (u,V) = _ at hγ
    rw [hEq] at hR hRu hFu hγ
    have hCornerMem : (t,V) ∈ Sphys := hChart.2.2.2.1 V ⟨le_rfl,hV.le⟩
    have hCornerγ := (hRead t hCornerMem).2.2.2
    rw [hEq] at hCornerγ
    rw [hR,hRu,hFu,hγ]
    exact hIncoming gEnd ((hOut V ⟨le_rfl,hV.le⟩).2.1.trans hCornerγ) u ⟨hu.1.1,hu.1.2.1⟩
  have hApx := HA c eps uIn V0 hc hε hε16 huA hut.le hV0.le I E hSol hCentre hRB hOB
  have hScalar := HO c hc uIn huO eps hε (hε16.trans (by norm_num)) hut.le
    V0 hV0.le I E hSol hCentre hCurve hPB
  obtain ⟨hT,hW,hW1,hwidth,hpower⟩ := HW hc hε (hεB.trans heW') I E
  have hTabs : -|t| = t := by rw [abs_of_neg ht,neg_neg]
  have hVabs : -|V| = V := by rw [abs_of_neg hV,neg_neg]
  obtain ⟨ha,_,hz,hd1,hd2⟩ := strip2B_sourceExponents (eta := eta) hn hc
  change c^2 = 1-(n : ℝ)⁻¹/2 at ha
  have hApprox (p : ℝ × ℝ) (hp : p ∈ B) :
      let w := |p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)
      w/CA' ≤ stripDvRA Λ b t gEnd rVEnd p ∧
      stripDvRA Λ b t gEnd rVEnd p ≤ CA'*w ∧
      |p.1|^(c^2)/(CA'*w) ≤ stripGammaA Λ b t gEnd p ∧
      stripGammaA Λ b t gEnd p ≤ CA'*|p.1|^(c^2)/w := by
    intro w
    obtain ⟨h1,h2,h3,h4⟩ := (hApx p hp).1
    have hw : 0 < w := add_pos_of_pos_of_nonneg
      (Real.rpow_pos_of_pos (abs_pos.mpr (hp.2.1.trans_lt ht).ne) _) (by positivity)
    refine ⟨(div_le_div_of_nonneg_left hw.le (one_pos.trans_le hCA) hCAC).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right hCAC hw.le),
      (div_le_div_of_nonneg_left (by positivity) (mul_pos (one_pos.trans_le hCA) hw)
        (mul_le_mul_of_nonneg_right hCAC hw.le)).trans h3,
      h4.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCAC (by positivity)) hw.le)⟩
  have hq : 2*((n : ℝ)-1)+1 = 2*(n : ℝ)-1 := by ring
  have hReady := @HB |t| uIn |V| b m X η
    hT (cut (min_le_left _ _)).1 hW hW1 (by dsimp only [b]; positivity) hwidth hpower
  rw [hTabs,hVabs] at hReady
  have hBoot := hReady hData d hMax (hEq.symm ▸ hv) hTop hξ hKnown (gEnd := gEnd) (rVEnd := rVEnd)
    (fun z hz => let h := hOut z hz; ⟨h.1,h.2.1,h.2.2.1⟩)
    (fun z hz => by rw [(hOut z hz).2.2.2]; simpa only [← ha] using hScalar z hz)
    (fun u hu => by
      obtain ⟨h1,h2,h3,h4⟩ := hN u hu
      refine ⟨h1,?_,h3.trans (mul_le_mul_of_nonneg_right hCNC (sq_nonneg _)),?_⟩
      · rw [← ha]
        exact h2.trans (mul_le_mul_of_nonneg_right hCNC (by positivity))
      · have hrho : (6*(n : ℝ)⁻¹-((n : ℝ)⁻¹)^2)/4 = 2-c^2*(c^2+1) := by rw [ha]; ring
        rw [hrho]
        exact h4)
    (fun p hp => by simpa only [hq,← ha] using hApprox p hp)
    (fun p hp => by simpa only [add_comm] using (hApx p hp).2)
  obtain ⟨hFull,hSolution,hDisp⟩ := hBoot
  refine ⟨hFull,hSolution,?_,?_⟩
  · intro u hu
    have hp : (u,V) ∈ B := ⟨hu.1,hu.2,le_rfl,hV.le⟩
    have hSub : B ⊆ Sphys := fun _ h => ⟨h,hFull h⟩
    have hp' := hSub hp
    have hRu := Model2.partialU_subset hSub hSolution.2.1 hp
      (hChart.1.2.2.2.1.differentiableOn (by norm_num) (u,V) hp')
    have hFu := Model2.partialU_subset hSub hSolution.2.1 hp
      (hChart.1.2.2.2.2.1.differentiableOn (by norm_num) (u,V) hp')
    rw [hRu,hFu]
    obtain ⟨h1,h2,h3,_⟩ := hN u hp'
    exact ⟨h1,h2,h3⟩
  · simpa only [← ha,hz,hd1,hd2] using hDisp

end CriticalCollapse.RrChainD
