module

public import CriticalCollapse.Proofs.RrChainA.ClippedFifthStep
public import CriticalCollapse.Proofs.RrChainA.ClippedFifthClosure
public import CriticalCollapse.Proofs.RrChainA.ClippedScalarCentreJets
public import CriticalCollapse.Proofs.RrChainA.ImprovedConeFlux
public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource
public import CriticalCollapse.Proofs.Ria279.ImprovedForcing
public import CriticalCollapse.Proofs.Ria279.FifthWeightedAlgebra
public import CriticalCollapse.Proofs.Rij276.WeightedWave
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.Prio7
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Rrx294 GammaCe MiscBGB
open RrChainA Rij276 Riabc272

private theorem improvedScalarForcingAt {G : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    {c C : ℝ} {p : ℝ × ℝ} (hp : p ∈ D0) (hc : |c| ≤ 1) (hC : 0 ≤ C)
    (hr : r p ≤ p.2-p.1) (hdiag : p.1 = p.2 → r p = 0)
    (hV : |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hU : |partialU G r p+1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hR : |r p-radius p| ≤ C*(r p)^3*(|p.1|/|p.2|)^(c^2)) :
    |scalarForcing G r c p| ≤ 4*C*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := by
  by_cases hlt : p.1 < p.2
  · have hReference := (garfExact_radius_sign hp).2.1.mpr hlt
    have hCompare : r p ≤ 2*radius p := by dsimp [radius]; linarith only [hr]
    have hb := riaEs_background_weights hc hp
    have hF := improvedForcing_scalar hReference hCompare hC
      (Real.rpow_nonneg (show 0 ≤ |p.1|/|p.2| by positivity) _) hR hU hV
      (hb.1.trans hb.2.2) hb.2.1
    have hKernel := (riaEs_kernel_algebra (d := c^2)
      (abs_pos.mpr (hp.1.trans_lt hp.2).ne) (abs_pos.mpr hp.2.ne)).1
    rw [abs_mul] at hF
    change |scalarForcing G r c p| ≤ _ at hF
    calc
      _ ≤ 4*C*(r p)^2*((|p.1|/|p.2|)^(c^2)*(|p.1| * |p.2|)^(-(1:ℝ)/2)) := by
        convert hF using 1; ring
      _ = _ := by rw [hKernel]
  · have hEq := le_antisymm hp.1 (le_of_not_gt hlt)
    have hr0 := hdiag hEq
    have hV0 : partialV G r p-1/2 = 0 := abs_nonpos_iff.mp (by simpa [hr0] using hV)
    have hU0 : partialU G r p+1/2 = 0 := abs_nonpos_iff.mp (by simpa [hr0] using hU)
    have hR0 : radius p = 0 := by simp [radius,hEq]
    have hVeq := sub_eq_zero.mp hV0
    have hUeq : partialU G r p = -(1/2) := by linarith only [hU0]
    simp [scalarForcing,hr0,hR0,hVeq,hUeq]

private theorem improvedWeight_expand {d : ℝ} (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    improvedWeight d r p = (r p)^5*(|p.1|^(2*d-1)*|p.2|^(-2*d-1)) := by
  unfold improvedWeight
  rw [mul_pow, ← Real.rpow_natCast (|p.1|^(d-1/2)) 2,
    ← Real.rpow_natCast (|p.2|^(-d-1/2)) 2,
    ← Real.rpow_mul (abs_nonneg (p.1)), ← Real.rpow_mul (abs_nonneg (p.2))]
  norm_num only [Nat.cast_ofNat]
  rw [show (d-1/2)*(2:ℝ) = 2*d-1 by ring, show (-d-1/2)*(2:ℝ) = -2*d-1 by ring]

private theorem cubicScalarOfClippedEnergy {G : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u v a R E Z : ℝ} (hG : UniqueDiffOn ℝ G) (hf : ContDiffOn ℝ 2 f G)
    (huv : u ≤ v) (hua : u ≤ a) (hR : 0 ≤ R) (hE : 0 ≤ E) (hZ : 0 ≤ Z)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ G) (hz : f (u,u) = 0)
    (hgap : v-u ≤ 4*R)
    (henergy : clippedEnergy7 G f u v a ≤ E*R^5*Z^2) :
    |f (u,v)| ≤ 2*Real.sqrt E*R^3*Z := by
  have hc : ContinuousOn (fun t => partialV G f (u,t)) (Icc u v) :=
    ((contDiffOn_partialV (n := 1) hf hG).continuousOn).comp (by fun_prop) hseg
  have hi := Energy2.integral_partialV_segment hG (hf.of_le (by norm_num))
    (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hseg)
  rw [hz,sub_zero] at hi
  have hs := interval_schwarz huv (f := fun _ => (1:ℝ))
    (g := fun t => partialV G f (u,t)) continuousOn_const hc
  simp only [one_mul,one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one] at hs
  rw [hi] at hs
  have hflux : (∫ t in u..v, (partialV G f (u,t))^2) ≤ clippedEnergy7 G f u v a :=
    le_add_of_nonneg_right (intervalIntegral.integral_nonneg (le_min huv hua) (fun _ _ => sq_nonneg _))
  have hb := mul_le_mul_of_nonneg_left (hflux.trans henergy) (sub_nonneg.mpr huv)
  have hw := mul_le_mul_of_nonneg_right hgap (show 0 ≤ E*R^5*Z^2 by positivity)
  have hn : 0 ≤ 2*Real.sqrt E*R^3*Z := by positivity
  have heq : (2*Real.sqrt E*R^3*Z)^2 = 4*R*(E*R^5*Z^2) := by
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hE]
    ring
  nlinarith only [hs,hb,hw,hn,heq,sq_abs (f (u,v)),abs_nonneg (f (u,v))]

/-- R63B-4 K4a (RR-63B-STEPS §5.2). The sharpened forcing and the
fifth-power clipped energy estimate and the cubic scalar value bound
from K4b and the weighted mixed estimate hold on one prescribed Region I
development, including its centre and the initial cone. -/
theorem r63b4_constructedImprovedScalarEnergy {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n:ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      (∀ v, (a,v) ∈ G →
        D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      ∀ p ∈ G,
        let r := D.radiusEps
        let f := fun q => D.phiEps q - phi ce q
        ((p.2-p.1)/4 ≤ r p ∧ 1/4 ≤ partialV G r p ∧ partialV G r p ≤ 3/4 ∧
          -(3/4) ≤ partialU G r p ∧ partialU G r p ≤ -(1/4) ∧
          r p ≤ |p.1| ∧ (r p)^2*(|p.1|/|p.2|)^(ce^2) ≤ 1 ∧
          B⁻¹*(|p.1|/|p.2|)^(ce^2) ≤ D.OmegaEpsSq p ∧
          D.OmegaEpsSq p ≤ B*(|p.1|/|p.2|)^(ce^2)) ∧
        |scalarForcing G r ce p| ≤ B*(r p)^2*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)) ∧
        clippedEnergy7 G f p.1 p.2 a ≤ B*improvedWeight (ce^2) r p ∧
        |f p| ≤ B*(r p)^3*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)) ∧
        (p.1 < p.2 → |partialU G (partialV G (weightedScalar r D.phiEps ce)) p| ≤
          (7*B+8*|Λ| *B^2)*r p*Real.sqrt (r p)*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2))) := by
  obtain ⟨C,hC,UR,hUR,eR,heR,heCap,HR⟩ := r63b3_source hn hΛ
  obtain ⟨UB,hUB,eB,heB,_,HB⟩ := r63b1_source hn hΛ
  obtain ⟨UJ,hUJ,eJ,heJ,_,HJ⟩ := r63b4_clippedScalarCentreJets hn hΛ
  obtain ⟨F,hF,UF,hUF,eF,heF,he16,HF⟩ := r63b4_improvedConeFluxWeight hn hΛ
  let M := 1+64*C
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₁ : 1 ≤ M := by dsimp [M]; linarith only [hC]
  obtain ⟨_,_,US,hUS,hUS1,HS⟩ := r63b3_clippedUniform hn hΛ hM.le (F := 0) le_rfl
  let U := min (min UR UB) (min (min UJ UF) (min US (1/2)))
  let e := min (min eR eB) (min eJ eF)
  let A := F+128*M^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let B := 4*M+2*A+2*Real.sqrt (2*A)
  refine ⟨B,by dsimp [B]; positivity,U,lt_min (lt_min hUR hUB)
    (lt_min (lt_min hUJ hUF) (lt_min hUS (by norm_num))),e,
    lt_min (lt_min heR heB) (lt_min heJ heF),
    ((min_le_left _ _).trans (min_le_left _ _)).trans heCap,?_⟩
  intro c hc uIn hu eps he a G ce
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hE : eps < e := he.2.trans_le (min_le_left _ _)
  have heps1 := he.2.trans_le (min_le_right e (eps1 uIn))
  have hu1 : -1 < uIn := by
    have hh := huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [abs_of_neg hu.2] at hh
    linarith only [hh]
  have hIn := ((bn01_between_iff hu.2 hu1 he.1).2 heps1).1
  have hUF' := huAbs.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have heF' := hE.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have heps16 := heF'.le.trans he16
  have ha := uEps_neg he.1
  obtain ⟨Ω,r,φ,hs,hd,hCone,H⟩ := HR c hc uIn hu.2
    (huAbs.trans ((min_le_left _ _).trans (min_le_left _ _))) eps he.1
    (hE.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hIn
  obtain ⟨D0bg,hDB,hdB,_,hrB,hφB,_⟩ := HB c hc uIn hu.2
    (huAbs.trans ((min_le_left _ _).trans (min_le_right _ _))) eps he.1
    (hE.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hIn
  let top := epsilonSeam c Λ eps
  have hConePoint (v : ℝ) (hv : v ∈ Icc a top) : (a,v) ∈ G :=
    ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  let D : NonCollapsingSolutionData a top eps Λ := { D0bg with
    domainEps := G
    OmegaEpsSq := Ω
    radiusEps := r
    phiEps := φ
    solutionEps := hs
    coneEps := hConePoint
    radius_data := fun v hv => (hCone v (hConePoint v hv)).1.trans (hrB (D0bg.cone v hv)).symm
    scalar_data := fun v hv => (hCone v (hConePoint v hv)).2.trans
      (congrArg (fun x => (1-eps)*x) (hφB (D0bg.cone v hv)).symm)
    OmegaEps_vertex := (hd.2 _ (hConePoint a ⟨le_rfl,D0bg.hab.le⟩) rfl).2.2.2.2.1
  }
  let K := curveCoeffEps c Λ eps
  have hparam : (ce^2,K) ∈ campaignParameters n Λ :=
    r63b3srcClipped_epsParameters8 hn hΛ hc he.1.le heps16
  obtain ⟨hceLo,hceHi,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hceLo])
  have hceAbs : |ce| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg ce) zero_le_one,sq_abs,one_pow]
    exact hceHi.le
  have hGk : G ⊆ regionK (ce^2) K uIn := r63b3srcClipped_epsRegion8 hce ha
  have hG0 := hGk.trans (regionK_subset_D0 hK)
  have hsmall (p : ℝ × ℝ) (hp : p ∈ G) :
      M*|p.1|^2*(|p.1|/|p.2|)^(ce^2) ≤ 1/64 := by
    have hle : |p.1| ≤ US := by
      rw [abs_of_neg (hGk hp).2.1]
      have hh := huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [abs_of_neg hu.2] at hh
      exact (neg_le_neg hp.1).trans hh
    have hbound := ((HS _ _ hparam).2.2.2.2.1 _ (abs_pos.mpr (hGk hp).2.1.ne) hle).2.1
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left (riaEs_region_weight (sq_nonneg ce) hK (hGk hp)) hM.le).trans hbound
  have hRows (p : ℝ × ℝ) (hp : p ∈ G) :
      let X := (|p.1|/|p.2|)^(ce^2)
      (p.2-p.1)/4 ≤ r p ∧ r p ≤ p.2-p.1 ∧
      |partialV G r p-1/2| ≤ M*(r p)^2*X ∧
      |partialU G r p+1/2| ≤ M*(r p)^2*X ∧
      |r p-radius p| ≤ M*(r p)^3*X := by
    intro X
    obtain ⟨_,_,_,_,_,hLo,hHi,_,_,_,_,_,_,hV,_,hU,hErr,_⟩ := H p hp
    have hg := sub_nonneg.mpr (hG0 hp).1
    have hr := (hd.1 p hp).1
    have hgap : p.2-p.1 ≤ 4*r p := by linarith only [hLo]
    have hsq := pow_le_pow_left₀ hg hgap 2
    have hcube := pow_le_pow_left₀ hg hgap 3
    have hs₂ : C*((p.2-p.1)^2*X) ≤ M*(r p)^2*X := by
      calc
        _ ≤ C*((4*r p)^2*X) := by gcongr
        _ ≤ _ := by dsimp only [M]; nlinarith only [show 0 ≤ C*(r p)^2*X by positivity,
          show 0 ≤ (r p)^2*X by positivity]
    have hs₃ : C*((p.2-p.1)^3*X) ≤ M*(r p)^3*X := by
      calc
        _ ≤ C*((4*r p)^3*X) := by gcongr
        _ ≤ _ := by dsimp only [M]; nlinarith only [show 0 ≤ (r p)^3*X by positivity]
    exact ⟨hLo,by linarith only [hg,hHi],hV.trans hs₂,
      (hU.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le)).trans hs₂,
      (by simpa only [radius] using
        (hErr.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le)).trans hs₃)⟩
  have hRsmall (p : ℝ × ℝ) (hp : p ∈ G) :
      M*(r p)^2*(|p.1|/|p.2|)^(ce^2) ≤ 1/64 := by
    have hR : r p ≤ |p.1| := by
      rw [abs_of_neg (hGk hp).2.1]
      linarith only [(hRows p hp).2.1,(hG0 hp).2]
    have hsquare := pow_le_pow_left₀ (hd.1 p hp).1 hR 2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare hM.le)
      (Real.rpow_nonneg (by positivity) _)).trans (hsmall p hp)
  have hForcing (p : ℝ × ℝ) (hp : p ∈ G) := improvedScalarForcingAt
    (hG0 hp) hceAbs hM.le (hRows p hp).2.1 ((hd.1 p hp).2.mpr)
    (hRows p hp).2.2.1 (hRows p hp).2.2.2.1 (hRows p hp).2.2.2.2
  have hSol := LocRi191.gtContU_solution_two hs
  let f := fun q => φ q-phi ce q
  have hf : ContDiffOn ℝ 3 f G := hs.2.2.2.2.1.sub (((garfExact_smooth ce).2.of_le (by norm_num)).mono hG0)
  have hJets := HJ c hc uIn hu.2
    (huAbs.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    eps he.1 (hE.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hIn Ω r φ hs hd
  have hPast (p : ℝ × ℝ) (hp : p ∈ G) : clippedDelta7 p.1 p.2 a ⊆ G :=
    fun _ hq => r63b3srcClipped_epsContainment7 ha hp hq
  have hBP := (r63b3_regionIEps_compactPast (uIn := uIn) (c := c) (Λ := Λ)
    (eps := eps) ha).2
  have hFlux (q : ℝ × ℝ) (hq : q ∈ G) :
      (∫ t in min q.2 a..q.2, (partialV G f (min q.2 a,t))^2) ≤
        F*improvedWeight (ce^2) r q := by
    rw [improvedWeight_expand]
    simpa only [mul_assoc] using
      HF c eps uIn top hc he.1 heF'.le hu.2 hUF' D hDB hdB hG0 q hq
        (hBP.1 hq).2.2.2 (r q) (hRows q hq).1
  refine ⟨D,hDB,rfl,hdB,hd,hCone,?_⟩
  intro p hp r' f'
  change ((p.2-p.1)/4 ≤ r p ∧ 1/4 ≤ partialV G r p ∧ partialV G r p ≤ 3/4 ∧
      -(3/4) ≤ partialU G r p ∧ partialU G r p ≤ -(1/4) ∧
      r p ≤ |p.1| ∧ (r p)^2*(|p.1|/|p.2|)^(ce^2) ≤ 1 ∧
      B⁻¹*(|p.1|/|p.2|)^(ce^2) ≤ Ω p ∧ Ω p ≤ B*(|p.1|/|p.2|)^(ce^2)) ∧
    |scalarForcing G r ce p| ≤ _ ∧ clippedEnergy7 G f p.1 p.2 a ≤ B*improvedWeight (ce^2) r p ∧
    |f p| ≤ B*(r p)^3*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)) ∧
    (p.1 < p.2 → |partialU G (partialV G (weightedScalar r φ ce)) p| ≤
      (7*B+8*|Λ| *B^2)*r p*Real.sqrt (r p)*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)))
  have hB₁ : 4*M ≤ B := by dsimp only [B]; linarith only [hA,Real.sqrt_nonneg (2*A)]
  have hB₂ : 2*A ≤ B := by dsimp only [B]; linarith only [hM,Real.sqrt_nonneg (2*A)]
  have hB₃ : 2*Real.sqrt (2*A) ≤ B := by dsimp only [B]; linarith only [hM,hA]
  have hWroot : 0 ≤ improvedWeight (ce^2) r p := by unfold improvedWeight; positivity [(hd.1 p hp).1]
  have hEnergy : clippedEnergy7 G f p.1 p.2 a ≤ 2*A*improvedWeight (ce^2) r p := by
    refine r63b4_closeClippedFifthEnergy (r := r) (f := f)
      (hG0 hp).1 hp.2.1 (hG0 hp).2 (by linarith only [hceLo]) hA hs.2.1 hf (hPast p hp)
      (fun t ht => hJets t (hPast p hp ⟨ht.1,le_min le_rfl (ht.2.trans (min_le_right _ _)),ht.2.trans (min_le_left _ _)⟩))
      (fun q hq => (hRows q (hPast p hp hq)).1) ?_
    intro N hN hBootstrap q hq hqLT
    have hqG := hPast p hp hq
    have hW : 0 ≤ improvedWeight (ce^2) r q := by unfold improvedWeight; positivity [(hd.1 q hqG).1]
    by_cases hqa : q.1 < a
    · have hSub : clippedDelta7 q.1 q.2 a ⊆ clippedDelta7 p.1 p.2 a :=
        fun w hw => ⟨hq.1.trans hw.1,hw.2.1,hw.2.2.trans hq.2.2⟩
      have hstep := r63b4_clippedFifthEnergyStep (C := M) (M := N) hqLT hqa (hG0 hqG).2
        (by linarith only [hceLo]) hM.le hN hSol hd hG0 (hPast q hqG)
        (by linarith only [(hRows q hqG).1]) (hRsmall q hqG) (by
          intro w hw
          have hwG := hPast q hqG hw
          exact ⟨by linarith only [(H w hwG).2.2.2.1],
            by linarith only [(abs_le.mp (hRows w hwG).2.2.2.1).2,hRsmall w hwG]⟩)
        (fun w hw => (hRows w (hPast q hqG hw)).2.2.1)
        (fun w hw => (hRows w (hPast q hqG hw)).2.2.2.1)
        (fun w hw => hForcing w (hPast q hqG hw))
        (fun w hw => hBootstrap w (hSub hw))
      calc
        _ ≤ F*improvedWeight (ce^2) r q + (128*M^2+N/2)*improvedWeight (ce^2) r q :=
          hstep.trans (add_le_add_left (hFlux q hqG) _)
        _ = _ := by dsimp only [A]; ring
    · have heq := le_antisymm hqG.2.1 (le_of_not_gt hqa)
      have hmin : min q.2 a = q.1 := by
        rw [← heq, min_eq_right hqLT.le]
      have hEq : clippedEnergy7 G f q.1 q.2 a =
          ∫ t in min q.2 a..q.2, (partialV G f (min q.2 a,t))^2 := by
        simp [clippedEnergy7,hmin]
      rw [hEq]
      exact (hFlux q hqG).trans (mul_le_mul_of_nonneg_right
        (by dsimp [A]; nlinarith only [sq_nonneg M,hN]) hW)

  have huv := (hG0 hp).1
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ G :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hz : f (p.1,p.1) = 0 := by
    dsimp only [f]
    rw [(hd.2 _ (hseg p.1 ⟨le_rfl,huv⟩) rfl).2.1,
      (garfExact_centre ce p.1 (huv.trans_lt (hG0 hp).2)).2.2.2.1]
    simp [phiCenterLog,ce]
  let Z := |p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)
  have hr := (hd.1 p hp).1
  have hVal := cubicScalarOfClippedEnergy (E := 2*A) hs.2.1 (hf.of_le (by norm_num))
    huv hp.2.1 hr (by positivity)
    (show 0 ≤ Z by dsimp [Z]; positivity) hseg hz
    (show p.2-p.1 ≤ 4*r p by linarith only [(hRows p hp).1])
    (by simpa only [improvedWeight,Z,mul_assoc] using hEnergy)
  have hForcingB : |scalarForcing G r ce p| ≤ B*(r p)^2*Z :=
    (hForcing p hp).trans (by gcongr)
  have hValueB : |f p| ≤ B*(r p)^3*Z := hVal.trans (by gcongr)
  have hV := abs_le.mp ((hRows p hp).2.2.1.trans (hRsmall p hp))
  have hU := abs_le.mp ((hRows p hp).2.2.2.1.trans (hRsmall p hp))
  have hvLo : 1/4 ≤ partialV G r p := by linarith only [hV.1]
  have hvHi : partialV G r p ≤ 3/4 := by linarith only [hV.2]
  have huLo : -(3/4) ≤ partialU G r p := by linarith only [hU.1]
  have huHi : partialU G r p ≤ -(1/4) := by linarith only [hU.2]
  have hrv : |partialV G r p| ≤ 3/4 := abs_le.mpr ⟨by linarith only [hvLo],hvHi⟩
  have hru : |partialU G r p| ≤ 3/4 := abs_le.mpr ⟨huLo,by linarith only [huHi]⟩
  let X := (|p.1|/|p.2|)^(ce^2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hsmallR : (r p)^2*X ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hM₁ (show 0 ≤ (r p)^2*X by positivity)
    have hh := hRsmall p hp
    change M*(r p)^2*X ≤ 1/64 at hh
    nlinarith only [h,hh]
  have hRadU : r p ≤ |p.1| := by
    rw [abs_of_neg (hGk hp).2.1]
    linarith only [(hRows p hp).2.1,(hG0 hp).2]
  have hCB : C ≤ B := by dsimp only [M] at hB₁; linarith only [hC,hB₁]
  have hB : 0 ≤ B := hC.le.trans hCB
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hΩlo,hΩhi,_⟩ := H p hp
  have hΩB : Ω p ≤ B*X := hΩhi.trans (mul_le_mul_of_nonneg_right hCB hX)
  have hΩLower : B⁻¹*X ≤ Ω p :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ hC hCB) hX).trans hΩlo
  refine ⟨⟨(hRows p hp).1,hvLo,hvHi,huLo,huHi,hRadU,hsmallR,hΩLower,hΩB⟩,
    hForcingB,hEnergy.trans (mul_le_mul_of_nonneg_right hB₂ hWroot),hValueB,?_⟩
  intro hlt
  have hR : 0 < r p := lt_of_le_of_ne hr (fun h => hlt.ne ((hd.1 p hp).2.mp h.symm))
  exact c2phiE_weighted_algebra hR (Real.sqrt_pos.mpr hR) (Real.sq_sqrt hr)
    hB (by dsimp [Z]; positivity) hX (hSol.2.2.2.2.2.1 p hp).le hΩB hsmallR
    (hForcingB.trans (by gcongr; linarith only [hB]))
    (hValueB.trans (by gcongr; linarith only [hB])) hru hrv
    (rr63aC1_weightedWave hSol hG0 hp hlt hR)

end CriticalCollapse.Prio7
