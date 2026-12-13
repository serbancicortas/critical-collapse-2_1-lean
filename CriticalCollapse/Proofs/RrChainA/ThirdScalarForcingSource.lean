module

public import CriticalCollapse.Proofs.RrChainA.ThirdScalarForcingPointwise
public import CriticalCollapse.Proofs.RrChainA.ThirdRadiusFullSource
public import CriticalCollapse.Proofs.RrChainA.ScalarForcingDerivativeSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe RiEps

private theorem thirdScalar_of_bounds {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {Λ c C : ℝ}
    (hs : IsDoubleNullSolution 2 Λ G Ω r φ) (hG0 : G ⊆ D0)
    (hClose : G ⊆ closure (interior G)) (hc₀ : 1/2 ≤ c^2) (hcAbs : |c| ≤ 1)
    (hC : 1 ≤ C) {p : ℝ × ℝ} (hp : p ∈ G) (hpOff : p.1 < p.2)
    (hr : 0 < r p) (hrU : r p ≤ |p.1|) (hRref : 2*r p/3 ≤ radius p)
    {A B L R T F J W : ℝ}
    (hA : A ≤ C) (hB : B ≤ C) (hL : L ≤ C) (hR : R ≤ C)
    (hT : T ≤ C) (hF : F ≤ C) (hJ : J ≤ C) (hW : W ≤ C) :
    let X := (|p.1|/|p.2|)^(c^2)
    let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
    let f := fun q => φ q-phi c q
    let FD := scalarForcing G r c
    let K := 21*C+(|Λ|/2)*(15/4)*C
    let M := (|Λ|/2)*C
    let Q := (K+2*C+C^2)+(|Λ|/4)*(8*C^2+2*C^2*(C+1))+
      (C+4*C*(M+C+2)+2*C*(7*C+2*M*C+3*M+4))
    |p.1|^2*X ≤ 1 →
    |r p-radius p| ≤ C*min (r p^3*X) (r p^2*|p.1|) →
    |partialV G r p-1/2| ≤ C*r p^2*X →
    |partialU G r p+1/2| ≤ C*min (r p^2*X) (r p*|p.1|) →
    |partialU G r p| ≤ 1 →
    |partialV G r p| ≤ 3/4 →
    |partialV G (partialV G r) p| ≤ J*r p*X*|p.1|/|p.2| →
    |partialU G (partialV G (partialV G r)) p| ≤ J*X*|p.1|/|p.2| →
    |partialV G (partialV G (partialV G r)) p| ≤ A*(X*(|p.1|/|p.2|)^2) →
    Ω p ≤ R*X →
    |partialV G Ω p| ≤ L*X/|p.2| →
    |partialV G (partialV G Ω) p| ≤ B*X/|p.2|^2 →
    |FD p| ≤ T*(r p^2*Z) →
    |partialV G FD p| ≤ W*r p*X/|p.2| →
    |f p| ≤ T*min (r p^3*Z) (r p^2*Z*|p.2|) →
    |partialV G f p| ≤ T*(r p^2*Z) →
    |partialV G (partialV G f) p| ≤ F*r p*X/|p.2| →
    |partialV G (partialV G FD) p| ≤ (K+Q)*X*|p.1|/|p.2|^2 ∧
    |partialV G (partialV G (partialU G (partialV G
      (fun q => Real.sqrt (r q)*f q)))) p| ≤
      (K+Q)*X*|p.1|/(Real.sqrt (r p)*|p.2|^2) := by
  intro X Z f FD K M Q hSmall hRerr hRv hRu hRu₀ hRv₀ hr₂ hrU₂ hr₃ hΩ hΩ₁ hΩ₂
    hF₀ hF₁ hf₀ hf₁ hf₂
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hK : 0 ≤ K := by dsimp [K]; have := zero_le_one.trans hC; positivity
  have hQ : 0 ≤ Q := by dsimp [Q,M]; have := zero_le_one.trans hC; positivity
  obtain ⟨hh₁,hh₂⟩ := r63b4_thirdScalarForcingPointwise (C := C)
    hs hG0 hClose hc₀ hcAbs hC hp hpOff hr hrU hRref hSmall hRerr hRv hRu hRu₀ hRv₀
    (hr₂.trans (by gcongr)) (hrU₂.trans (by gcongr))
    (hr₃.trans (by rw [mul_assoc]; gcongr)) (hΩ.trans (by gcongr))
    (hΩ₁.trans (by gcongr)) (hΩ₂.trans (by gcongr))
    (hF₀.trans (by rw [mul_assoc]; gcongr)) (hF₁.trans (by gcongr))
    (hf₀.trans (by gcongr)) (hf₁.trans (by rw [mul_assoc]; gcongr)) (hf₂.trans (by gcongr))
  change |partialV G (partialV G FD) p| ≤ K*X*|p.1|/|p.2|^2 at hh₁
  change |partialV G (partialV G (partialU G (partialV G
    (fun q => Real.sqrt (r q)*f q)))) p| ≤ Q*X*|p.1|/(Real.sqrt (r p)*|p.2|^2) at hh₂
  exact ⟨hh₁.trans (by gcongr; exact le_add_of_nonneg_right hQ),
    hh₂.trans (by gcongr; exact le_add_of_nonneg_left hK)⟩

/-- R63B-4 K6a (RR-63B-STEPS L226) on the positive-radius part of the
prescribed C3 development. Exact-data uniqueness transfers the scalar,
radius and lapse estimates before applying the twice-commuted equation. -/
theorem r63b4_thirdScalarForcing_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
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
      ∀ p ∈ G, p.1 < p.2 →
        let X := (|p.1|/|p.2|)^(ce^2)
        let F := scalarForcing G D.radiusEps ce
        let f := fun q => D.phiEps q-phi ce q
        |partialV G (partialV G F) p| ≤ B*X* |p.1|/|p.2|^2 ∧
        |partialV G (partialV G (partialU G (partialV G
          (fun q => Real.sqrt (D.radiusEps q)*f q)))) p| ≤
          B*X* |p.1|/(Real.sqrt (D.radiusEps p)* |p.2|^2) := by
  obtain ⟨A,hA,UA,hUA,eA,heA,hecap,HA⟩ := r63b4_thirdRadius_source hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,_,HB⟩ := r63b4_secondLapseCrude_source hn hΛ
  obtain ⟨L,hL,UL,hUL,eL,heL,_,HL⟩ := r63b4_firstLapse_source hn hΛ
  obtain ⟨R,hR,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hΛ
  obtain ⟨T,hT,UT,hUT,eT,heT,_,HT⟩ := r63b4_improvedScalar_source hn hΛ
  obtain ⟨F,hF,UF,hUF,eF,heF,_,HF⟩ := r63b4_scalarSecondClosed_source hn hΛ
  obtain ⟨J,hJ,UJ,hUJ,eJ,heJ,_,HJ⟩ := r63b4_firstRadius_source hn hΛ
  obtain ⟨W,hW,UW,hUW,eW,heW,_,HW⟩ := r63b4_scalarForcingV_source hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform (C := 1) (F := 0) hn hΛ
    (by norm_num) le_rfl
  let Us := 1/(2*(1+R))
  let U := min UA (min UB (min UL (min UR (min UT (min UF (min UJ (min UW (min UG (min US Us)))))))))
  let e := min eA (min eB (min eL (min eR (min eT (min eF (min eJ eW))))))
  let C := 1+A+B+L+64*R+T+F+J+W
  let K := 21*C+(|Λ|/2)*(15/4)*C
  let M := (|Λ|/2)*C
  let Q := (K+2*C+C^2)+(|Λ|/4)*(8*C^2+2*C^2*(C+1))+
    (C+4*C*(M+C+2)+2*C*(7*C+2*M*C+3*M+4))
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hK : 0 < K := by dsimp [K]; have := zero_lt_one.trans_le hC; positivity
  have hQ : 0 ≤ Q := by dsimp [Q,M]; have := zero_lt_one.trans_le hC; positivity
  have h64R : 64*R ≤ C := by dsimp [C]; linarith
  have hA' : A ≤ C := by dsimp [C]; linarith
  have hB' : B ≤ C := by dsimp [C]; linarith
  have hL' : L ≤ C := by dsimp [C]; linarith
  have hT' : T ≤ C := by dsimp [C]; linarith
  have hF' : F ≤ C := by dsimp [C]; linarith
  have hJ' : J ≤ C := by dsimp [C]; linarith
  have hW' : W ≤ C := by dsimp [C]; linarith
  refine ⟨K+Q,add_pos_of_pos_of_nonneg hK hQ,U,
    by dsimp [U,Us]; have := hUG.1; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUA',hUB',hUL',hUR',hUT',hUF',hUJ',hUW',hUG',hUS',hUs'⟩ := hU
  have he' : eps < eA ∧ eps < eB ∧ eps < eL ∧ eps < eR ∧
      eps < eT ∧ eps < eF ∧ eps < eJ ∧ eps < eW := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heA',heB',heL',heR',heT',heF',heJ',heW'⟩ := he'
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hCap16 : 1/(200*(n:ℝ)^2) ≤ 1/16 := by
    apply (div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
    nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]
  have he16 := (heA'.trans_le hecap).trans_le hCap16
  have ha := uEps_neg he
  have hu1 : -1 < uIn := by rw [abs_of_neg hu] at hUG'; linarith only [hUG',hUG.2]
  have hGeom := HG c hc uIn ⟨by rw [abs_of_neg hu] at hUG'; linarith only [hUG'],hu⟩ eps
    ⟨he,lt_min he16 ((bn01_between_iff hu hu1 he).1 ⟨hi,ha⟩)⟩
  have hTop := hGeom.2.1 a ⟨hi.le,le_rfl⟩
  let qK := curveCoeffEps c Λ eps
  have hParam := r63b3srcClipped_epsParameters8 hn hΛ hc he.le he16.le
  obtain ⟨hc₀,hc₁,hqK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hParam
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hc₀])
  have hcAbs : |ce| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg ce) zero_le_one,sq_abs,one_pow]
    exact hc₁.le
  have hGQ : G ⊆ regionK (ce^2) qK uIn := r63b3srcClipped_epsRegion8 hce ha
  have hG0 : G ⊆ D0 := hGQ.trans (regionK_subset_D0 hqK)
  have hCut := ((HS (ce^2) qK hParam).2.2.2.2.1 |uIn| (abs_pos.mpr hu.ne) hUS').2.1
  obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hRadius₃⟩ := HA c hc uIn hu hUA' eps he heA' hi
  obtain ⟨DB,_,hDGB,_,hdB,hConeB,hCrude₂⟩ := HB c hc uIn hu hUB' eps he heB' hi
  obtain ⟨DL,_,hDGL,_,hdL,hConeL,hCrude₁⟩ := HL c hc uIn hu hUL' eps he heL' hi
  obtain ⟨DJ,_,hDGJ,_,hdJ,hConeJ,hRadius₂⟩ := HJ c hc uIn hu hUJ' eps he heJ' hi
  obtain ⟨Ω,r,φ,hs,hd,hCone,hRows⟩ := HR c hc uIn hu hUR' eps he heR' hi
  obtain ⟨ΩT,rT,φT,hsT,hdT,hConeT,hScalar₁⟩ := HT c hc uIn hu hUT' eps he heT' hi
  obtain ⟨ΩF,rF,φF,hsF,hdF,hConeF,hScalar₂⟩ := HF c hc uIn hu hUF' eps he heF' hi
  obtain ⟨ΩW,rW,φW,hsW,hdW,hConeW,_,_,hForce₁⟩ := HW c hc uIn hu hUW' eps he heW' hi
  have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hUniq {O R P : ℝ × ℝ → ℝ} (hS : IsDoubleNullSolution 3 Λ G O R P)
      (hD : HasCenterData G (phiCenterLog ce) O R P)
      (hC : ∀ v, (a,v) ∈ G →
        R (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        P (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) :=
    r63b4_prescribedRegionI_eq hΛ ha hi.le hTop hS hs hD hd
      (fun v hv => (hC v (hEdge v hv)).1.trans (hCone v (hEdge v hv)).1.symm)
      (fun v hv => (hC v (hEdge v hv)).2.trans (hCone v (hEdge v hv)).2.symm)
      (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le ((hRows _ (hEdge v hv)).2.2.2.1))
  have hSol (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hE : E.domainEps = G) : IsDoubleNullSolution 3 Λ G E.OmegaEpsSq E.radiusEps E.phiEps := by
    rw [← hE]
    exact E.solutionEps
  have hsD := hSol D hDG
  have hEqD := hUniq hsD hdD hConeD
  have hEqT := hUniq hsT hdT hConeT
  have hEqF := hUniq hsF hdF hConeF
  have hEqW := hUniq hsW hdW hConeW
  have hEqB := hUniq (hSol DB hDGB) hdB hConeB
  have hEqL := hUniq (hSol DL hDGL) hdL hConeL
  have hEqJ := hUniq (hSol DJ hDGJ) hdJ hConeJ
  let rD := D.radiusEps
  have hEr : EqOn rD r G := fun q hq => (hEqD q hq).2.1
  have hErT : EqOn rT rD G := fun q hq => (hEqT q hq).2.1.trans (hEr hq).symm
  have hErW : EqOn rW rD G := fun q hq => (hEqW q hq).2.1.trans (hEr hq).symm
  have hE₁ : EqOn (fun q => φT q-phi ce q) (fun q => D.phiEps q-phi ce q) G :=
    fun q hq => congrArg (fun x => x-phi ce q) ((hEqT q hq).2.2.trans (hEqD q hq).2.2.symm)
  have hE₂ : EqOn (fun q => φF q-phi ce q) (fun q => D.phiEps q-phi ce q) G :=
    fun q hq => congrArg (fun x => x-phi ce q) ((hEqF q hq).2.2.trans (hEqD q hq).2.2.symm)
  have hEB : EqOn DB.OmegaEpsSq D.OmegaEpsSq G := fun q hq => (hEqB q hq).1.trans (hEqD q hq).1.symm
  have hEL : EqOn DL.OmegaEpsSq D.OmegaEpsSq G := fun q hq => (hEqL q hq).1.trans (hEqD q hq).1.symm
  have hEJ : EqOn DJ.radiusEps rD G := fun q hq => (hEqJ q hq).2.1.trans (hEr hq).symm
  have hFEq {r₁ r₂ : ℝ × ℝ → ℝ} (hEq : EqOn r₁ r₂ G) :
      EqOn (scalarForcing G r₁ ce) (scalarForcing G r₂ ce) G := by
    intro q hq
    unfold scalarForcing
    rw [hEq hq,partialU_congr hEq hq,partialV_congr hEq hq]
  refine ⟨D,hDB,hDG,hDBc,hdD,hConeD,?_⟩
  intro p hp hpOff X FD f
  have hp0 := hG0 hp
  have hu0 := hp0.1.trans_lt hp0.2
  have hUpos := abs_pos.mpr hu0.ne
  have hVpos := abs_pos.mpr hp0.2.ne
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hsmall : |p.1|^2*X ≤ 1 := by
    have hh := riaEs_region_small (sq_nonneg ce) hc₁ hqK (by norm_num : (0:ℝ) ≤ 1)
      hu hCut (hGQ hp)
    simpa only [one_mul] using hh.trans (by norm_num : (1:ℝ)/64 ≤ 1)
  obtain ⟨_,_,_,hvLo,hvHi,hrLo,hrHi,_,_,_,_,_,_,hRv,_,hRu,hRerr,_,_,_,hOmega,_⟩ := hRows p hp
  rw [← hEr hp] at hrLo hrHi hRerr
  rw [← partialV_congr hEr hp] at hvLo hvHi hRv
  rw [← partialU_congr hEr hp] at hRu
  have hr : 0 < rD p := by linarith only [hrLo,hpOff]
  have hrU : rD p ≤ |p.1| := by
    rw [abs_of_neg hu0]
    linarith only [hrHi,hp0.2,hu0]
  have hRefR : 2*rD p/3 ≤ radius p := by
    change _ ≤ (p.2-p.1)/2
    linarith only [hrHi]
  have hGap := sub_nonneg.mpr hp0.1
  have hGapR : p.2-p.1 ≤ 4*rD p := by linarith only [hrLo]
  have hRuCrude : |partialU G rD p| ≤ 1 := by
    have hUin : |p.1| ≤ |uIn| := by rw [abs_of_neg hu0,abs_of_neg hu]; exact neg_le_neg hp.1
    have hUone : |p.1| ≤ 1 := (hUin.trans hUG').trans (hUG.2.trans (by norm_num))
    have hGapU : p.2-p.1 ≤ |p.1| := by rw [abs_of_neg hu0]; linarith only [hp0.2]
    have hBound : R*((p.2-p.1)* |p.1|) ≤ 1/2 := by
      calc
        _ ≤ R*(|p.1| *1) := by gcongr
        _ ≤ R*Us := by rw [mul_one]; gcongr; exact hUin.trans hUs'
        _ ≤ _ := by dsimp only [Us]; rw [mul_one_div]; apply (div_le_iff₀ (by positivity)).2; linarith
    have hh := abs_le.mp (hRu.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le).trans hBound))
    exact abs_le.mpr ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  have hRvCrude : |partialV G rD p| ≤ 3/4 := by
    rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/4).trans hvLo)]
    exact hvHi
  have hRv' : |partialV G rD p-1/2| ≤ C*rD p^2*X := by
    calc
      _ ≤ R*((4*rD p)^2*X) := hRv.trans (by gcongr)
      _ = (16*R)*rD p^2*X := by ring
      _ ≤ _ := by gcongr; linarith
  have hRu' : |partialU G rD p+1/2| ≤ C*min (rD p^2*X) (rD p* |p.1|) := by
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans hC)]
    apply le_min
    · calc
        _ ≤ R*((4*rD p)^2*X) :=
          (hRu.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hR.le)).trans (by gcongr)
        _ = (16*R)*(rD p^2*X) := by ring
        _ ≤ _ := by gcongr; linarith
    · calc
        _ ≤ R*((4*rD p)* |p.1|) :=
          (hRu.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le)).trans (by gcongr)
        _ = (4*R)*(rD p* |p.1|) := by ring
        _ ≤ _ := by gcongr; linarith
  have hRerr' : |rD p-radius p| ≤ C*min (rD p^3*X) (rD p^2* |p.1|) := by
    change |rD p-(p.2-p.1)/2| ≤ _
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans hC)]
    apply le_min
    · calc
        _ ≤ R*((4*rD p)^3*X) :=
          (hRerr.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hR.le)).trans (by gcongr)
        _ = (64*R)*(rD p^3*X) := by ring
        _ ≤ _ := by gcongr
    · calc
        _ ≤ R*((4*rD p)^2* |p.1|) :=
          (hRerr.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le)).trans (by gcongr)
        _ = (16*R)*(rD p^2* |p.1|) := by ring
        _ ≤ _ := by gcongr; linarith
  have hPow₁ : (|p.1|/|p.2|)^(ce^2+1) = X* |p.1|/|p.2| := by
    rw [Real.rpow_add_one (div_pos hUpos hVpos).ne']
    dsimp only [X]; ring
  have hPow₂ : |p.1|^(ce^2+2)* |p.2|^(-ce^2-2) = X*(|p.1|/|p.2|)^2 := by
    rw [show -ce^2-2 = -(ce^2+2) by ring,Real.rpow_neg hVpos.le,
      ← div_eq_mul_inv,← Real.div_rpow hUpos.le hVpos.le,
      Real.rpow_add (div_pos hUpos hVpos),Real.rpow_two]
  have hR₃ := hRadius₃ p hp
  rw [mul_assoc,hPow₂] at hR₃
  have hRvv := (hRadius₂ p hp).2.2.1
  have hRuvv := (hRadius₂ p hp).1
  have hEJV : EqOn (partialV G DJ.radiusEps) (partialV G rD) G :=
    fun q hq => partialV_congr hEJ hq
  have hEJVV : EqOn (partialV G (partialV G DJ.radiusEps)) (partialV G (partialV G rD)) G :=
    fun q hq => partialV_congr hEJV hq
  rw [hEJVV hp,hEJ hp,hPow₁,← mul_div_assoc,← mul_assoc] at hRvv
  rw [partialU_congr hEJVV hp,hPow₁,← mul_div_assoc,← mul_assoc] at hRuvv
  rw [← (hEqD p hp).1] at hOmega
  have hO₁ := (hCrude₁ p hp).2.2.2.2
  have hO₂ := (hCrude₂ p hp).2
  rw [partialV_congr hEL hp] at hO₁
  rw [partialV_congr (fun q hq => partialV_congr hEB hq) hp] at hO₂
  obtain ⟨hF₀,_,hf₀,_,hf₁,_⟩ := hScalar₁ p hp
  rw [hFEq hErT hp,hErT hp] at hF₀
  rw [hE₁ hp,hErT hp] at hf₀
  rw [partialV_congr hE₁ hp,hErT hp] at hf₁
  have hf₂ := (hScalar₂ p hp).1
  rw [partialV_congr (fun q hq => partialV_congr hE₂ hq) hp,(hEqF p hp).2.1,← hEr hp,
    mul_assoc (F*rD p),c2phiMain_T_weight hUpos hVpos,← mul_div_assoc] at hf₂
  have hF₁ := hForce₁ p hp
  rw [partialV_congr (hFEq hErW) hp,hErW hp,mul_assoc (W*rD p),
    c2phiMain_T_weight hUpos hVpos,← mul_div_assoc] at hF₁
  exact thirdScalar_of_bounds (LocRi191.gtContU_solution_two hsD) hG0 hGeom.2.2
    (by linarith only [hc₀]) hcAbs hC hp hpOff hr hrU hRefR
    hA' hB' hL' (by linarith only [hR,h64R]) hT' hF' hJ' hW'
    hsmall hRerr' hRv' hRu' hRuCrude hRvCrude hRvv hRuvv hR₃ hOmega hO₁ hO₂
    (by simpa only [mul_assoc] using hF₀) hF₁ hf₀ (by simpa only [mul_assoc] using hf₁) hf₂

end CriticalCollapse.RrChainA
