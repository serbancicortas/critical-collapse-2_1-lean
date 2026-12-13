module

public import CriticalCollapse.Proofs.RrChainA.ScalarForcingDerivativeSource
public import CriticalCollapse.Proofs.RrChainA.ScalarSecondTransport
public import CriticalCollapse.Proofs.RrChainA.ScalarSecondBackConversion
public import CriticalCollapse.Proofs.RrChainA.ImprovedScalarFullSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 RiEps GammaCe

/-- The two K5a estimates on a common prescribed Region I development.
The differentiated forcing holds through the centre. The weighted
transport uses the positive-radius part of the region. -/
theorem r63b4_scalarSecondTransport_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      let f := fun q => φ q-phi ce q
      IsDoubleNullSolution 3 Λ G Ω r φ ∧ HasCenterData G (phiCenterLog ce) Ω r φ ∧
      (∀ v, (a,v) ∈ G →
        r (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        φ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      ∀ p ∈ G,
        |partialV G (scalarForcing G r ce) p| ≤ B*r p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
        (p.1 < p.2 →
          |partialU G (fun q => Real.sqrt (r q)*partialV G (partialV G f) q) p| ≤
            B*Real.sqrt (r p)*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
          |partialU G (partialV G (partialV G (fun q => Real.sqrt (r q)*f q))) p| ≤
            B*Real.sqrt (r p)*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
          ∀ W : ℝ,
            |partialV G (partialV G (fun q => Real.sqrt (r q)*f q)) p| ≤
              W*r p*Real.sqrt (r p)*(|p.1|^(ce^2)*|p.2|^(-ce^2-1)) →
            |partialV G (partialV G f) p| ≤
              (W+B)*r p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
            |partialU G (partialV G (partialV G f)) p| ≤
              (W+B)*|p.1|^(ce^2)*|p.2|^(-ce^2-1)) := by
  obtain ⟨F,hF,UF,hUF,eF,heF,hecap,HF⟩ := r63b4_scalarForcingV_source hn hΛ
  obtain ⟨A,hA,UA,hUA,eA,heA,_,HA⟩ := r63b4_improvedScalar_source hn hΛ
  obtain ⟨J,hJ,UR,hUR,eR,heR,_,HR⟩ := r63b4_firstRadius_source hn hΛ
  obtain ⟨C,hC,UC,hUC,eC,heC,_,HC⟩ := r63b3_source hn hΛ
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform (C := max 1 C) (F := 0) hn hΛ (zero_le_one.trans (le_max_left _ _)) le_rfl
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let M := |Λ| /2*C
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let H := (F+3*A+M*A+J*A)/2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let B := F+H+4*A+2*M*A+3*J*A
  have hB : 0 < B := by dsimp [B]; positivity
  have hFB : F ≤ B := by
    dsimp only [B]
    linarith only [hH,hA,mul_nonneg hM hA.le,mul_nonneg hJ.le hA.le]
  have hHB : H ≤ B := by
    dsimp only [B]
    linarith only [hF,hA,mul_nonneg hM hA.le,mul_nonneg hJ.le hA.le]
  have hWB : H+4*A+2*M*A+3*J*A ≤ B := by dsimp only [B]; linarith only [hF]
  let U := min UF (min UA (min UR (min UC (min US UG))))
  let e := min eF (min eA (min eR eC))
  refine ⟨B,hB,U,by dsimp [U]; have := hUG.1; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUF',hUA',hUR',hUC',hUS',hUG'⟩ := hU
  have he' : eps < eF ∧ eps < eA ∧ eps < eR ∧ eps < eC := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heF',heA',heR',heC'⟩ := he'
  obtain ⟨Ω,r,φ,hs,hd,htrace,hreg,hEqWave,HForce⟩ := HF c hc uIn hu hUF' eps he heF' hi
  obtain ⟨Ω',r',φ',hs',hd',htrace',HScalar⟩ := HA c hc uIn hu hUA' eps he heA' hi
  obtain ⟨D,_,hDG,_,hdD,htraceD,HRad⟩ := HR c hc uIn hu hUR' eps he heR' hi
  obtain ⟨OC,rC,φC,hsC,hdC,htraceC,HBoot⟩ := HC c hc uIn hu hUC' eps he heC' hi
  change D.domainEps = G at hDG
  have hsD : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDG]
    exact D.solutionEps
  have ha := uEps_neg he
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps < 1/16 := heF'.trans_le (hecap.trans
    ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
      (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)])))
  have hUbox : uIn ∈ Ico (-UG) 0 := ⟨by rw [abs_of_neg hu] at hUG'; linarith only [hUG'],hu⟩
  have hu1 : -1 < uIn := by linarith only [hUbox.1,hUG.2]
  have hGeom := HG c hc uIn hUbox eps
    ⟨he,lt_min he16 ((bn01_between_iff hu hu1 he).1 ⟨hi,ha⟩)⟩
  let top := vCurveEps c Λ eps a
  have htop : a < top := hGeom.2.1 a ⟨hi.le,le_rfl⟩
  have hEdge (v : ℝ) (hv : v ∈ Icc a top) : (a,v) ∈ G := ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hEq {O s ψ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ G O s ψ)
      (hCentre : HasCenterData G (phiCenterLog ce) O s ψ)
      (hTr : ∀ v, (a,v) ∈ G →
        s (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        ψ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) :
      ∀ p ∈ G, O p = OC p ∧ s p = rC p ∧ ψ p = φC p :=
    r63b4_prescribedRegionI_eq hΛ ha hi.le htop hSol hsC hCentre hdC
      (fun v hv => (hTr v (hEdge v hv)).1.trans (htraceC v (hEdge v hv)).1.symm)
      (fun v hv => (hTr v (hEdge v hv)).2.trans (htraceC v (hEdge v hv)).2.symm)
      (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le
        ((HBoot _ (hEdge v hv)).2.2.2.1))
  have hPrimary := hEq hs hd htrace
  have hOther := hEq hs' hd' htrace'
  have hRadius := hEq hsD hdD htraceD
  have hrEq : EqOn r rC G := fun p hp => (hPrimary p hp).2.1
  have hrD : EqOn r D.radiusEps G := fun p hp => (hrEq hp).trans (hRadius p hp).2.1.symm
  let f := fun q => φ q-phi ce q
  let f' := fun q => φ' q-phi ce q
  have hfEq : EqOn f' f G := fun p hp => by
    dsimp [f,f']
    rw [(hOther p hp).2.2,(hPrimary p hp).2.2]
  let K := curveCoeffEps c Λ eps
  have hps := r63b3srcClipped_epsParameters8 hn hΛ hc he.le he16.le
  obtain ⟨hc₀,hc₁,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hps
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hc₀])
  have hGk : G ⊆ regionK (ce^2) K uIn := r63b3srcClipped_epsRegion8 hce ha
  have hG0 : G ⊆ D0 := hGk.trans (regionK_subset_D0 hK)
  have hcut := ((HS (ce^2) K hps).2.2.2.2.1 |uIn| (abs_pos.mpr hu.ne) hUS').2.1
  have hcutC : C*epsilonK (ce^2) K uIn ≤ 1/64 :=
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by unfold epsilonK; positivity)).trans hcut
  have hcut1 : 1*epsilonK (ce^2) K uIn ≤ 1/64 :=
    (mul_le_mul_of_nonneg_right (le_max_left 1 C) (by unfold epsilonK; positivity)).trans hcut
  have hf3 : ContDiffOn ℝ 3 f G := hs.2.2.2.2.1.sub (((garfExact_smooth ce).2.of_le
    (by norm_num) : ContDiffOn ℝ 3 (phi ce) D0).mono hG0)
  have hr3 : ContDiffOn ℝ 3 r G := hs.2.2.2.1.of_le (by norm_num)
  refine ⟨Ω,r,φ,hs,hd,htrace,?_⟩
  intro p hp
  have hR0 := (hd.1 p hp).1
  refine ⟨(HForce p hp).trans (by gcongr),?_⟩
  intro hlt
  have hp0 := hG0 hp
  have hu0 := hp0.1.trans_lt hp0.2
  have hUp := abs_pos.mpr hu0.ne
  have hVp := abs_pos.mpr hp0.2.ne
  have hVU : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hp0.2,abs_of_neg hu0]
    exact neg_le_neg hp0.1
  let X := (|p.1| /|p.2|)^(ce^2)
  let Z := |p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hR : 0 < r p := lt_of_le_of_ne hR0 (fun eq => hlt.ne ((hd.1 p hp).2.mp eq.symm))
  obtain ⟨_,_,_,hVlo,hVhi,_,hRhi,_,_,_,_,_,_,_,_,hUboot,_,_,_,_,hΩ,_⟩ := HBoot p hp
  rw [← hrEq hp] at hRhi
  rw [← partialV_congr hrEq hp] at hVlo hVhi
  rw [← (hPrimary p hp).1] at hΩ
  have hrU : r p ≤ |p.1| := by rw [abs_of_neg hu0]; linarith only [hRhi,hp0.2,hu0]
  have husmall : |p.1|^2*X ≤ 1 := by
    have hh := riaEs_region_small (sq_nonneg ce) hc₁ hK zero_le_one hu hcut1 (hGk hp)
    exact (by simpa only [one_mul] using hh : |p.1|^2*X ≤ 1/64).trans (by norm_num)
  have hsmall : (r p)^2*X ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR0 hrU 2) hX).trans husmall
  have hZV : Z*|p.2| ≤ X := (ribB15_weights (d := ce^2) hVp hVU).2.2.1
  have hsmall' : r p*|p.1| *Z*|p.2| ≤ 1 := by
    calc
      _ = (r p*|p.1|)*(Z*|p.2|) := by ring
      _ ≤ (|p.1| *|p.1|)*X := mul_le_mul
        (mul_le_mul_of_nonneg_right hrU hUp.le) hZV (by positivity) (by positivity)
      _ ≤ _ := by simpa only [pow_two] using husmall
  have hZT := (le_div_iff₀ hVp).2 hZV
  have hW : |p.1|^(ce^2)*|p.2|^(-ce^2-1) = X/|p.2| := c2phiMain_T_weight hUp hVp
  have hFv : |partialV G (scalarForcing G r ce) p| ≤ F*r p*X/|p.2| := by
    calc
      _ ≤ F*r p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) := HForce p hp
      _ = _ := by rw [mul_assoc (F*r p),hW,mul_div_assoc]
  have hrv : |partialV G r p| ≤ 3/4 := abs_le.mpr ⟨by linarith only [hVlo],hVhi⟩
  have hru : |partialU G r p| ≤ 1 := by
    have hh := hUboot
    change |partialU G rC p+1/2| ≤ C*min ((p.2-p.1)^2*X) ((p.2-p.1)*|p.1|) at hh
    rw [← partialU_congr hrEq hp] at hh
    have hUbound := hh.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le)
    have hg : 0 ≤ p.2-p.1 := sub_nonneg.mpr hp0.1
    have hg' : p.2-p.1 ≤ |p.1| := by rw [abs_of_neg hu0]; linarith only [hp0.2]
    have hUCut := riaEs_region_small (sq_nonneg ce) hc₁ hK hC.le hu hcutC (hGk hp)
    have hb := hUbound.trans (show C*((p.2-p.1)^2*X) ≤ C*|p.1|^2*X by
      rw [mul_assoc]; gcongr)
    have hpair := abs_le.mp (hb.trans hUCut)
    exact abs_le.mpr ⟨by linarith only [hpair.1],by linarith only [hpair.2]⟩
  have hruv : |partialU G (partialV G r) p| ≤ M*r p*X := by
    have eq : partialU G (partialV G r) p = (Λ/2)*Ω p*r p := by
      linear_combination (hs.2.2.2.2.2.2 p hp).2.1/2
    rw [eq,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (hs.2.2.2.2.2.1 p hp),abs_of_nonneg hR0]
    have hh := mul_le_mul_of_nonneg_left hΩ (show 0 ≤ (|Λ| /2)*r p by positivity)
    dsimp [M]
    nlinarith only [hh]
  have heX : (|p.1| /|p.2|)^(ce^2+1) = X*|p.1| /|p.2| := by
    dsimp [X]
    rw [Real.rpow_add_one (div_pos hUp hVp).ne']
    ring
  have hrVD : EqOn (partialV G r) (partialV G D.radiusEps) G :=
    fun q hq => partialV_congr hrD hq
  have hrVVD : EqOn (partialV G (partialV G r)) (partialV G (partialV G D.radiusEps)) G :=
    fun q hq => partialV_congr hrVD hq
  have hrvv : |partialV G (partialV G r) p| ≤ J*r p*X*|p.1| /|p.2| := by
    rw [hrVVD hp,hrD hp]
    have hh := (HRad p hp).2.2.1
    change _ ≤ J*D.radiusEps p*(|p.1| /|p.2|)^(ce^2+1) at hh
    rw [heX] at hh
    convert hh using 1; ring
  have hruvv : |partialU G (partialV G (partialV G r)) p| ≤ J*X*|p.1| /|p.2| := by
    rw [partialU_congr hrVVD hp]
    have hh := (HRad p hp).1
    change _ ≤ J*(|p.1| /|p.2|)^(ce^2+1) at hh
    rw [heX] at hh
    convert hh using 1; ring
  have hr' : r' p = r p := (hOther p hp).2.1.trans (hrEq hp).symm
  obtain ⟨_,_,hf,hfu,hfv,hfuv⟩ := HScalar p hp
  change |f' p| ≤ A*min ((r' p)^3*Z) ((r' p)^2*Z*|p.2|) at hf
  change |partialU G f' p| ≤ A*min ((r' p)^2*Z) (r' p*Z*|p.2|) at hfu
  change |partialV G f' p| ≤ A*(r' p)^2*Z at hfv
  change |partialU G (partialV G f') p| ≤ A*r' p*Z at hfuv
  rw [hr',hfEq hp] at hf
  rw [hr',partialU_congr hfEq hp] at hfu
  rw [hr',partialV_congr hfEq hp] at hfv
  rw [hr',partialU_congr (fun q hq => partialV_congr hfEq hq) hp] at hfuv
  rw [mul_min_of_nonneg _ _ hA.le] at hf hfu
  have hh := r63b4_weightedScalarSecondTransport hs.2.1 hr3 hf3 hp (hGeom.2.2 hp) hR
    (hreg.differentiableOn one_ne_zero p hp) hEqWave hUp.le hVp hX hZ hA.le hF.le hM hJ.le
    hZT hsmall hsmall' hFv (by simpa only [mul_assoc] using (le_min_iff.mp hf).1)
    (by simpa only [mul_assoc] using (le_min_iff.mp hf).2) hfv
    (by simpa only [mul_assoc] using (le_min_iff.mp hfu).1)
    (by simpa only [mul_assoc] using (le_min_iff.mp hfu).2) hfuv hrv hru hruv hrvv hruvv
  rw [show B*Real.sqrt (r p)*|p.1|^(ce^2)*|p.2|^(-ce^2-1) =
    B*Real.sqrt (r p)*X/|p.2| by rw [mul_assoc (B*Real.sqrt (r p)),hW,mul_div_assoc]]
  refine ⟨hh.1.trans (by change H*Real.sqrt (r p)*X/|p.2| ≤ _; gcongr),
    hh.2.trans (by change (H+4*A+2*M*A+3*J*A)*Real.sqrt (r p)*X/|p.2| ≤ _; gcongr),?_⟩
  intro W hWeighted
  have hWeighted' : |partialV G (partialV G (fun q => Real.sqrt (r q)*f q)) p| ≤
      W*r p*Real.sqrt (r p)*X/|p.2| := by
    simpa only [hW,mul_div_assoc] using hWeighted
  have hPhysical := r63b4_scalarSecondBackConversion hs.2.1 hr3 hf3 hp (hGeom.2.2 hp) hR
    (hreg.differentiableOn one_ne_zero p hp) hEqWave hUp.le hVp hX hZ hA.le hF.le hM hJ.le
    hZT hsmall hsmall' hFv (by simpa only [mul_assoc] using (le_min_iff.mp hf).1)
    (by simpa only [mul_assoc] using (le_min_iff.mp hf).2) hfv
    (by simpa only [mul_assoc] using (le_min_iff.mp hfu).2) hfuv hrv hru hruv hrvv hWeighted'
  have hW₀ : 0 ≤ W := by
    have ht : 0 < r p*Real.sqrt (r p)*X/|p.2| := by
      have hXpos : 0 < X := Real.rpow_pos_of_pos (div_pos hUp hVp) _
      positivity
    have hh' : 0 ≤ W*(r p*Real.sqrt (r p)*X/|p.2|) :=
      (abs_nonneg _).trans (hWeighted'.trans_eq (by ring))
    exact nonneg_of_mul_nonneg_left hh' ht
  have hE : W+3*A+J*A ≤ W+B := by
    dsimp only [B]
    linarith only [hF,hH,hA,mul_nonneg hM hA.le,mul_nonneg hJ.le hA.le]
  have hMixed : (F+3*A+M*A+J*A+(W+3*A+J*A))/2 ≤ W+B := by
    dsimp only [B,H]
    linarith only [hW₀,hF,hA,mul_nonneg hM hA.le,mul_nonneg hJ.le hA.le]
  constructor
  · calc
      _ ≤ (W+3*A+J*A)*r p*X/|p.2| := hPhysical.1
      _ ≤ (W+B)*r p*X/|p.2| := by gcongr
      _ = _ := by rw [mul_assoc ((W+B)*r p),hW,mul_div_assoc]
  · calc
      _ ≤ (F+3*A+M*A+J*A+(W+3*A+J*A))*X/(2*|p.2|) := hPhysical.2
      _ = ((F+3*A+M*A+J*A+(W+3*A+J*A))/2)*X/|p.2| := by ring
      _ ≤ (W+B)*X/|p.2| := by gcongr
      _ = _ := by rw [mul_assoc,hW,mul_div_assoc]

end CriticalCollapse.RrChainA
