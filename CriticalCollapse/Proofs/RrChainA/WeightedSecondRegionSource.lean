module

public import CriticalCollapse.Proofs.RrChainA.WeightedSecondInterior
public import CriticalCollapse.Proofs.RrChainA.WeightedCentreEstimate
public import CriticalCollapse.Proofs.RrChainA.ScalarSecondClosedSource
public import CriticalCollapse.Proofs.RrChainA.FirstRadiusFullSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe

/-- R63B-4 K5a–K5b, weighted mixed and second outgoing scalar estimates
on the closed Region I development, including the centre and the seam. -/
theorem r63b4_weightedSecondClosed_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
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
      let r := D.radiusEps
      let w := weightedScalar r D.phiEps ce
      ∀ p ∈ G, let W := |p.1|^(ce^2)*|p.2|^(-ce^2-1)
        |partialU G (partialV G (partialV G w)) p| ≤ C*Real.sqrt (r p)*W ∧
        |partialV G (partialV G w) p| ≤ C*r p*Real.sqrt (r p)*W := by
  obtain ⟨J,hJ,UJ,hUJ,eJ,heJ,hCap,HJ⟩ := r63b4_firstRadius_source hn hΛ
  obtain ⟨A,hA,UA,hUA,eA,heA,_,HA⟩ := r63b4_improvedScalar_source hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,_,HB⟩ := r63b4_scalarSecondClosed_source hn hΛ
  obtain ⟨T,hT,UT,hUT,eT,heT,_,HT⟩ := r63b4_scalarSecondTransport_source hn hΛ
  obtain ⟨_,_,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hΛ
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform (C := 1) (F := 0) hn hΛ (by norm_num) le_rfl
  let U := min UJ (min UA (min UB (min UT (min UR US))))
  let e := min eJ (min eA (min eB (min eT eR)))
  let M := A+B
  let C := T+(3*M+J*M)
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,U,by dsimp [U]; positivity,e,by dsimp [e]; positivity,
    (min_le_left _ _).trans hCap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUJ',hUA',hUB',hUT',hUR',hUS'⟩ := hU
  have he' : eps < eJ ∧ eps < eA ∧ eps < eB ∧ eps < eT ∧ eps < eR := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heJ',heA',heB',heT',heR'⟩ := he'
  obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hRadius⟩ := HJ c hc uIn hu hUJ' eps he heJ' hi
  obtain ⟨OA,rA,φA,hsA,hdA,hConeA,hImproved⟩ := HA c hc uIn hu hUA' eps he heA' hi
  obtain ⟨OB,rB,φB,hsB,hdB,hConeB,hSecond⟩ := HB c hc uIn hu hUB' eps he heB' hi
  obtain ⟨OT,rT,φT,hsT,hdT,hConeT,hMixed⟩ := HT c hc uIn hu hUT' eps he heT' hi
  obtain ⟨Ω,r,φ,hs,hd,hCone,hRows⟩ := HR c hc uIn hu hUR' eps he heR' hi
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps ≤ 1/16 := (heJ'.le.trans hCap).trans
    ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
      (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  have ha := uEps_neg he
  let K := curveCoeffEps c Λ eps
  have hParam := r63b3srcClipped_epsParameters8 hn hΛ hc he.le he16
  obtain ⟨hc₀,hc₁,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hParam
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hc₀])
  have hGk : G ⊆ regionK (ce^2) K uIn := r63b3srcClipped_epsRegion8 hce ha
  have hG0 := hGk.trans (regionK_subset_D0 hK)
  have hCut := ((HS (ce^2) K hParam).2.2.2.2.1 |uIn| (abs_pos.mpr hu.ne) hUS').2.1
  change D.domainEps = G at hDG
  have hsD : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDG]
    exact D.solutionEps
  have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hUniq {O R P : ℝ × ℝ → ℝ} (hS : IsDoubleNullSolution 3 Λ G O R P)
      (hD : HasCenterData G (phiCenterLog ce) O R P)
      (hC' : ∀ v, (a,v) ∈ G →
        R (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        P (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) :=
    r63b4_prescribedRegionI_eq hΛ ha hi.le D.hab hS hs hD hd
      (fun v hv => (hC' v (hEdge v hv)).1.trans (hCone v (hEdge v hv)).1.symm)
      (fun v hv => (hC' v (hEdge v hv)).2.trans (hCone v (hEdge v hv)).2.symm)
      (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le ((hRows _ (hEdge v hv)).2.2.2.1))
  have hEqD := hUniq hsD hdD hConeD
  have hEqA := hUniq hsA hdA hConeA
  have hEqB := hUniq hsB hdB hConeB
  have hEqT := hUniq hsT hdT hConeT
  let rD := D.radiusEps
  let f := fun q => D.phiEps q-phi ce q
  let w := weightedScalar rD D.phiEps ce
  let Z := fun q : ℝ × ℝ => |q.1|^(ce^2-1/2)*|q.2|^(-ce^2-1/2)
  let W := fun q : ℝ × ℝ => |q.1|^(ce^2)*|q.2|^(-ce^2-1)
  have hR : EqOn rD r G := fun q hq => (hEqD q hq).2.1
  have hFA : EqOn (fun q => φA q-phi ce q) f G :=
    fun q hq => congrArg (fun x => x-phi ce q) ((hEqA q hq).2.2.trans (hEqD q hq).2.2.symm)
  have hFB : EqOn (fun q => φB q-phi ce q) f G :=
    fun q hq => congrArg (fun x => x-phi ce q) ((hEqB q hq).2.2.trans (hEqD q hq).2.2.symm)
  have hWT : EqOn (weightedScalar rT φT ce) w G := by
    intro q hq
    change weightedScalar rT φT ce q = weightedScalar rD D.phiEps ce q
    unfold weightedScalar
    rw [(hEqT q hq).2.1.trans (hEqD q hq).2.1.symm,
      (hEqT q hq).2.2.trans (hEqD q hq).2.2.symm]
  have hRB : EqOn rB rD G := fun q hq => (hEqB q hq).2.1.trans (hEqD q hq).2.1.symm
  have hRA : EqOn rA rD G := fun q hq => (hEqA q hq).2.1.trans (hEqD q hq).2.1.symm
  have hBasis (q : ℝ × ℝ) (hq : q ∈ G) :
      |f q| ≤ M*min ((rD q)^3*Z q) ((rD q)^2*Z q*|q.2|) ∧
      |partialV G f q| ≤ M*(rD q)^2*Z q ∧
      |partialV G (partialV G f) q| ≤ M*rD q*W q := by
    have hR₀ := (hdD.1 q hq).1
    have hLow := (hImproved q hq).2.2.1
    have hPv := (hImproved q hq).2.2.2.2.1
    have hPvv := (hSecond q hq).1
    change |(fun q => φA q-phi ce q) q| ≤ A*min ((rA q)^3*Z q) ((rA q)^2*Z q*|q.2|) at hLow
    change |partialV G (fun q => φA q-phi ce q) q| ≤ A*(rA q)^2*Z q at hPv
    change |partialV G (partialV G (fun q => φB q-phi ce q)) q| ≤ B*rB q*|q.1|^(ce^2)*|q.2|^(-ce^2-1) at hPvv
    rw [mul_assoc] at hPvv
    rw [hFA hq,hRA hq] at hLow
    rw [partialV_congr hFA hq,hRA hq] at hPv
    rw [partialV_congr (fun _ hx => partialV_congr hFB hx) hq,hRB hq] at hPvv
    have hAM : A ≤ M := le_add_of_nonneg_right hB.le
    have hBM : B ≤ M := le_add_of_nonneg_left hA.le
    have hZq : 0 ≤ Z q := by dsimp [Z]; positivity
    have hWq : 0 ≤ W q := by dsimp [W]; positivity
    exact ⟨hLow.trans (mul_le_mul_of_nonneg_right hAM (le_min (by positivity) (by positivity))),
      hPv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAM (sq_nonneg _)) hZq),
      hPvv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBM hR₀) hWq)⟩
  have hCont : ContDiffOn ℝ 2 (phi ce) D0 := (garfExact_smooth ce).2.of_le (by norm_num)
  have hf : ContDiffOn ℝ 2 f G := (hsD.2.2.2.2.1.of_le (by norm_num)).sub (hCont.mono hG0)
  have hr : ContDiffOn ℝ 2 rD G := hsD.2.2.2.1.of_le (by norm_num)
  have hWcont (p : ℝ × ℝ) (hp : p ∈ G) : ContinuousAt W p :=
    (continuous_fst.continuousAt.abs.rpow_const (Or.inl (abs_pos.mpr ((hG0 hp).1.trans_lt (hG0 hp).2).ne).ne')).mul
      (continuous_snd.continuousAt.abs.rpow_const (Or.inl (abs_pos.mpr (hG0 hp).2.ne).ne'))
  have hZcont (p : ℝ × ℝ) (hp : p ∈ G) : ContinuousAt Z p :=
    (continuous_fst.continuousAt.abs.rpow_const (Or.inl (abs_pos.mpr ((hG0 hp).1.trans_lt (hG0 hp).2).ne).ne')).mul
      (continuous_snd.continuousAt.abs.rpow_const (Or.inl (abs_pos.mpr (hG0 hp).2.ne).ne'))
  refine ⟨D,hDB,hDG,hDBc,hdD,hConeD,?_⟩
  intro r' w' p hp W'
  change |partialU G (partialV G (partialV G w)) p| ≤ C*Real.sqrt (rD p)*W p ∧
    |partialV G (partialV G w) p| ≤ C*rD p*Real.sqrt (rD p)*W p
  have hp0 := hG0 hp
  have hR₀ := (hdD.1 p hp).1
  by_cases hRpos : 0 < rD p
  · have hOff : p.1 < p.2 := hp.2.2.1.lt_of_ne
      (fun heq => hRpos.ne' ((hdD.1 p hp).2.mpr heq))
    have hTrow := ((hMixed p hp).2 hOff).2.1
    change |partialU G (partialV G (partialV G (weightedScalar rT φT ce))) p| ≤
      T*Real.sqrt (rT p)*|p.1|^(ce^2)*|p.2|^(-ce^2-1) at hTrow
    rw [mul_assoc] at hTrow
    rw [partialU_congr (fun _ hq => partialV_congr (fun _ hx => partialV_congr hWT hx) hq) hp,
      (hEqT p hp).2.1.trans (hEqD p hp).2.1.symm] at hTrow
    have hRU : rD p ≤ |p.1| := by
      rw [hR hp,abs_of_neg (hp0.1.trans_lt hp0.2)]
      linarith only [(hRows p hp).2.2.2.2.2.2.1,hp0.2,hp0.1.trans_lt hp0.2]
    have hrv := (hRows p hp).2.2.2.1
    have hrv' := (hRows p hp).2.2.2.2.1
    have hrvD : |partialV G rD p| ≤ 1 := by
      rw [partialV_congr hR hp,abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/4).trans hrv)]
      exact hrv'.trans (by norm_num)
    have hSmall := riaEs_region_small (sq_nonneg ce) hc₁ hK (by norm_num : 0 ≤ (1:ℝ))
      hu hCut (hGk hp)
    have hSmall' : |p.1|^2*(|p.1|/|p.2|)^(ce^2) ≤ 1 := by
      simpa only [one_mul] using hSmall.trans (by norm_num : (1:ℝ)/64 ≤ 1)
    obtain ⟨hF,hFv,hFvv⟩ := hBasis p hp
    have hVV := r63b4_weightedSecondInterior hsD.2.1 hr hf hp hRpos
      (abs_pos.mpr (hp0.1.trans_lt hp0.2).ne) (abs_pos.mpr hp0.2.ne)
      (by rw [abs_of_neg (hp0.1.trans_lt hp0.2),abs_of_neg hp0.2]; exact neg_le_neg hp0.1)
      hRU hM.le hJ.le hSmall' hF hFv hFvv hrvD (hRadius p hp).2.2.1
    change |partialV G (partialV G w) p| ≤ _ at hVV
    have hWq : 0 ≤ W p := by dsimp [W]; positivity
    have hCT : T ≤ C := by dsimp [C]; linarith only [hM,mul_nonneg hJ.le hM.le]
    have hCV : 3*M+J*M ≤ C := le_add_of_nonneg_left hT.le
    exact ⟨hTrow.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCT (Real.sqrt_nonneg _)) hWq),
      hVV.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCV hR₀) (Real.sqrt_nonneg _)) hWq)⟩
  · have hz : rD p = 0 := le_antisymm (le_of_not_gt hRpos) hR₀
    have hf0 : f p = 0 := by
      have hh := (hBasis p hp).1
      simpa [hz] using hh
    let rv := partialV G rD
    let rvv := partialV G rv
    have hcV := (contDiffOn_partialV (n := 1) hr hsD.2.1)
    have hcVV := (contDiffOn_partialV (n := 0) hcV hsD.2.1)
    let L := 1+rD p+|rv p|+|rvv p|
    let F := M*(1+Z p+W p)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hF : 0 ≤ F := by dsimp [F,Z,W]; positivity
    have hZp : 0 ≤ Z p := by dsimp [Z]; positivity
    have hWp : 0 ≤ W p := by dsimp [W]; positivity
    have e1 := (hr.continuousOn p hp).eventually_lt_const (show rD p < L by dsimp [L]; linarith [abs_nonneg (rv p),abs_nonneg (rvv p)])
    have e2 := ((hcV.continuousOn p hp).abs).eventually_lt_const (show |rv p| < L by dsimp [L]; linarith [abs_nonneg (rvv p)])
    have e3 := ((hcVV.continuousOn p hp).abs).eventually_lt_const (show |rvv p| < L by dsimp [L]; linarith [abs_nonneg (rv p)])
    have e4 : ∀ᶠ q in 𝓝[G] p, Z q < 1+Z p+W p := (hZcont p hp).continuousWithinAt.eventually_lt_const (show Z p < 1+Z p+W p by linarith)
    have e5 : ∀ᶠ q in 𝓝[G] p, W q < 1+Z p+W p := (hWcont p hp).continuousWithinAt.eventually_lt_const (show W p < 1+Z p+W p by linarith)
    have hLocal : ∀ᶠ q in 𝓝[G] p,
        0 ≤ rD q ∧ rD q ≤ L ∧ |rv q| ≤ L ∧ |rvv q| ≤ L ∧
        |f q| ≤ F*(rD q)^3 ∧ |partialV G f q| ≤ F*(rD q)^2 ∧
        |partialV G (partialV G f) q| ≤ F*rD q := by
      filter_upwards [self_mem_nhdsWithin,e1,e2,e3,e4,e5] with q hq h1 h2 h3 h4 h5
      have hrq := (hdD.1 q hq).1
      obtain ⟨hV,hVv,hVvv⟩ := hBasis q hq
      refine ⟨hrq,h1.le,h2.le,h3.le,?_,?_,?_⟩
      · calc
          _ ≤ M*((rD q)^3*Z q) := hV.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM.le)
          _ ≤ M*((rD q)^3*(1+Z p+W p)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4.le (pow_nonneg hrq _)) hM.le
          _ = _ := by dsimp [F]; ring
      · calc
          _ ≤ M*(rD q)^2*Z q := hVv
          _ ≤ M*(rD q)^2*(1+Z p+W p) := mul_le_mul_of_nonneg_left h4.le (by positivity)
          _ = _ := by dsimp [F]; ring
      · calc
          _ ≤ M*rD q*W q := hVvv
          _ ≤ M*rD q*(1+Z p+W p) := mul_le_mul_of_nonneg_left h5.le (by positivity)
          _ = _ := by dsimp [F]; ring
    obtain ⟨S,hS,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hLocal
    obtain ⟨P,hPS,hP,hpP⟩ := mem_nhds_iff.mp hS
    have hLocalP (q : ℝ × ℝ) (hq : q ∈ G ∩ P) :=
      hSub (show q ∈ S ∩ G from ⟨hPS hq.2,hq.1⟩)
    obtain ⟨hV,hUV⟩ := r63b4_weightedSecondCentre hsD.2.1 hp hr hf hz hf0 hF hL hP hpP hLocalP
    change partialV G (partialV G w) p = 0 at hV
    change partialU G (partialV G (partialV G w)) p = 0 at hUV
    simp [hV,hUV,hz]

end CriticalCollapse.RrChainA
