module

public import CriticalCollapse.Proofs.RrChainA.RegionILapseAssembly
public import CriticalCollapse.Proofs.RrChainA.AnomalyBoundarySharpness
public import CriticalCollapse.Proofs.RrChainA.AnomalyAbsorption

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology LocRi191 MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe RiEps

/-- Graph node RR-F1-L1 (RR-F1-DOWNSTREAM §2.1 and §2.3).
The signed renormalized estimates and their unrenormalized versions,
the uniform anomaly ratios against the crude derivative weights, and
sharp failure of the unrenormalized improved first bound. -/
theorem rrF1L1_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ M > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    (∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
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
      let L := logLapseError D.OmegaEpsSq ce
      let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
      let h₁ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let h₂ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/
            partialV D.domain D.radius (a,v))^2)
      let I := Icc a (epsilonSeam c Λ eps)
      let h₃ := derivWithin h₂ I
      let A₀ := fun v => ∫ w in a..v, |h₁ w|
      (∀ v ∈ I, (∫ w in a..v, h₁ w) = H v ∧ A₀ v = H v ∧
        0 ≤ A₀ v ∧ A₀ v ≤ M*eps*|a|^(2-c^2*(c^2+1))) ∧
      ∀ p ∈ G,
        let X := |p.1|/|p.2|
        let B₁ := |p.1|^((1-ce^2)*(3+2*ce^2)/2)*Real.sqrt X
        let B₁' := r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2))
        let B₀ := r p*(|p.1|^(2*ce^2+1/2)*|p.2|^(-2*ce^2+1/2))
        let H₀ := if a < p.2 then H p.2 else 0
        |partialV G L p-(if a < p.2 then h₁ p.2 else 0)| ≤ M*B₁ ∧
        |partialV G L p-(if a < p.2 then h₁ p.2 else 0)| ≤ M*B₁' ∧
        |partialV G (partialV G L) p+Λ/2-(if a < p.2 then h₂ p.2 else 0)| ≤ M*X^(ce^2+1) ∧
        |partialV G (partialV G (partialV G L)) p-(if a < p.2 then h₃ p.2 else 0)| ≤
          M*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) ∧
        |partialV G L p| ≤ M*B₁+(if a < p.2 then |h₁ p.2| else 0) ∧
        |partialV G L p| ≤ M*B₁'+(if a < p.2 then |h₁ p.2| else 0) ∧
        |partialV G (partialV G L) p+Λ/2| ≤ M*X^(ce^2+1)+(if a < p.2 then |h₂ p.2| else 0) ∧
        |partialV G (partialV G (partialV G L)) p| ≤
          M*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2))+(if a < p.2 then |h₃ p.2| else 0) ∧
        |lapse ce p*(Real.exp (L p-H₀)-1)| ≤ M*B₀ ∧
        |D.OmegaEpsSq p-lapse ce p| ≤ M*B₀+M*lapse ce p*(if a < p.2 then A₀ p.2 else 0) ∧
        (if a < p.2 then |h₁ p.2| else 0)*|p.2| ≤ M*eps*|a|^(2-c^2*(c^2+1)) ∧
        (if a < p.2 then |h₂ p.2| else 0)*|p.2|^2 ≤ M*eps*|a|^(2-c^2*(c^2+1))) ∧
    (∀ N > 0, ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ c uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
      let a := uEps eps
      let z := epsilonSeam c Λ eps
      ∀ D : NonCollapsingSolutionData a z eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        N*D.radiusEps (a,z)*|a|^((cEps c eps)^2+1/2)*|z|^(-(cEps c eps)^2-1/2) <
          |derivWithin (fun w => Real.log (D.OmegaEpsSq (a,w))-
            Real.log (garfinkleGamma ((1-eps)*c) (a,w)/2)) (Icc a z) z|) := by
  obtain ⟨B,hB,UB,hUB,e,he,hCap,HB⟩ := rrF1L1_regionILapse_source hn hΛ
  obtain ⟨A,hA,UA,hUA,_,HA⟩ := rrF1H_upperBounds hn hΛ
  obtain ⟨K,hK,HK⟩ := rrF1L1_actualAbsorptionWeight hn hΛ
  obtain ⟨US,hUS,_,HS⟩ := rrF1L1_noUniformImprovedFirstJet hn hΛ
  let U := min UB (min UA US)
  let M := B+A*K
  have hBM : B ≤ M := le_add_of_nonneg_right (mul_nonneg hA.le hK.le)
  have hAM : A*K ≤ M := le_add_of_nonneg_left hB.le
  refine ⟨M,by dsimp [M]; positivity,U,by dsimp [U]; positivity,e,he,hCap,?_,?_⟩
  · intro c hc uIn hu hU eps he₀ he' hi a G ce
    simp only [U,le_min_iff] at hU
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have he16 : eps ≤ 1/16 := (he'.le.trans hCap).trans
      ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
        (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
    have ha := uEps_neg he₀
    obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
    have hShift := rrP_parameterShifts hc₀ hc₁ he₀.le he16
    have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
    obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hI,hPoint⟩ := HB c hc uIn hu hU.1 eps he₀ he' hi
    have hBG := gtContU_solution_two D.solution
    rw [hDB] at hBG hDBc
    have hUpper := HA c uIn hc hu hU.2.1 D.OmegaSq D.radius D.phi
      hBG hDBc eps ⟨he₀.le,he16.trans (by norm_num)⟩
    refine ⟨D,hDB,hDG,by rwa [hDB],hdD,hConeD,?_⟩
    intro r L H h₁ h₂ I h₃ A₀
    refine ⟨?_,?_⟩
    · intro v hv
      obtain ⟨hs,ha0,hpos,hbound⟩ := hI v hv
      exact ⟨hs,ha0,hpos,hbound.trans (by gcongr)⟩
    intro p hp X B₁ B₁' B₀ H₀
    have hr := (hdD.1 p hp).1
    have hX : 0 ≤ X := by dsimp [X]; positivity
    obtain ⟨h1,h1',h2,h3,h0,hPhysical⟩ := hPoint p hp
    have h1M : |partialV G L p-(if a < p.2 then h₁ p.2 else 0)| ≤ M*B₁ :=
      h1.trans (mul_le_mul_of_nonneg_right hBM (by dsimp [B₁]; positivity))
    have h1'M : |partialV G L p-(if a < p.2 then h₁ p.2 else 0)| ≤ M*B₁' :=
      h1'.trans (mul_le_mul_of_nonneg_right hBM (by dsimp [B₁']; positivity))
    have h2M : |partialV G (partialV G L) p+Λ/2-(if a < p.2 then h₂ p.2 else 0)| ≤
        M*X^(ce^2+1) := h2.trans (mul_le_mul_of_nonneg_right hBM (Real.rpow_nonneg hX _))
    have h3M : |partialV G (partialV G (partialV G L)) p-(if a < p.2 then h₃ p.2 else 0)| ≤
        M*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) :=
      h3.trans (mul_le_mul_of_nonneg_right hBM (by positivity))
    have unsigned {x y W : ℝ} (hxy : |x-(if a < p.2 then y else 0)| ≤ W) :
        |x| ≤ W+(if a < p.2 then |y| else 0) := by
      by_cases h : a < p.2
      · simp only [h,ite_true] at hxy ⊢
        calc
          |x| = |(x-y)+y| := by rw [sub_add_cancel]
          _ ≤ |x-y|+|y| := abs_add_le _ _
          _ ≤ W+|y| := add_le_add hxy le_rfl
      · simpa only [h,ite_false,sub_zero,add_zero] using hxy
    have hA₀ : 0 ≤ (if a < p.2 then A₀ p.2 else 0) := by
      by_cases h : a < p.2
      · simpa only [h,ite_true] using (hI p.2 (rrP_outgoingTransportSegment hΛ hce ha hp h.le).1).2.2.1
      · simp only [h,ite_false,le_refl]
    have hp0 : p ∈ D0 := (r63b3srcClipped_epsRegion8 hce ha).trans
      (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ)) hp
    have hGar := (garfExact_solution ce 2 le_rfl).2.2.2.2.2.1 p hp0
    have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
    refine ⟨h1M,h1'M,h2M,h3M,unsigned h1M,unsigned h1'M,unsigned h2M,unsigned h3M,
      h0.trans (mul_le_mul_of_nonneg_right hBM hB₀),
      hPhysical.trans (add_le_add (mul_le_mul_of_nonneg_right hBM hB₀)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBM hGar.le) hA₀)),?_⟩
    have hBase : 0 ≤ M*eps*|a|^(2-c^2*(c^2+1)) := by dsimp [M]; positivity
    by_cases h : a < p.2
    · simp only [h,ite_true]
      have hv := (rrP_outgoingTransportSegment hΛ hce ha hp h.le).1
      have hMem : (a,p.2) ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn := hDB ▸ D.cone p.2 hv
      obtain ⟨_,hA₁,hA₂⟩ := hUpper (a,p.2) hMem
      rw [← hDB] at hA₁ hA₂
      have hV := abs_pos.mpr (hp0.2.ne)
      have hWeight := (HK c eps uIn hc he₀ he16 p hp).1
      have hProd := (mul_le_mul_of_nonneg_left hWeight hA.le).trans
        (show A*(K*eps*|a|^(2-c^2*(c^2+1))) ≤ M*eps*|a|^(2-c^2*(c^2+1)) by
          rw [← mul_assoc,← mul_assoc]
          gcongr)
      have hExp₁ : |p.2|^(-c^2-1)*|p.2| = |p.2|^(-c^2) := by
        rw [← Real.rpow_add_one hV.ne']
        congr 1
        ring
      have hExp₂ : |p.2|^(-c^2-2)*|p.2|^2 = |p.2|^(-c^2) := by
        rw [← Real.rpow_natCast |p.2| 2,← Real.rpow_add hV]
        congr 1
        ring
      exact ⟨(mul_le_mul_of_nonneg_right hA₁ hV.le).trans (by
        simpa only [mul_assoc,hExp₁] using hProd),
        (mul_le_mul_of_nonneg_right hA₂ (sq_nonneg _)).trans (by
          simpa only [mul_assoc,hExp₂] using hProd)⟩
    · simp only [h,ite_false,zero_mul]
      exact ⟨hBase,hBase⟩
  · intro N hN
    filter_upwards [HS N hN] with eps h
    intro c uIn hc hu hU
    exact h c uIn hc hu ((le_min_iff.mp (le_min_iff.mp hU).2).2)

end CriticalCollapse.RrChainA
