module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.BackgroundTransfer
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.CentreJets
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.DifferenceEnergy
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull NCData Elem RrChainB RiEps
open scoped Function

/-- A prescribed epsilon witness has the frozen three bootstrap estimates
at the same fields. The cutoffs supply the domain inclusion and the centre
tube needed to compare the original and frozen derivative conventions. -/
theorem frozenBootstrap_bounds_of_skel
    (hBoot : Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀,
      ∃ U > 0, ∃ e > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ V > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (B0.b0P n uIn V) Ωb rb φb →
      HasCenterData (B0.b0D uIn) (phiCenterLog (b0c n))
        (B0x287.paperLapse n Ωb) (fun p => rb (B0.toUV n p)) (fun p => φb (B0.toUV n p)) →
      ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
        let c := b0c n
        let a := uEpsVal ε
        let B := regionI c Λ uIn
        let D := regionIEpsSet c Λ uIn ε
        let E := B ∪ regionII c Λ uIn
        ∀ S : GammaCe.NonCollapsingSolutionData a (vCurveEps c Λ ε a) ε Λ,
        S.domain = B →
        S.domainEps = D →
        HasCenterData B (phiCenterLog c) S.OmegaSq S.radius S.phi →
        HasCenterData D (phiCenterLog ((1-ε)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
        (∀ v, (a,v) ∈ D →
          S.OmegaSq (a,v) = B0x287.paperLapse n Ωb (a,v) ∧
          S.radius (a,v) = rb (B0.toUV n (a,v)) ∧
          S.phi (a,v) = φb (B0.toUV n (a,v))) →
        (∀ v, (a,v) ∈ D →
          let p := (a,v)
          Real.log (lapseGamma D S.OmegaEpsSq S.radiusEps p) - Real.log (garfinkleGamma ((1-ε)*c) p) =
            (1-ε)^2 * (Real.log (lapseGamma B S.OmegaSq S.radius p) - Real.log (garfinkleGamma c p))) →
        (∀ p ∈ D, 0 < partialV D S.radiusEps p) →
        ∀ V₀ Cbg Ω2 r φ Ω2V rV φV,
        IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
        ∀ p ∈ D,
          let γε := lapseGamma D S.OmegaEpsSq S.radiusEps
          let γ_bg := lapseGamma E Ω2 r
          let α := alphaC c
          let N : ℝ := n
          (∫ v' in p.1..p.2,
              (partialV D S.phiEps (p.1, v') - (1 - ε) * partialV E φ (p.1, v')) ^ 2) +
            (∫ u' in p.1..min p.2 a,
              (partialU D S.phiEps (u', p.2) - (1 - ε) * partialU E φ (u', p.2)) ^ 2) ≤
              C * (ε ^ 2 * r p * |p.1| ^ (2 - α + α * ((1 - c ^ 2) / c ^ 2) - η / (10 * N))) ∧
          |Real.log (γε p) -
              Real.log ((2 : ℝ) ^ (ε * (2 - ε)) * γ_bg p ^ ((1 - ε) ^ 2))| ≤
            C * (ε * |p.1| ^ (2 - α - η / (10 * N))) ∧
          |partialV D S.radiusEps p - partialV E r p| ≤
            C * (ε * r p ^ 2 * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) := by
  obtain ⟨η₀, hη₀, H⟩ := hBoot n hn Λ hΛ
  obtain ⟨UT, hUT, _, HT⟩ := rr63Dc2J_uniformTube hn hΛ
  obtain ⟨UG, hUG, HG⟩ := frozenRegionIEps_subset_regionI (c := b0c n) hΛ
    (b0Par_c_sq_mem n hn).1.1
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη
  obtain ⟨UB, hUB, eB, heB, _, C, hC, HB⟩ := H η ⟨hη.1, hη.2.le⟩
  refine ⟨min UG (min UT UB), lt_min hUG (lt_min hUT hUB), min eB (1/16), lt_min heB (by norm_num), C, hC, ?_⟩
  intro uIn hu V hV Ωb rb φb hBarred hBarredCentre ε hε c a B D E S hB hD
    hCentre hCentreE hTrace hCone hSlope V₀ Cbg Ω2 r φ Ω2V rV φV hBg p hp
  have within {X : ℝ} (hX : min UG (min UT UB) ≤ X) : uIn ∈ Ico (-X) 0 :=
    ⟨(neg_le_neg hX).trans hu.1, hu.2⟩
  have huT := within ((min_le_right _ _).trans (min_le_left _ _))
  have huB := within ((min_le_right _ _).trans (min_le_right _ _))
  have hDB : D ⊆ B := HG uIn (within (min_le_left _ _)) ε
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have he1 := hε.2.trans_le (min_le_right _ _)
  have he16 : ε ≤ 1/16 := hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have heB' : ε ∈ Ioo 0 (min eB (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have hc : 0 < c := b0Par_c_pos n hn
  have hcn : c^2 = (2 * (n : ℝ) - 1) / (2 * n) := b0c_sq_eq n hn
  have hB' : B = Ri211.regionK (c^2) (curveCoeffEps c Λ 0) uIn :=
    frozenRegionI_eq_regionK hc.ne' Λ uIn
  have hD' : D = regionIEps uIn (uEps ε) (b0c n) Λ ε := frozenRegionIEps_eq c Λ uIn ε
  have hSE : IsDoubleNullSolution 3 Λ D S.OmegaEpsSq S.radiusEps S.phiEps :=
    hD ▸ S.solutionEps
  have hS : IsDoubleNullSolution 3 Λ B S.OmegaSq S.radius S.phi := hB ▸ S.solution
  have hBgSol : IsDoubleNullSolution 3 Λ E Ω2 r φ := hBg.1 3 (by norm_num)
  have hBgSlope : ∀ q ∈ E, 0 < partialV E r q := hBg.2.2.2.2.2.1
  have hAgree := frozenRegionI_source_eq hc.ne' hΛ hBg (hB' ▸ LocRi191.gtContU_solution_two hS)
    (hB' ▸ hCentre)
  have hDE : D ⊆ E := hDB.trans subset_union_left
  have eqD {f fs : ℝ × ℝ → ℝ} (df : DifferentiableOn ℝ f E)
      (hf : EqOn fs f D) : EqOn (partialV D fs) (partialV E f) D :=
    fun q hq => (partialV_congr hf hq).trans (Model2.partialV_subset hDE hSE.2.1 hq (df _ (hDE hq)))
  have eqB {f fs : ℝ × ℝ → ℝ} (df : DifferentiableOn ℝ f E)
      (hf : EqOn fs f B) : EqOn (partialV B fs) (partialV E f) B :=
    fun q hq => (partialV_congr hf hq).trans
      (Model2.partialV_subset subset_union_left hS.2.1 hq (df _ (Or.inl hq)))
  have hEqR : EqOn S.radius r B := fun q hq => (hAgree q hq).2.1
  have hEqV := eqB (hBgSol.2.2.2.1.differentiableOn (by norm_num)) hEqR
  have hEqVD := eqD (hBgSol.2.2.2.1.differentiableOn (by norm_num)) (hEqR.mono hDB)
  have hEqΓ : EqOn (Model2.renormLapse B S.OmegaSq S.radius) (lapseGamma E Ω2 r) B := by
    intro q hq
    simp only [Model2.renormLapse, lapseGamma, (hAgree q hq).1, hEqV hq]
  have hΓD : EqOn (Model2.renormLapse B S.OmegaSq S.radius)
      (Model2.renormLapse D S.OmegaSq S.radius) D := by
    intro q hq
    simp only [Model2.renormLapse, hEqV (hDB hq), hEqVD hq]
  have hCentreD := LocRi191.hasCenterData_restrict (LocRi191.gtContU_solution_two hS) hCentre hDB hSE.2.1
  obtain ⟨_, ha, ht, hTube⟩ := HT c ε uIn hcn hε.1 he16 huT he1
  have hTube' : ∀ s ∈ Icc uIn a, ∀ t ∈ Icc 0 (-a/2), (s,s+t) ∈ D := by
    intro s hs t ht
    rw [hD']
    exact hTube s hs t ht
  have hJets := frozenBootstrap_centreJets
    (Model2.isDoubleNullSolution_mono hS hDB hSE.2.1) hSE hCentreD hCentreE
    ha (uEps_neg hε.1) ht hTube' (fun q hq => hEqVD hq ▸ hBgSlope _ (hDE hq)) hSlope
  have hLogEq : EqOn
      (logarithmicGammaDifference (Model2.renormLapse B S.OmegaSq S.radius)
        (Model2.renormLapse D S.OmegaEpsSq S.radiusEps) ε)
      (logarithmicGammaDifference (Model2.renormLapse D S.OmegaSq S.radius)
        (Model2.renormLapse D S.OmegaEpsSq S.radiusEps) ε) D := by
    intro q hq
    simp only [logarithmicGammaDifference, hΓD hq]
  have hCancel (s : ℝ) (hs : (s,s) ∈ D) :
      ∀ f ∈ ({scalarDifference S.phi S.phiEps ε, radiusDifference S.radius S.radiusEps,
        logarithmicGammaDifference (Model2.renormLapse B S.OmegaSq S.radius)
          (Model2.renormLapse D S.OmegaEpsSq S.radiusEps) ε} : Set (ℝ × ℝ → ℝ)),
      ∀ i j : ℕ, i+j ≤ 2 → ((partialU D)^[i] ((partialV D)^[j] f)) (s,s) = 0 := by
    intro f hf i j hij
    obtain ⟨hφ, hr, hγ⟩ := hJets s ⟨hs.1, hs.2.1⟩ i j hij
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact hφ
    · exact hr
    · exact (iterate_partialU_congr (iterate_partialV_congr hLogEq j) i hs).trans hγ
  have hRows := HB uIn huB V hV Ωb rb φb hBarred hBarredCentre ε heB' S
    (hB.trans hB') (hD.trans hD') (hB ▸ hCentre) (hD' ▸ hCentreE)
    (fun v hv => hTrace v (hD'.symm ▸ hv))
    (by
      intro v hv
      have h := hCone v (hD'.symm ▸ hv)
      rw [hD', ← hB] at h
      exact h)
  have hRaw := hRows (by simpa only [hD', ← hB] using hCancel)
  obtain ⟨hEnergy, hLog, hRadius⟩ := hRaw p (hD' ▸ hp)
  rw [← hD', hEqR (hDB hp)] at hEnergy hRadius
  rw [← hD', hB] at hLog
  have hEnergyEq := frozenDifferenceEnergy_eq hε.1 hDE hSE.2.1
    (hBgSol.2.2.2.2.1.differentiableOn (by norm_num))
    (hSE.2.2.2.2.1.differentiableOn (by norm_num)) hp
  have hEqDelta : EqOn (scalarDifference S.phi S.phiEps ε)
      (scalarDifference φ S.phiEps ε) D := by
    intro q hq
    simp only [scalarDifference, (hAgree q (hDB hq)).2.2]
  have hCons :
      deltaEnergy D (scalarDifference S.phi S.phiEps ε) a p =
        deltaEnergy D (scalarDifference φ S.phiEps ε) a p := by
    unfold deltaEnergy
    congr 1
    · apply intervalIntegral.integral_congr_Ioo_of_le hp.2.2.1
      intro v hv
      have hq : (p.1,v) ∈ D := ⟨hp.1, hp.2.1, hv.1.le, hv.2.le.trans hp.2.2.2⟩
      exact congrArg (fun x : ℝ => x^2) (partialV_congr hEqDelta hq)
    · apply intervalIntegral.integral_congr_Ioo_of_le (le_min hp.2.2.1 hp.2.1)
      intro u hu
      have huA := hu.2.le.trans (min_le_right p.2 a)
      have hneg : a < 0 := uEps_neg hε.1
      have hCurve : vCurve ((1-ε)*c) Λ p.1 ≤ vCurve ((1-ε)*c) Λ u := by
        unfold vCurve
        have hAbs : |u| ≤ |p.1| := by
          rw [abs_of_neg (huA.trans_lt hneg), abs_of_neg (hp.2.1.trans_lt hneg)]
          exact neg_le_neg hu.1.le
        exact neg_le_neg (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hAbs (by unfold alphaC; positivity)) (by positivity))
      have hq : (u,p.2) ∈ D :=
        ⟨hp.1.trans hu.1.le, huA, hu.2.le.trans (min_le_left _ _), hp.2.2.2.trans hCurve⟩
      exact congrArg (fun x : ℝ => x^2) (partialU_congr hEqDelta hq)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hEnergyEq, ← hCons]
    change deltaEnergy D (scalarDifference S.phi S.phiEps ε) (uEps ε) p ≤ _
    convert hEnergy using 1
    ring
  · have hpos : 0 < lapseGamma E Ω2 r p :=
      div_pos (hBgSol.2.2.2.2.2.1 _ (hDE hp)) (hBgSlope _ (hDE hp))
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _).ne'
      (Real.rpow_pos_of_pos hpos _).ne', Real.log_rpow (by norm_num : 0 < (2 : ℝ)),
      Real.log_rpow hpos]
    unfold logarithmicGammaDifference at hLog
    rw [hEqΓ (hDB hp)] at hLog
    simpa only [lapseGamma, Model2.renormLapse, mul_assoc] using hLog
  · dsimp only
    rw [← hEqVD hp]
    unfold radiusDifference at hRadius
    rw [partialV_sub (hSE.2.1 _ hp) (hSE.2.2.2.1.differentiableOn (by norm_num) _ hp)
      ((hS.2.2.2.1.differentiableOn (by norm_num) _ (hDB hp)).mono hDB)] at hRadius
    simpa only [mul_assoc] using hRadius

end CriticalCollapse.Cond
