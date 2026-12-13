module

public import CriticalCollapse.Proofs.BnChainB.EarlyWeightDomains
public import CriticalCollapse.Proofs.BnChainA.RegionISourceIdentification
public import CriticalCollapse.Proofs.RrChainA.RegionIRows

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 B0x287 BnChainA DoubleNull Elem GarfExact LocRi191 MiscBGB NCData Rrx294 RrChainA

/-- Graph node BNCD-Z (BNCD-CLOSE §3.3, Z₁–Z₂). On a compact
perturbation interval the prescribed Region-I reference has uniform
zeroth and first outgoing bounds. The physical logarithmic lapse uses
the bound including the Region-I anomaly, on the original closed domain. -/
theorem bncdZ_regionI_native_rows {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e ∈ Ioo (0 : ℝ) (1/16),
    ∀ uIn ∈ Ico (-U) 0, ∀ {εa εb : ℝ}, 0 < εa → εb < e →
    ∃ M ≥ (1 : ℝ),
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0D uIn) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Icc εa εb, uIn < uEps ε →
    let t := uEps ε
    let vCut := vCurveEps (b0c n) Λ ε t
    let RI := regionIEps uIn t (b0c n) Λ ε
    t < vCut ∧ vCut < 0 ∧
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ RI Ω r φ ∧
      HasCenterData RI (phiCenterLog (cEps (b0c n) ε)) Ω r φ ∧
      (∀ v ∈ Icc t vCut, r (t,v) = rb (t,b0Vchart n v) ∧ φ (t,v) = (1-ε)*φb (t,b0Vchart n v)) ∧
      ∀ p ∈ RI, (1/4 : ℝ) ≤ partialV RI r p ∧ M⁻¹ ≤ Ω p ∧ Ω p ≤ M ∧ 0 ≤ r p ∧ r p ≤ M ∧
        |partialV RI r p| + |partialV RI φ p| +
          |partialV RI (fun q => Real.log (Ω q)) p| ≤ M := by
  obtain ⟨CS,hCS,_,_,C,hC,UR,hUR,eR,heR,_,rows⟩ := r63b4_regionIRows_source hn hΛ
  obtain ⟨_,_,UB,hUB,eB,heB,_,baseRows⟩ := r63b3_source hn hΛ
  obtain ⟨_,US,eS,_,hUS,_,heS,_,reference⟩ := bnasm_regionI_definition6_reference hn hΛ
  let U := min UR (min UB (min US (min 1 (bgSourceCutoff hn hΛ))))
  let e := min eR (min eB (min eS (1/32)))
  have hU : 0 < U := lt_min hUR (lt_min hUB (lt_min hUS (lt_min zero_lt_one
    (bgSourceCutoff_pos hn hΛ))))
  refine ⟨U,hU,e,⟨by dsimp [e]; positivity,?_⟩,?_⟩
  · exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (by norm_num)
  intro uIn hu εa εb ha hb
  let c := b0c n
  have hc := b0c_sq_eq n hn
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hcne : c ≠ 0 := (b0Par_c_pos n hn).ne'
  have habs : |uIn| ≤ U := by
    rw [abs_of_neg hu.2]
    exact neg_le.mp hu.1
  have ⟨huR,huB,huS,hu1,huBG⟩ : |uIn| ≤ UR ∧ |uIn| ≤ UB ∧ |uIn| ≤ US ∧
      |uIn| ≤ 1 ∧ |uIn| ≤ bgSourceCutoff hn hΛ := by
    simpa only [U,le_min_iff] using habs
  have hb16 : εb < 1/16 := hb.trans
    (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (by norm_num))
  obtain ⟨d,hd,hband⟩ := bncdW_early_coordinate_bands (n := n) (uIn := uIn) hΛ hcne
    ha (hb16.trans (by norm_num : (1:ℝ)/16 < 1))
  let B := max (1 : ℝ) (|uIn| / d)
  let M := 2+C+C*B+CS*(B+1)+(1+C)/d
  have hB : 1 ≤ B := le_max_left _ _
  have hCB : 0 ≤ C*B := mul_nonneg hC.le (zero_le_one.trans hB)
  have hCSB : 0 ≤ CS*(B+1) := mul_nonneg hCS.le (by linarith)
  have hCd : 0 ≤ (1+C)/d := div_nonneg (by positivity) hd.le
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith only [hC,hCB,hCSB,hCd]
  have hCM : C ≤ M := by
    dsimp [M]
    linarith only [hCB,hCSB,hCd]
  refine ⟨M,hM,?_⟩
  intro Ωb rb φb hs hbCentre ε hε hut t vCut RI
  have he₀ : 0 < ε := ha.trans_le hε.1
  have he₁₆ : ε ≤ 1/16 := hε.2.trans (hb16.le)
  have ⟨heR',heB',heS',_⟩ : ε < eR ∧ ε < eB ∧ ε < eS ∧ ε < 1/32 := by
    simpa only [e,lt_min_iff] using hε.2.trans_lt hb
  have ht : t < 0 := uEps_neg he₀
  let ce := cEps c ε
  let δ := (1-ce^2)*(3+2*ce^2)/2
  have hce2 : ce^2 ≤ 1 :=
    (Rrx294.rrP_parameterShifts hc0 hc1 he₀.le he₁₆).2.2.2.2.1.trans hc1.le
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity [sub_nonneg.mpr hce2]
  have hceAbs : |ce| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg ce) zero_le_one,sq_abs,one_pow]
    exact hce2
  obtain ⟨hWidth,hCut,hNeg,_⟩ :=
    reference uIn hu.2 huS ε ⟨he₀,heS'⟩ hut hs hbCentre
  obtain ⟨Ω,r,φ,hSol,hCentre,hTrace,hBase⟩ := baseRows c hc uIn hu.2 huB ε he₀ heB' hut
  obtain ⟨D,_,hD,_,hDCentre,hDTrace,_,hScalar,_,hLapse⟩ := rows c hc uIn hu.2 huR ε he₀ heR' hut
  have hSolD : IsDoubleNullSolution 3 Λ RI D.OmegaEpsSq D.radiusEps D.phiEps :=
    by simpa only [hD] using D.solutionEps
  have hCone (v : ℝ) (hv : v ∈ Icc t vCut) : (t,v) ∈ RI :=
    ⟨hut.le,le_rfl,hv⟩
  have hEq := r63b4_prescribedRegionI_eq hΛ ht hut.le hWidth hSolD hSol hDCentre hCentre
    (fun v hv => (hDTrace v (hCone v hv)).1.trans (hTrace v (hCone v hv)).1.symm)
    (fun v hv => (hDTrace v (hCone v hv)).2.trans (hTrace v (hCone v hv)).2.symm)
    (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le (hBase _ (hCone v hv)).2.2.2.1)
  have huBG' : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 := by
    rw [abs_of_neg hu.2] at huBG
    exact ⟨neg_le.mp huBG,hu.2⟩
  have hsRef := bnasm_regionI_background_agreement hn hΛ huBG' hs hbCentre
  have hBand (p : ℝ × ℝ) (hp : p ∈ RI) : d ≤ |p.2| ∧ |p.1| ≤ 1 := by
    obtain ⟨hu',hv,_⟩ := (hband ε hε).1 p hp
    exact ⟨hv.1,hu'.2.trans hu1⟩
  refine ⟨hWidth,hCut.trans hNeg,D.OmegaEpsSq,D.radiusEps,D.phiEps,hSolD,hDCentre,?_,?_⟩
  · intro v hv
    have hvD : (t,v) ∈ b0D uIn := ⟨hut.le,hv.1,hv.2.trans_lt (hCut.trans hNeg)⟩
    have hbg := hsRef (t,v) hvD
    have hf := hDTrace v (hCone v hv)
    refine ⟨hf.1.trans hbg.2.1.symm,?_⟩
    rw [hf.2,div_self hcne,one_mul]
    exact congrArg (fun x : ℝ => (1-ε)*x) hbg.2.2.symm
  · intro p hp
    have hpos : 0 < |p.2| := hd.trans_le (hBand p hp).1
    have hneg : p.2 < 0 := hp.2.2.2.trans_lt
      (vCurveEps_neg _ _ _ _ hΛ (by
        exact sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans
          (rrP_parameterShifts hc0 hc1 he₀.le he₁₆).2.2.2.1)) (hp.2.1.trans_lt ht))
    have hceNe : ce ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans
      (rrP_parameterShifts hc0 hc1 he₀.le he₁₆).2.2.2.1)
    have hSub : RI ⊆ GarfExact.D0 := fun q hq =>
      ⟨hq.2.2.1,hq.2.2.2.trans_lt
        (vCurveEps_neg _ _ _ _ hΛ hceNe (hq.2.1.trans_lt ht))⟩
    have hp0 := hSub hp
    have hDiff := (garfExact_smooth ce).2
    have hu2 : |p.2| ≤ |p.1| := by
      rw [abs_of_neg hneg,abs_of_neg (hp0.1.trans_lt hneg)]
      exact neg_le_neg hp0.1
    have hRatio : 1 ≤ |p.1|/|p.2| := (le_div_iff₀ hpos).mpr (by simpa using hu2)
    have hRatioB : |p.1|/|p.2| ≤ B := by
      refine le_trans ?_ (le_max_right _ _)
      exact div_le_div₀ (abs_nonneg _) ((hband ε hε).1 p hp).1.2 hd (hBand p hp).1
    have hPow : (|p.1|/|p.2|)^ce^2 ≤ B :=
      (Real.rpow_le_rpow_of_exponent_le hRatio hce2).trans (by simpa using hRatioB)
    have hPowOne : 1 ≤ (|p.1|/|p.2|)^ce^2 :=
      Real.one_le_rpow hRatio (sq_nonneg _)
    have hGarf : |partialV RI (GarfExact.phi ce) p| ≤ 1/d := by
      rw [Model2.partialV_subset hSub hSolD.2.1 hp (hDiff.differentiableOn (by simp) p hp0),
        (garfExact_first ce hp0).2.2.2.1,phiV,abs_div]
      obtain ⟨hA,hBv,_,hBsq⟩ := garfExact_roots hp0
      have hden : d ≤ GarfExact.b p * (GarfExact.a p + GarfExact.b p) := by
        rw [abs_of_neg hneg] at hpos
        have hbD := (hBand p hp).1
        rw [abs_of_neg hneg] at hbD
        nlinarith only [hBsq,hbD,mul_nonneg hA.le hBv.le]
      rw [abs_of_pos (hd.trans_le hden)]
      exact div_le_div₀ zero_le_one hceAbs hd hden
    have hPSub := partialV_sub (hSolD.2.1 p hp)
      (hSolD.2.2.2.2.1.differentiableOn (by norm_num) p hp)
      ((hDiff.mono hSub).differentiableOn (by norm_num) p hp)
    have hPhiErr := (hScalar p hp).2.2.2.2.2.2.1
    rw [hPSub] at hPhiErr
    have hPhi : |partialV RI D.phiEps p| ≤ CS*(B+1)+1/d := by
      have hPowδ : |p.1|^δ ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) (hBand p hp).2 hδ
      calc
        _ ≤ |partialV RI D.phiEps p-partialV RI (GarfExact.phi ce) p|+
          |partialV RI (GarfExact.phi ce) p| := by
            simpa only [sub_add_cancel] using
              abs_add_le (partialV RI D.phiEps p-partialV RI (GarfExact.phi ce) p)
                (partialV RI (GarfExact.phi ce) p)
        _ ≤ _ := add_le_add (hPhiErr.trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_of_le_one_left (Real.rpow_nonneg (le_trans zero_le_one hRatio) _) (hBand p hp).2 |>.trans hPow)
            hPowδ) hCS.le)) hGarf
    have hL := (hLapse p hp).2
    have hVeq := partialV_congr (fun q hq => (hEq q hq).2.1) hp
    obtain ⟨_,_,_,hvLo,hvHi,hrLo,hrHi,_⟩ := hBase p hp
    have hLog := hL.2.2.1.trans (div_le_div_of_nonneg_left hC.le hd (hBand p hp).1)
    have hOmega := hL.2.1.trans (mul_le_mul_of_nonneg_left hPow hC.le)
    have hRadius : D.radiusEps p ≤ 1 := by
      rw [(hEq p hp).2.1]
      have hgap : p.2-p.1 ≤ |p.1| := by rw [abs_of_neg (hp0.1.trans_lt hneg)]; linarith
      linarith only [hrHi,hgap,(hBand p hp).2]
    have hVr : |partialV RI D.radiusEps p| ≤ 1 := by
      rw [hVeq,abs_of_nonneg (by linarith only [hvLo])]
      exact hvHi.trans (by norm_num)
    refine ⟨hVeq.symm ▸ hvLo,?_,hOmega.trans ?_,(hDCentre.1 p hp).1,hRadius.trans hM,?_⟩
    · exact ((inv_anti₀ hC hCM).trans
        (le_mul_of_one_le_right (inv_nonneg.mpr hC.le) hPowOne)).trans hL.1
    · dsimp [M]
      linarith only [hC,hCSB,hCd]
    · have hSum := add_le_add (add_le_add hVr hPhi) hLog
      have hsumDiv : 1 + (CS*(B+1)+1/d)+C/d = 1 + CS*(B+1)+(1+C)/d := by
        rw [add_div]
        ring
      rw [hsumDiv] at hSum
      exact hSum.trans (by dsimp [M]; linarith only [hC,mul_nonneg hC.le (zero_le_one.trans hB)])

end CriticalCollapse.BnChainB
